-module(lynx_core_to_leanj).

-export([module_name/1, to_definitions/1, called_protocol/1, translate/10, server_law/7,
         fun_table/3, join_purity/2, with_purity/2]).

%% Purity levels, ordered by what running a definition requires: `pure` needs
%% nothing, `apply` needs a dispatcher to call function values, `sequential`
%% also needs an environment, and `concurrent` also needs scheduler choices.
%% Pure definitions may still not return, such as cutoffs. Definitions record
%% their purity apart from calls to function values, and separately whether they
%% dispatch such calls: those depend on the complete program table, so the runner
%% raises dispatching definitions to the program's `dispatcher_purity`.
-type purity() :: pure | apply | sequential | concurrent.

-include_lib("compiler/src/core_parse.hrl").

%% Anonymous functions use integer keys; named functions use {Module, {Name, Arity}}.
%% anonymous counts the funs of the definition without a compiler name.
%% size_facts maps variables to the parameter they equal or are strictly
%% smaller than; size_calls records what each local call passes, so groups
%% of recursive definitions can be given termination measures. dispatch holds
%% the protocol an implementation calls, whose dispatch it copies, see
%% local_dispatch/3.
-record(state, {module, name, defs, translated, funs = #{}, dispatch = none,
                local_calls = #{}, purity = pure, dispatches = false, remote, next_var = 0,
                anonymous = 0, local_roots = #{},
                labels = #{},
                local_funs = #{}, size_facts = #{}, size_calls = [], suffixed = [],
                dynamic = [], literals = #{}, binds = [], pattern = false}).

-spec module_name(module()) -> binary().
module_name(Module) ->
    case atom_to_binary(Module, utf8) of
        <<"Elixir.", _/binary>> = Name -> Name;
        Name -> <<"Erlang.", Name/binary>>
    end.

-spec to_definitions(cerl:c_module()) ->
    #{{atom(), arity()} => {function, cerl:c_fun()}} |
    {error, list(), binary()}.
to_definitions(#c_module{name = #c_literal{val = Module}, defs = Defs, attrs = Attrs}) ->
    try
        Definitions = definitions(Defs, #{}),
        case [Key || {#c_literal{val = '__protocol__'} = Key, _} <- Attrs] of
            [] -> Definitions;
            _ -> protocol_definitions(Module, Definitions)
        end
    catch
        throw:{error, Core, Reason} -> {error, cerl:get_ann(Core), Reason}
    end.

definitions([{#c_var{name = Name}, #c_fun{} = Fun} | Rest], Definitions) ->
    definitions(Rest, Definitions#{Name => {function, Fun}});
definitions([_ | Rest], Definitions) -> definitions(Rest, Definitions);
definitions([], Definitions) -> Definitions.

%% Consolidated protocols dispatch through tuples of function values, which
%% proofs could only follow through the program's function table. Instead,
%% impl_for/1 returns the implementation module, and each protocol function
%% matches it to call that implementation directly, so implementations can be
%% cut off individually. Other definitions are kept, since some protocols
%% define their own functions, and only reachable ones are translated.
protocol_definitions(Protocol, #{{'__protocol__', 1} := {function, Info}} = Definitions) ->
    Types = case protocol_info(Info, impls) of
        {consolidated, Consolidated} -> Consolidated;
        _ -> core_error(Info, <<"cannot translate protocol ", (atom_to_binary(Protocol))/binary,
                                " because it is not consolidated">>)
    end,
    Impls = [protocol_impl(Protocol, Type) || Type <- Types],
    Dispatches = #{Function => {function, protocol_dispatch(Function, Impls, protocol_fun(Definitions, Function, Info))}
                   || Function <- protocol_info(Info, functions)},
    maps:merge(Definitions, Dispatches#{
        {impl_for, 1} => {function, impl_for(Protocol, Types, protocol_fun(Definitions, {impl_for, 1}, Info))},
        {'impl_for!', 1} => {function, impl_for_bang(Protocol, Types, protocol_fun(Definitions, {'impl_for!', 1}, Info))}
    }).

%% The literal __protocol__/1 returns for the given key.
protocol_info(#c_fun{body = Body} = Fun, Key) ->
    Clauses = case Body of
        #c_case{clauses = CaseClauses} -> CaseClauses;
        _ -> []
    end,
    Values = [cerl:concrete(Literal) || #c_clause{pats = [#c_literal{val = Pat}], body = Value} <- Clauses,
                                        Pat =:= Key,
                                        Literal <- [cerl:fold_literal(Value)],
                                        cerl:is_literal(Literal)],
    case Values of
        [Value] -> Value;
        _ -> core_error(Fun, <<"cannot find ", (atom_to_binary(Key))/binary, " in __protocol__/1">>)
    end.

%% The generated definitions keep the parameters and annotations of the originals.
protocol_fun(Definitions, {Name, Arity}, Info) ->
    case Definitions of
        #{{Name, Arity} := {function, #c_fun{} = Fun}} -> Fun;
        _ -> core_error(Info, <<"cannot find protocol function ", (atom_to_binary(Name))/binary,
                                "/", (integer_to_binary(Arity))/binary>>)
    end.

%% Mirrors Protocol.__concat__/2.
protocol_impl(Protocol, Type) ->
    Suffix = case atom_to_binary(Type) of
        <<"Elixir.", Rest/binary>> -> Rest;
        Rest -> Rest
    end,
    binary_to_atom(<<(atom_to_binary(Protocol))/binary, ".", Suffix/binary>>).

%% Built-in types and their guards, in the order consolidation checks them.
protocol_built_ins() ->
    [{'Elixir.Tuple', is_tuple}, {'Elixir.Atom', is_atom}, {'Elixir.List', is_list},
     {'Elixir.Map', is_map}, {'Elixir.BitString', is_bitstring}, {'Elixir.Integer', is_integer},
     {'Elixir.Float', is_float}, {'Elixir.Function', is_function}, {'Elixir.PID', is_pid},
     {'Elixir.Port', is_port}, {'Elixir.Reference', is_reference}].

%% Built-in types are disjoint, so each implemented one is matched by its
%% constructor, which lists have two of. Structs are matched among maps, so
%% they select their own implementation, or the fallback, but never the one
%% for maps.
impl_for(Protocol, Types, #c_fun{anno = Anno, vars = [Data]} = Fun) ->
    Atom = fun(Value) -> cerl:ann_c_atom(Anno, Value) end,
    Impl = fun(Type) -> Atom(protocol_impl(Protocol, Type)) end,
    Fallback = case lists:member('Elixir.Any', Types) of
        true -> Impl('Elixir.Any');
        false -> Atom(nil)
    end,
    Other = cerl:ann_c_var(Anno, 'Other'),
    Guarded = fun(Name, Arg, Pattern, Body) ->
        cerl:ann_c_clause(Anno, [Pattern], cerl:ann_c_call(Anno, Atom(erlang), Atom(Name), [Arg]), Body)
    end,
    StructPattern = fun(Value) ->
        cerl:ann_c_map_pattern(Anno, [cerl:ann_c_map_pair(Anno, Atom(exact), Atom('__struct__'), Value)])
    end,
    BuiltIns = protocol_built_ins(),
    Structs = [Type || Type <- Types, Type =/= 'Elixir.Any', not lists:keymember(Type, 1, BuiltIns)],
    MapImpl = case lists:member('Elixir.Map', Types) of
        true -> Impl('Elixir.Map');
        false -> Fallback
    end,
    Struct = cerl:ann_c_var(Anno, 'Struct'),
    Map = cerl:ann_c_var(Anno, 'Map'),
    MapBody = cerl:ann_c_case(Anno, Data,
        [cerl:ann_c_clause(Anno, [StructPattern(Atom(Type))], Impl(Type)) || Type <- Structs] ++
        [Guarded(is_atom, Struct, StructPattern(Struct), Fallback), cerl:ann_c_clause(Anno, [Map], MapImpl)]),
    Clauses = lists:flatmap(fun
        ({'Elixir.Map', is_map}) when Structs =/= []; MapImpl =/= Fallback ->
            [Guarded(is_map, Data, Other, MapBody)];
        ({'Elixir.List' = Type, is_list}) ->
            [cerl:ann_c_clause(Anno, [Pattern], Impl(Type))
             || lists:member(Type, Types),
                Pattern <- [cerl:ann_c_nil(Anno),
                            cerl:ann_c_cons(Anno, cerl:ann_c_var(Anno, '_Head'), cerl:ann_c_var(Anno, '_Tail'))]];
        ({Type, Name}) ->
            [Guarded(Name, Data, Other, Impl(Type)) || Type =/= 'Elixir.Map', lists:member(Type, Types)]
    end, BuiltIns),
    Fun#c_fun{body = cerl:ann_c_case(Anno, Data, Clauses ++ [cerl:ann_c_clause(Anno, [Other], Fallback)])}.

%% Without a fallback, values without an implementation raise
%% Protocol.UndefinedError, built here as its exception/1 would.
impl_for_bang(Protocol, Types, #c_fun{anno = Anno, vars = [Data]} = Fun) ->
    ImplFor = cerl:ann_c_apply(Anno, cerl:ann_c_fname(Anno, impl_for, 1), [Data]),
    Body = case lists:member('Elixir.Any', Types) of
        true ->
            ImplFor;
        false ->
            Impl = cerl:ann_c_var(Anno, 'Impl'),
            Fields = [{'__struct__', cerl:ann_c_atom(Anno, 'Elixir.Protocol.UndefinedError')},
                      {'__exception__', cerl:ann_c_atom(Anno, true)},
                      {protocol, cerl:ann_c_atom(Anno, Protocol)},
                      {value, Data},
                      {description, cerl:ann_abstract(Anno, <<>>)}],
            Error = cerl:ann_c_map(Anno, [cerl:ann_c_map_pair(Anno, cerl:ann_c_atom(Anno, assoc), cerl:ann_c_atom(Anno, Key), Value)
                                          || {Key, Value} <- Fields]),
            Raise = cerl:ann_c_call(Anno, cerl:ann_c_atom(Anno, erlang), cerl:ann_c_atom(Anno, error), [Error]),
            cerl:ann_c_case(Anno, ImplFor,
                            [cerl:ann_c_clause(Anno, [cerl:ann_c_atom(Anno, nil)], Raise),
                             cerl:ann_c_clause(Anno, [Impl], Impl)])
    end,
    Fun#c_fun{body = Body}.

protocol_dispatch({Name, _Arity}, Impls, #c_fun{anno = Anno, vars = [Data | _] = Vars} = Fun) ->
    ImplFor = cerl:ann_c_apply(Anno, cerl:ann_c_fname(Anno, 'impl_for!', 1), [Data]),
    Impl = cerl:ann_c_var(Anno, 'Impl'),
    Clauses =
        [cerl:ann_c_clause(Anno, [cerl:ann_c_atom(Anno, Module)],
                           cerl:ann_c_call(Anno, cerl:ann_c_atom(Anno, Module), cerl:ann_c_atom(Anno, Name), Vars))
         || Module <- Impls] ++
        [cerl:ann_c_clause(Anno, [Impl],
                           cerl:ann_c_primop(Anno, cerl:ann_c_atom(Anno, match_fail),
                                             [cerl:ann_c_tuple(Anno, [cerl:ann_c_atom(Anno, case_clause), Impl])]))],
    Fun#c_fun{body = cerl:ann_c_case(Anno, ImplFor, Clauses)}.

%% The protocol an implementation calls, which then dispatches locally, and
%% the functions of it the implementation calls.
-spec called_protocol(cerl:c_module()) -> {module(), [{atom(), arity()}]} | nil.
called_protocol(#c_module{defs = Defs, attrs = Attrs}) ->
    Protocols = [Protocol || {#c_literal{val = '__impl__'}, Value} <- Attrs,
                             {protocol, Protocol} <- lists:flatten([cerl:concrete(Value)])],
    Called = fun(Protocol) ->
        lists:usort(lists:append([cerl_trees:fold(fun
            (#c_call{module = #c_literal{val = Module}, name = #c_literal{val = Name}, args = Args},
             Found) when Module =:= Protocol ->
                [{Name, length(Args)} | Found];
            (_, Found) ->
                Found
        end, [], Fun) || {_, Fun} <- Defs]))
    end,
    case [{Protocol, Calls} || Protocol <- Protocols, Calls <- [Called(Protocol)], Calls =/= []] of
        [Called0] -> Called0;
        [] -> nil
    end.

%% Implementations calling their own protocol, such as streams of streams,
%% would form a module cycle through it. Instead, they call local copies of
%% the protocol's dispatch, which call the implementation's own functions
%% locally and other implementations directly. Functions of the protocol that
%% are cut off are not copied, and calls to them stay calls to the protocol.
local_dispatch(none) ->
    none;
local_dispatch({Protocol, #{{'__protocol__', 1} := {function, Info}} = Definitions, Cut}) ->
    Functions = [Function || Function <- [{impl_for, 1}, {'impl_for!', 1} | protocol_info(Info, functions)],
                             not lists:member(Function, Cut)],
    Prefix = case atom_to_binary(Protocol) of
        <<"Elixir.", Rest/binary>> -> Rest;
        Name -> Name
    end,
    Local = maps:from_list([{Function, {binary_to_atom(<<Prefix/binary, ".", (atom_to_binary(Name))/binary>>), Arity}}
                            || {Name, Arity} = Function <- Functions]),
    {Protocol, Local, #{LocalName => Function || Function := LocalName <- Local}, Definitions, Cut}.

%% The local copy of a function of the protocol, calling the other copies.
dispatch_copy(LocalName, {Protocol, Local, Originals, Definitions, Cut}) ->
    #{LocalName := Function} = Originals,
    #{Function := {function, Fun}} = Definitions,
    {function, cerl_trees:map(fun
        (#c_var{name = {_, _} = Name} = Var) when is_map_key(Name, Local) ->
            Var#c_var{name = map_get(Name, Local)};
        (#c_apply{anno = Anno, op = #c_var{name = {Name, Arity} = Called}, args = Args} = Node) ->
            case lists:member(Called, Cut) of
                true when length(Args) =:= Arity ->
                    cerl:ann_c_call(Anno, cerl:ann_c_atom(Anno, Protocol), cerl:ann_c_atom(Anno, Name), Args);
                _ ->
                    Node
            end;
        (Node) ->
            Node
    end, Fun)}.

%% Exports lists the functions the program's modules export, when it asks
%% which ones they do. Those without a table entry get one without a body.
-spec fun_table(map(), map(), [mfa()]) -> [map()].
fun_table(Funs, Modules, Exports) ->
    Entries = [begin
        #{Module := #{translations := #{Name := Translated}}} = Modules,
        #{translation := Definition} = Translated,
        {Key, Module, Fun, Definition, purity_of(Translated)}
    end || Key := #{module := Module, name := Name} = Fun <- Funs],
    Exported = sets:from_list(Exports, [{version, 2}]),
    [exported_entry(fun_entry(Entry), sets:is_element(Key, Exported))
     || {Key, _, _, _, _} = Entry <- lists:sort(Entries)] ++
    [#{~"module" => atom_to_binary(Module, utf8), ~"name" => atom_to_binary(Name, utf8),
       ~"arity" => Arity, ~"exported" => true}
     || {Module, Name, Arity} = Key <- lists:usort(Exports), not is_map_key(Key, Funs)].

exported_entry(Entry, true) -> Entry#{~"exported" => true};
exported_entry(Entry, false) -> Entry.

%% Entries are sorted and named by the module, name, and arity the compiler
%% gave their function, which function values carry.
fun_entry({{FunModule, FunName, _}, Module, #{arity := Arity},
           #{~"params" := Params, ~"name" := Name}, Purity}) ->
    Captures = [var_node(<<"cap", (integer_to_binary(I))/binary>>, [])
                || I <- lists:seq(1, length(Params) - Arity)],
    Args = [var_node(<<"arg", (integer_to_binary(I))/binary>>, [])
            || I <- lists:seq(1, Arity)],
    Body = remote_call_node(module_name(Module), Name, Captures ++ Args, Purity, []),
    Entry = #{~"module" => atom_to_binary(FunModule, utf8), ~"name" => atom_to_binary(FunName, utf8),
              ~"body" => Body, ~"captures" => Captures, ~"args" => Args, ~"span" => []},
    with_purity(Entry, Purity).

%% A translated definition's purity, and whether it calls function values.
purity_of(#{purity := Purity, dispatches := Dispatches}) -> {Purity, Dispatches}.

%% Nodes record calls to function values only when they make them.
-spec with_purity(map(), {purity(), boolean()}) -> map().
with_purity(Node, {Purity, Dispatches}) ->
    Node1 = Node#{~"purity" => atom_to_binary(Purity)},
    case Dispatches of
        true -> Node1#{~"dispatches" => true};
        false -> Node1
    end.

-spec join_purity(purity(), purity()) -> purity().
join_purity(Left, Right) ->
    case purity_rank(Left) >= purity_rank(Right) of
        true -> Left;
        false -> Right
    end.

purity_rank(pure) -> 0;
purity_rank(apply) -> 1;
purity_rank(sequential) -> 2;
purity_rank(concurrent) -> 3.

%% Translate the requested functions, plus their reachable local callees.
%% The supplied maps contain this module's definitions, its literal pool, and the
%% program-wide function registry.
%% Suffixed functions have user termination suffixes, which refer to Core's parameter names.
%% Dynamic lists the {Module, Function, Arity} targets that calls by name may reach,
%% such as apply(M, F, Args), in addition to the function values the program creates.
%% The callback returns the remote callee's purity and whether it calls function values.
%% Local purity is propagated by Lynx.Translation.
%% Unsupported constructs return their annotations and pretty-printed Core as a UTF-8 binary.
%% Dispatch is `none`, or the protocol the module implements and calls, its
%% definitions, and those of its functions that are cut off.
-spec translate(module(), #{{atom(), arity()} => {function | cutoff, cerl:c_fun()}}, [{atom(), arity()}], map(),
                #{term() => binary()}, map(), [{atom(), arity()}], [mfa()],
                {term(), fun((term(), module(), atom() | {exported, atom()}, arity(), list(), map()) ->
                    {{purity(), boolean()} | undefined | boolean(), map(), term()} | local)},
                none | {module(), map(), [{atom(), arity()}]}) ->
    {ok, map(), map(), map(), term()} | {error, list(), binary()}.
translate(Module, Definitions, Names, Translated, Literals, Funs, Suffixed, Dynamic, Remote, Dispatch) ->
    try
        State = #state{
          module = Module,
          defs = Definitions,
          dispatch = local_dispatch(Dispatch),
          translated = Translated,
          literals = Literals,
          funs = Funs,
          suffixed = Suffixed,
          dynamic = lists:usort(Dynamic),
          remote = Remote
        },

        #state{
          translated = NewTranslated,
          literals = NewLiterals,
          funs = NewFuns,
          remote = {NewContext, _Callback}
        } = lists:foldl(fun translate_def/2, State, Names),

        {ok, NewTranslated, NewLiterals, NewFuns, NewContext}
    catch
        throw:{error, Core, Reason} -> {error, cerl:get_ann(Core), Reason}
    end.

translate_def(Name, #state{translated = Translated} = State) ->
    case maps:is_key(Name, Translated) of
        true -> State;
        false -> translate_def(Name, definition(Name, State), State)
    end.

definition(Name, #state{defs = Definitions, dispatch = Dispatch}) ->
    case Definitions of
        #{Name := Definition} -> Definition;
        #{} -> dispatch_copy(Name, Dispatch)
    end.

translate_def(Name, {function, #c_fun{anno = Anno, vars = Vars0, body = Body0}}, State) ->
    {Vars, Body} = case lists:member(Name, State#state.suffixed) of
        true -> {Vars0, Body0};
        false -> rename_parameters(Vars0, Body0)
    end,
    try translate_definition(Name, Anno, Vars, {function, Body}, State)
    catch
        throw:{error, Core, Reason} ->
            %% Compiler-generated primops may have no source position.
            %% Fall back to the innermost function containing the expression.
            case span(cerl:get_ann(Core)) of
                [] -> core_error(cerl:set_ann(Core, cerl:get_ann(Core) ++ Anno), Reason);
                _ -> core_error(Core, Reason)
            end
    end;
translate_def(Name, {cutoff, #c_fun{anno = Anno, vars = Vars}}, State) ->
    translate_definition(Name, Anno, Vars, cutoff, State).

%% Core names parameters _0, _1, ... and binds them again in every clause of the
%% body's case, as in case <_0, _1> of <[H | T], Acc> -> ... When every clause binds
%% a parameter to a variable, the parameter takes the first source name and the
%% rebinding is dropped, keeping readable names without matching on it.
rename_parameters(Vars, #c_case{arg = Arg, clauses = Clauses} = Case) ->
    Scrutinees = case Arg of
        #c_values{es = Elements} -> Elements;
        _ -> [Arg]
    end,
    Params = [Param || #c_var{name = Param} <- Vars],
    Positions = lists:seq(1, length(Scrutinees)),
    {Renames, Dropped} = lists:foldl(fun(Position, {RenamesAcc, DroppedAcc}) ->
        case {lists:nth(Position, Scrutinees), clause_variables(Clauses, Position)} of
            {#c_var{name = Param}, [_ | _] = Bound} ->
                case lists:member(Param, Params) of
                    true ->
                        Name = case [Source || Source <- Bound, is_atom(Source)] of
                            [Source | _] -> Source;
                            [] -> Param
                        end,
                        Used = maps:values(RenamesAcc),
                        %% Guards type-testing the variable refine its pattern instead.
                        Free = lists:all(fun({#c_clause{guard = Guard} = Clause, Var}) ->
                            (Var =:= Name orelse
                                not lists:member(Name, cerl_trees:variables(Clause))) andalso
                                not lists:any(fun(Referenced) -> lists:member(Referenced, [Var, Param]) end,
                                              cerl_trees:free_variables(Guard))
                        end, lists:zip(Clauses, Bound)),
                        case Free andalso not lists:member(Name, Used) andalso
                                (Name =:= Param orelse not lists:member(Name, Params)) of
                            true -> {RenamesAcc#{Param => Name}, [Position | DroppedAcc]};
                            false -> {RenamesAcc, DroppedAcc}
                        end;
                    false ->
                        {RenamesAcc, DroppedAcc}
                end;
            _ ->
                {RenamesAcc, DroppedAcc}
        end
    end, {#{}, []}, Positions),
    case Dropped of
        [] ->
            {Vars, Case};
        _ ->
            Kept = [Position || Position <- Positions, not lists:member(Position, Dropped)],
            NewClauses = [begin
                #c_clause{pats = Patterns} = Clause,
                Substitution = maps:from_list(
                    [{Param, Name} || Param := Name <- Renames] ++
                    [{Var, maps:get(Param, Renames)} ||
                        Position <- Dropped,
                        #c_var{name = Param} <- [lists:nth(Position, Scrutinees)],
                        #c_var{name = Var} <- [lists:nth(Position, Patterns)]]),
                Renamed = rename_variables(Clause, Substitution),
                Renamed#c_clause{pats = [lists:nth(Position, cerl:clause_pats(Renamed)) || Position <- Kept]}
            end || Clause <- Clauses],
            NewScrutinees = [lists:nth(Position, Scrutinees) || Position <- Kept],
            NewArg = case Arg of
                #c_values{} -> Arg#c_values{es = NewScrutinees};
                _ when NewScrutinees =:= [] -> cerl:c_values([]);
                _ -> hd(NewScrutinees)
            end,
            NewVars = [case Renames of
                           #{Param := Name} -> Var#c_var{name = Name};
                           #{} -> Var
                       end || #c_var{name = Param} = Var <- Vars],
            {NewVars, Case#c_case{arg = NewArg, clauses = NewClauses}}
    end;
rename_parameters(Vars, Body) ->
    {Vars, Body}.

%% The variable each clause binds at a position, or [] unless every clause binds one.
clause_variables(Clauses, Position) ->
    Bound = [case lists:nth(Position, Patterns) of
                 #c_var{name = Name} -> Name;
                 _ -> none
             end || #c_clause{pats = Patterns} <- Clauses],
    case lists:member(none, Bound) of
        true -> [];
        false -> Bound
    end.

rename_variables(Tree, Substitution) ->
    cerl_trees:map(fun(#c_var{name = Name} = Var) ->
        case Substitution of
            #{Name := New} -> Var#c_var{name = New};
            #{} -> Var
        end;
    (Node) -> Node
    end, Tree).

translate_definition(Name, Anno, Vars, Definition, State0) ->
    Facts = maps:from_list([{Var, {Index, eq}} ||
        {#c_var{name = Var}, Index} <- lists:zip(Vars, lists:seq(0, length(Vars) - 1))]),
    State1 = State0#state{name = Name, local_calls = #{}, purity = pure, dispatches = false,
                          next_var = 0, anonymous = 0, labels = #{},
                          size_facts = Facts, size_calls = [],
                          translated = (State0#state.translated)#{Name => pending}},
    {Def, State2} = case Definition of
        cutoff ->
            {Function, Arity} = Name,
            Cutoff = 'Elixir.Exception':format_mfa(State1#state.module, Function, Arity),
            {node(~"def", Anno, #{
                ~"name" => function_name(Name),
                ~"params" => [variable(Var) || Var <- Vars],
                ~"body" => node(~"cutoff", Anno, #{~"function" => Cutoff})
            }), State1};
        {function, Body} ->
            {Translated, Next} = expression(Body, State1),
            TranslatedBody = lists:foldr(fun(Size, Acc) ->
                node(~"nonzero_width", Anno, #{~"size" => variable(Size), ~"body" => Acc})
            end, Translated, proplists:get_value(lynx_nonzero_widths, Anno, [])),
            {node(~"def", Anno, #{
                ~"name" => function_name(Name),
                ~"params" => [variable(Var) || Var <- Vars],
                ~"body" => TranslatedBody
            }), Next}
    end,
    Entry = #{translation => Def, local_calls => maps:keys(State2#state.local_calls),
              size_calls => lists:reverse(State2#state.size_calls),
              purity => State2#state.purity, dispatches => State2#state.dispatches},
    State0#state{translated = (State2#state.translated)#{Name => Entry},
                 literals = State2#state.literals, funs = State2#state.funs,
                 remote = State2#state.remote}.

%% Core expects values in arguments and constructors, but the optimizer may
%% nest computations in their place, such as when inlining lists:foldl/3.
%% value/2 binds those to generated variables, which are bound in evaluation
%% order before the expression that uses them.
expression(Core, State0) ->
    {Translated, State1} = computation(Core, State0#state{binds = []}),
    Bound = lists:foldl(fun({Vars, Computation}, Body) ->
        node(~"bind", cerl:get_ann(Core), #{~"vars" => Vars,
            ~"computation" => Computation, ~"body" => Body})
    end, Translated, State1#state.binds),
    {Bound, State1#state{binds = State0#state.binds}}.

%% OTP lowers receive to a local scan/wait loop. Recover the operation before
%% translating ordinary expressions; loop identity is checked structurally,
%% never inferred from the compiler's generated function spelling.
computation(#c_letrec{anno = Anno, defs = [{#c_var{name = Loop},
             #c_fun{vars = [], body = #c_let{arg = #c_primop{
                 name = #c_literal{val = ReceiveOp}}} = LoopBody}}],
             body = #c_apply{op = #c_var{name = Loop}, args = []}} = Core, State0)
        when ReceiveOp =:= recv_peek_message; ReceiveOp =:= recv_wait_timeout ->
    {Message, Clauses, Timeout, Action} = receive_parts(LoopBody, Loop, Core),
    {TranslatedMessage, State1} = case Message of
        none ->
            {var_node(#{~"generated" => State0#state.next_var}, Anno),
             State0#state{next_var = State0#state.next_var + 1}};
        _ -> {variable(Message), State0}
    end,
    {TranslatedTimeout, State2} = value(Timeout, State1),
    {TranslatedClauses, State3} = lists:mapfoldl(fun receive_clause/2, State2, Clauses),
    {TranslatedAction, State4} = case Timeout of
        #c_literal{val = infinity} ->
            {node(~"return", Anno, #{~"values" => [node(~"atom", Anno, #{~"value" => ~"true"})]}), State3};
        _ -> expression(Action, State3)
    end,
    {node(~"receive", Anno, #{~"message" => TranslatedMessage,
        ~"cases" => TranslatedClauses, ~"timeout" => TranslatedTimeout,
        ~"after" => TranslatedAction}), State4#state{purity = concurrent}};
%% Preserve nonrecursive compiler labels; Lean renders the shared continuation.
computation(#c_letrec{anno = Anno, defs = [{#c_var{name = Label},
             #c_fun{vars = [], body = Fallback}}], body = Body} = Core, State0) ->
    case lists:member(letrec_goto, Anno) andalso
            not lists:member(Label, cerl_trees:free_variables(Fallback)) of
        true ->
            {TranslatedFallback, State1} = expression(Fallback, State0),
            {TranslatedBody, State2} = expression(Body,
                State1#state{labels = (State1#state.labels)#{Label => true}}),
            {node(~"label", Anno, #{~"label" => function_name(Label),
                ~"continuation" => TranslatedFallback, ~"body" => TranslatedBody}),
             State2#state{labels = State0#state.labels}};
        false -> computation_local_function(Core, State0)
    end;
%% Named local functions, including comprehension loops, use the same call path.
computation(#c_letrec{defs = [{#c_var{}, #c_fun{}}]} = Core, State0) ->
    computation_local_function(Core, State0);
%% Core try catches only the protected expression, not its success continuation.
computation(#c_try{anno = Anno, arg = Arg, vars = Vars, body = Body,
                  evars = EVars, handler = Handler}, State0) ->
    {TranslatedArg, State1} = expression(Arg, State0),
    {TranslatedBody, State2} = expression(Body, State1),
    {TranslatedHandler, State3} = expression(Handler, State2),
    {node(~"try", Anno, #{~"computation" => TranslatedArg,
        ~"vars" => [variable(V) || V <- Vars], ~"body" => TranslatedBody,
        ~"exception_vars" => [variable(V) || V <- EVars],
        ~"handler" => TranslatedHandler}), State3};
%% Multiple Core return values are internal Lean products, not Erlang tuples.
computation(#c_values{anno = Anno, es = Values}, State0) ->
    {Translated, State1} = lists:mapfoldl(fun value/2, State0, Values),
    {node(~"return", Anno, #{~"values" => Translated}), State1};
%% Erlang: case X of [] -> 0; Other -> 1 end
%% Lean:
%%   match vX with
%%   | Lynx.Term.nil => Lynx.Result.ok (Lynx.Term.integer 0)
%%   | vOther => Lynx.Result.ok (Lynx.Term.integer 1)
%% Erlang: A orelse B
%% Lean: Lynx.Result.orElse a b
computation(#c_case{anno = Anno} = Case, State0) ->
    case short_circuit(Case) of
        {Kind, Badbool, _} ->
            Operands = operands(Kind, Badbool, Case),
            Chain = case Kind of
                ~"orelse" -> membership(Operands);
                ~"andalso" -> Operands
            end,
            short_circuit_chain(Kind, Badbool, Anno, Chain, State0);
        none -> computation_case(Case, State0)
    end;
%% Elixir's and/or associate to the left, so Core binds the left chain before
%% the case on it, either as the result or as the next binding. Matching on the
%% chain directly keeps a single expression, evaluated at the same point.
%% Elixir: (a and b) and c
%% Lean: Lynx.Except.andAlso (Lynx.Except.andAlso a b) c
computation(#c_let{vars = [#c_var{name = Name}], arg = Arg,
                   body = #c_case{arg = #c_var{name = Name}} = Case} = Let, State0) ->
    case left_operand(Name, Case#c_case{arg = Arg}, []) of
        true -> computation(Case#c_case{arg = Arg}, State0);
        false -> let_bind(Let, State0)
    end;
computation(#c_let{vars = [#c_var{name = Name}], arg = Arg,
                   body = #c_let{arg = #c_case{arg = #c_var{name = Name}} = Case, body = Rest} = Next} = Let,
            State0) ->
    case left_operand(Name, Case#c_case{arg = Arg}, [Rest]) of
        true -> computation(Next#c_let{arg = Case#c_case{arg = Arg}}, State0);
        false -> let_bind(Let, State0)
    end;
%% Erlang: Y = f(X), g(Y)
%% Lean: Lynx.Result.bind («f/1» vX) fun vY => «g/1» vY
computation(#c_let{} = Let, State0) ->
    let_bind(Let, State0);
%% Erlang: f(X), g(X)
%% Lean: do let _ ← «f/1» vX; «g/1» vX
computation(#c_seq{anno = Anno, arg = Arg, body = Body}, State0) ->
    {TranslatedArg, State1} = expression(Arg, State0),
    {TranslatedBody, State2} = expression(Body, State1),
    {node(~"bind", Anno, #{~"vars" => [node(~"wildcard", Anno, #{})],
        ~"computation" => TranslatedArg, ~"body" => TranslatedBody}), State2};
%% Erlang: f(X, Y)
%% Lean: «f/2» vX vY
computation(#c_apply{anno = Anno, op = #c_var{name = {_, _} = Name}, args = Args} = Core, State0) ->
    case maps:find(Name, State0#state.local_funs) of
        {ok, {Lifted, _, Captures}} ->
            expression(#c_apply{anno = Anno, op = #c_var{name = Lifted},
                               args = Args ++ Captures},
                       State0);
        error -> computation_apply(Core, State0)
    end;
%% Erlang: F(X, Y)
%% Lean: Lynx.Dispatcher.pure lynxDispatch vF #[vX, vY], or Lynx.Dispatcher.call
%% in computations returning Result
computation(#c_apply{anno = Anno, op = Op, args = Args}, State0) ->
    {Function, State1} = value(Op, State0),
    {TranslatedArgs, State2} = lists:mapfoldl(fun value/2, State1, Args),
    {node(~"fun_call", Anno, #{~"function" => Function, ~"args" => TranslatedArgs}),
     State2#state{dispatches = true}};
%% Erlang: error(Reason)
%% Lean: Lynx.Result.error (Lynx.Exception.error reason)
computation(#c_call{anno = Anno, module = #c_literal{val = erlang},
                   name = #c_literal{val = Class}, args = [Reason]}, State0)
        when Class =:= error; Class =:= throw; Class =:= exit ->
    {TranslatedReason, State1} = value(Reason, State0),
    {node(~"raise", Anno, #{~"class" => atom_to_binary(Class, utf8), ~"reason" => TranslatedReason}), State1};
%% Erlang: apply(M, F, Args) or make_fun(M, F, Arity)
%% Lean: Erlang.erlang.«apply/3» dispatcher vM vF vArgs
%% The compiler folds literal references, such as &Foo.bar/1, into function
%% literals and literal applies into calls, so these remain when computed.
%% They reach function values through the program table, which includes the
%% dynamic targets.
computation(#c_call{anno = Anno, module = #c_literal{val = erlang},
                   name = #c_literal{val = Name}, args = [_, _, _]} = Core, State0)
        when Name =:= apply; Name =:= make_fun ->
    State1 = lists:foldl(fun({Module, Function, Arity}, Acc) ->
        {_, Next} = external_function_value(Module, Function, Arity, Anno, Acc),
        Next
    end, State0, State0#state.dynamic),
    remote_computation(Core, State1);
%% Erlang: erlang:function_exported(M, F, A) or erlang:module_loaded(M), with literals
%% Lean: true or false
%% Programs run as releases do, with every module loaded, so the modules they
%% name are loaded when they exist, and export what they export now. Calls with
%% computed arguments ask the program's table, which lists the exports of the
%% modules of the dynamic targets.
computation(#c_call{anno = Anno, module = #c_literal{val = erlang},
                    name = #c_literal{val = Name}, args = Args} = Core, State)
        when (Name =:= function_exported andalso length(Args) =:= 3) orelse
             (Name =:= module_loaded andalso length(Args) =:= 1) ->
    case [Value || #c_literal{val = Value} <- Args] of
        Values when length(Values) =:= length(Args) ->
            case loaded_answer(Name, Values) of
                {ok, Answer} -> expression(#c_literal{anno = Anno, val = Answer}, State);
                error -> remote_computation(Core, State)
            end;
        _ ->
            remote_computation(Core, State)
    end;
%% Erlang: spawn(M, F, [A1, ..., An]), with literal M and F
%% Lean: Erlang.erlang.«spawn/1» applied to a function value calling M:F(A1, ..., An)
%% The arguments are values, so they are evaluated by the caller, as in Erlang.
%% spawn_link/3 and spawn_monitor/3 are translated the same way.
computation(#c_call{anno = Anno, module = #c_literal{val = erlang},
                   name = #c_literal{val = Spawn},
                   args = [#c_literal{val = Module}, #c_literal{val = Function}, Args]} = Core,
            State)
        when (Spawn =:= spawn orelse Spawn =:= spawn_link orelse Spawn =:= spawn_monitor),
             is_atom(Module), is_atom(Function) ->
    case spawn_arguments(Args) of
        {ok, Values} ->
            %% The compiler names the fun as other funs without a name.
            Fun = #c_fun{anno = Anno, vars = [], body = #c_call{anno = Anno,
                module = #c_literal{val = Module}, name = #c_literal{val = Function},
                args = Values}},
            computation(Core#c_call{args = [Fun]}, State);
        error ->
            core_error(Core, <<"spawning with arguments that are not a list of values "
                               "is not supported">>)
    end;
%% Elixir: GenServer.start_link(Module, Arg), with a literal Module
%% Lean: Lynx.Servers.GenServer.start dispatcher (atom Module)
%%         { «init/1» := some (fun v1 => ...), ... } vArg
%% The server is modeled rather than translated from OTP, and calls its
%% callbacks directly instead of through the program table, so they are
%% translated with the caller. Starting with options is not modeled.
computation(#c_call{module = #c_literal{val = 'Elixir.GenServer'},
                    name = #c_literal{val = start_link},
                    args = [#c_literal{val = Module}, Arg]} = Core, State)
        when is_atom(Module) ->
    gen_server_start(Core, Module, Arg, State);
computation(#c_call{module = #c_literal{val = 'Elixir.GenServer'},
                    name = #c_literal{val = start_link}, args = [_, _]} = Core, _State) ->
    gen_server_error(Core, <<"GenServer.start_link/2 expects a module known at compile time">>);
%% Erlang: gen_statem:start_link(Module, Arg, Opts), with a literal Module
%% Lean: Lynx.Servers.GenStatem.start dispatcher (atom Module)
%%         { «init/1» := some (fun v1 => ...), ..., hasFormatStatus := some false } vArg
%% (or Lynx.Servers.GenStatem.startWithOptions when Opts is not literal []).
%% When cut off, translate as an ordinary remote call to its cutoff stub.
computation(#c_call{anno = Anno, module = #c_literal{val = gen_statem},
                    name = #c_literal{val = start_link},
                    args = [Module, Arg, Opts]} = Core, State0) ->
    case cut_off(gen_statem, start_link, 3, Anno, State0) of
        {true, State1} ->
            remote_computation(Core, State1);
        {false, State1} ->
            gen_statem_call(Core, Module, Arg, Opts, State1)
    end;
%% Erlang: P ! M
%% Lean: as erlang:send(P, M), which the operator is an alias of
computation(#c_call{module = #c_literal{val = erlang}, name = #c_literal{val = '!'} = Name,
                    args = [_, _]} = Core, State) ->
    computation(Core#c_call{name = Name#c_literal{val = send}}, State);
%% Erlang: other:f(X)
%% Lean: Erlang.other.«f/1» vX
%% Erlang: ?MODULE:f(X) (non-builtin)
%% Lean: «f/1» vX
computation(#c_call{module = #c_literal{val = Module}, name = #c_literal{val = Name}} = Core,
            State)
        when is_atom(Module), is_atom(Name) ->
    remote_computation(Core, State);
%% Erlang: M:F(A1, ..., An), with a computed module or function
%% Lean: as apply(M, F, [A1, ..., An])
computation(#c_call{anno = Anno, module = Module, name = Name, args = Args}, State) ->
    List = lists:foldr(fun(Arg, Tail) -> #c_cons{anno = Anno, hd = Arg, tl = Tail} end,
        #c_literal{anno = Anno, val = []}, Args),
    computation(#c_call{anno = Anno, module = #c_literal{val = erlang},
        name = #c_literal{val = apply}, args = [Module, Name, List]}, State);
computation(#c_primop{anno = Anno, name = #c_literal{val = Op}, args = Args}, State) ->
    prim_op(Op, Anno, Args, State);
%% Integer construction is a computation: invalid values or sizes raise badarg.
computation(#c_binary{anno = Anno, segments = Segments}, State0) ->
    {Translated, State1} = lists:mapfoldl(fun binary_segment/2, State0, Segments),
    {node(~"bitstring_constructor", Anno, #{~"segments" => Translated}), State1};
%% Construction remains a value; updates may fail and are computations.
computation(#c_map{arg = #c_literal{val = Base}, is_pat = false} = Map, State0)
        when is_map(Base), map_size(Base) =:= 0 ->
    case lists:all(fun(#c_map_pair{op = #c_literal{val = assoc}}) -> true;
                     (_) -> false end, Map#c_map.es) of
        true ->
            {Translated, State1} = value(Map, State0),
            {node(~"return", Map#c_map.anno, #{~"values" => [Translated]}), State1};
        false -> map_update(Map, State0)
    end;
computation(#c_map{is_pat = false} = Map, State0) ->
    map_update(Map, State0);
%% Everything else (literals, cons, etc)
%% Lean: Lynx.Result.ok (Lynx.Term.integer 0)
computation(Value, State0) when is_record(Value, c_literal); is_record(Value, c_var);
                                is_record(Value, c_fun); is_record(Value, c_cons);
                                is_record(Value, c_tuple) ->
    {Translated, State1} = value(Value, State0),
    {node(~"return", cerl:get_ann(Value), #{~"values" => [Translated]}), State1};
computation(Core, _State) ->
    unsupported(Core).

%% The servers and client roles of a server law, given as
%% {Name, Module, Argument} or {Name, Module, Argument, Behaviour}, with their
%% callbacks translated as for GenServer.start_link/2 (or gen_statem:start_link/3
%% when Behaviour is gen_statem) and their arguments as values, in the
%% translation context of the law's module, and the law's collector of the
%% servers' histories, {Module, Argument}, if it gives one. Arguments may hold
%% the law's variables.
-spec server_law(module(),
                 [{atom(), module(), cerl:cerl()} | {atom(), module(), cerl:cerl(), gen_server | gen_statem}],
                 [{atom(), module(), cerl:cerl()}],
                 none | {module(), cerl:cerl()}, #{term() => binary()}, map(),
                 {term(), fun((term(), module(), atom() | {exported, atom()}, arity(), list(), map()) ->
                     {{purity(), boolean()} | undefined | boolean(), map(), term()} | local)}) ->
    {ok, [map()], [map()], none | map(), boolean(), map(), term()} | {error, list(), binary()}.
server_law(Module, Servers, Roles, Collector, Literals, Funs, Remote) ->
    try
        State0 = #state{module = Module, defs = #{}, translated = #{}, literals = Literals,
                        funs = Funs, remote = Remote},
        Encode = fun(Behaviour, Keys) ->
            fun({Name, Callee, Arg}, Acc0) ->
                {Callbacks, Acc1} = behaviour_callbacks([], Behaviour, Callee, Acc0),
                {[TranslatedName, TranslatedModule, TranslatedArg], Acc2} = lists:mapfoldl(fun value/2, Acc1,
                    [#c_literal{val = Name}, #c_literal{val = Callee}, Arg]),
                Entry = #{~"name" => TranslatedName, ~"module" => TranslatedModule,
                          ~"callbacks" => Callbacks, ~"argument" => TranslatedArg},
                {maps:with(Keys, Entry), Acc2}
            end
        end,
        EncodeServer = fun
            ({Name, Callee, Arg}, Acc0) ->
                (Encode(gen_server, [~"name", ~"module", ~"callbacks", ~"argument"]))(
                    {Name, Callee, Arg}, Acc0);
            ({Name, Callee, Arg, gen_server}, Acc0) ->
                (Encode(gen_server, [~"name", ~"module", ~"callbacks", ~"argument"]))(
                    {Name, Callee, Arg}, Acc0);
            ({Name, Callee, Arg, gen_statem}, Acc0) ->
                {Entry0, Acc1} = (Encode(gen_statem, [~"name", ~"module", ~"callbacks", ~"argument"]))(
                    {Name, Callee, Arg}, Acc0),
                {HasFormatStatus1, Acc2} = exported(Callee, format_status, 1, [], Acc1),
                {HasFormatStatus2, Acc3} = exported(Callee, format_status, 2, [], Acc2),
                Entry1 = Entry0#{~"behaviour" => ~"gen_statem"},
                Entry = case HasFormatStatus1 orelse HasFormatStatus2 of
                    true -> Entry1#{~"has_format_status" => true};
                    false -> Entry1
                end,
                {Entry, Acc3}
        end,
        %% A role names its clients' module only through their callbacks.
        {TranslatedServers, State1} = lists:mapfoldl(EncodeServer, State0, Servers),
        {TranslatedRoles, State2} = lists:mapfoldl(
            Encode('Elixir.Lynx.Client', [~"name", ~"callbacks", ~"argument"]), State1, Roles),
        %% The law's collector of the servers' histories, if it gives one.
        {TranslatedCollector, State3} =
            case Collector of
                none -> {none, State2};
                {CollectorModule, CollectorArg} ->
                    (Encode('Elixir.Lynx.Collector', [~"callbacks", ~"argument"]))(
                        {collector, CollectorModule, CollectorArg}, State2)
            end,
        {Context, _Callback} = State3#state.remote,
        {ok, TranslatedServers, TranslatedRoles, TranslatedCollector, State3#state.dispatches,
         State3#state.funs, Context}
    catch
        throw:{error, Core, Reason} -> {error, cerl:get_ann(Core), Reason}
    end.

%% Starts a server of a literal module, see the computation clause for
%% GenServer.start_link/2. OTP gives the servers of supervisor and
%% supervisor_bridge another initial call, which is not modeled.
gen_server_start(Core, Module, _Arg, _State)
        when Module =:= supervisor; Module =:= supervisor_bridge ->
    gen_server_error(Core, <<"starting ", (atom_to_binary(Module))/binary,
                             " servers is not supported">>);
gen_server_start(#c_call{anno = Anno} = Core, Module, Arg, State0) ->
    {Callbacks, State1} = behaviour_callbacks(Anno, gen_server, Module, State0),
    {TranslatedModule, State2} = value(#c_literal{anno = Anno, val = Module}, State1),
    {TranslatedArg, State3} = value(Arg, State2),
    {node(~"gen_server", Anno, #{~"module" => TranslatedModule,
                                 ~"callbacks" => Callbacks,
                                 ~"argument" => TranslatedArg}),
     intercepted_purity(Core, State3)}.

gen_server_error(Core, Reason) ->
    core_error(Core, Reason).

%% Starts a gen_statem of a literal module, see the computation clause for
%% gen_statem:start_link/3. Only modeled callbacks are translated; exporting
%% format_status/1 or format_status/2 is recorded without translating them.
gen_statem_start(#c_call{anno = Anno} = Core, Module, Arg, Opts, State0) ->
    {Callbacks, State1} = behaviour_callbacks(Anno, gen_statem, Module, State0),
    {HasFormatStatus1, State2} = exported(Module, format_status, 1, Anno, State1),
    {HasFormatStatus2, State3} = exported(Module, format_status, 2, Anno, State2),
    {TranslatedModule, State4} = value(#c_literal{anno = Anno, val = Module}, State3),
    {TranslatedArg, State5} = value(Arg, State4),
    Fields0 = #{~"module" => TranslatedModule,
                ~"callbacks" => Callbacks,
                ~"argument" => TranslatedArg},
    Fields1 = case HasFormatStatus1 orelse HasFormatStatus2 of
        true -> Fields0#{~"has_format_status" => true};
        false -> Fields0
    end,
    {Fields, State6} = gen_statem_options(Opts, Fields1, State5),
    {node(~"gen_statem", Anno, Fields),
     intercepted_purity(Core, State6)}.

gen_statem_call(Core, Module, Arg, #c_literal{val = Opts} = OptsCore, State)
        when not is_list(Opts) ->
    gen_statem_invalid(Core, Module, Arg, OptsCore, State);
gen_statem_call(Core, #c_literal{val = Module} = ModCore, Arg, Opts, State)
        when not is_atom(Module) ->
    gen_statem_invalid(Core, ModCore, Arg, Opts, State);
gen_statem_call(Core, #c_literal{val = Module}, Arg, Opts, State)
        when is_atom(Module) ->
    gen_statem_start(Core, Module, Arg, Opts, State);
gen_statem_call(Core, _Module, _Arg, _Opts, _State) ->
    gen_server_error(Core, <<"gen_statem:start_link/3 expects a module known at compile time">>).

gen_statem_invalid(#c_call{anno = Anno} = Core, Module, Arg, Opts, State0) ->
    {TranslatedModule, State1} = value(Module, State0),
    {TranslatedArg, State2} = value(Arg, State1),
    Fields0 = #{~"module" => TranslatedModule,
                ~"callbacks" => [],
                ~"argument" => TranslatedArg},
    {Fields, State3} = gen_statem_options(Opts, Fields0, State2),
    {node(~"gen_statem", Anno, Fields),
     intercepted_purity(Core, State3)}.

gen_statem_options(#c_literal{val = []}, Fields, State) ->
    {Fields, State};
gen_statem_options(Opts, Fields, State0) ->
    {TranslatedOpts, State1} = value(Opts, State0),
    {Fields#{~"options" => TranslatedOpts}, State1}.

%% The callbacks of Behaviour a module exports, translated so that Lean builds
%% the process from them. The remote callback leaves out those `use GenServer`
%% injected. OTP calls callbacks only once it needs them, so those
%% the module does not define are left out, and Lean raises undef for them.
behaviour_callbacks(Anno, Behaviour, Module, State0) ->
    {Callbacks, State1} = lists:mapfoldl(fun(Callback, Acc) ->
        behaviour_callback(Anno, Module, Callback, Acc)
    end, State0, behaviour_callback_list(Behaviour)),
    {[C || C <- Callbacks, C =/= none], State1}.

behaviour_callback_list(gen_statem) ->
    %% Only translate callbacks that Lynx.Servers.GenStatem invokes; unmodeled
    %% callbacks (format_status/1,2, code_change/4, 'StateName'/3) are skipped
    %% so their bodies need not translate.
    [Callback || Callback <- gen_statem:behaviour_info(callbacks),
                 lists:member(Callback, [{init, 1}, {callback_mode, 0},
                                         {handle_event, 4}, {terminate, 3}])];
behaviour_callback_list(Behaviour) ->
    Behaviour:behaviour_info(callbacks).

%% A callback the module defines, as a call to it from fresh variables, or none.
behaviour_callback(Anno, Module, {Name, Arity}, State0) ->
    Vars = [#c_var{anno = Anno, name = list_to_atom("lynx_callback_" ++ integer_to_list(Index))}
            || Index <- lists:seq(1, Arity)],
    Call = #c_call{anno = Anno, module = #c_literal{val = Module},
                   name = #c_literal{val = Name}, args = Vars},
    case defined(Module, Name, Arity, Anno, State0) of
        {true, State1} ->
            {Translated, State2} = remote_computation(Call, State1),
            {#{~"name" => atom_to_binary(Name), ~"arity" => Arity,
               ~"vars" => [variable(Var) || Var <- Vars], ~"call" => Translated}, State2};
        {false, State1} ->
            {none, State1}
    end.

%% The purity of an intercepted call, which the remote callback reports.
intercepted_purity(#c_call{anno = Anno, module = #c_literal{val = Caller},
                           name = #c_literal{val = Name}, args = Args}, State0) ->
    {Context, Callback} = State0#state.remote,
    {Callee, Funs, NewContext} =
        Callback(Context, Caller, Name, length(Args), Anno, State0#state.funs),
    call_purity(Callee, State0#state{funs = Funs, remote = {NewContext, Callback}}).

%% What a release answers when a module is named by a literal: a module is
%% loaded when its BEAM exists, and exports what the BEAM does, as the exports
%% the program's table lists. Modules are not loaded to answer. Arguments the
%% BIF rejects are left to the runtime.
loaded_answer(module_loaded, [Module]) when is_atom(Module) ->
    {ok, beam_exports(Module) =/= error};
loaded_answer(function_exported, [Module, Function, Arity])
        when is_atom(Module), is_atom(Function), is_integer(Arity),
             Arity >= -(1 bsl 59), Arity < 1 bsl 59 ->
    %% OTP reduces arities to 32 bits.
    case beam_exports(Module) of
        {ok, Exports} -> {ok, lists:member({Function, Arity band 16#FFFFFFFF}, Exports)};
        error -> {ok, false}
    end;
loaded_answer(_, _) ->
    error.

%% The exports of a module's BEAM: on the code path, recorded by Lynx.Recorder
%% for modules compiled in memory, or those of the modules built into the runtime.
beam_exports(Module) ->
    case code:which(Module) of
        preloaded ->
            {ok, Module:module_info(exports)};
        File when is_list(File), File =/= [] ->
            chunk_exports(File);
        _ ->
            try 'Elixir.Lynx.Recorder':fetch(Module) of
                {ok, Beam} -> chunk_exports(Beam);
                error -> error
            catch
                exit:_ -> error
            end
    end.

chunk_exports(Beam) ->
    case beam_lib:chunks(Beam, [exports]) of
        {ok, {_, [{exports, Exports}]}} -> {ok, Exports};
        _ -> error
    end.

%% Calls with a literal module and function, to builtins, other modules, or
%% this module.
remote_computation(#c_call{anno = Anno, module = #c_literal{val = Module},
                           name = #c_literal{val = Name}, args = Args}, State0) ->
    Arity = length(Args),
    case State0#state.dispatch of
        {Module, #{{Name, Arity} := Local}, _, _, _} ->
            expression(#c_apply{anno = Anno, op = #c_var{name = Local}, args = Args}, State0);
        _ ->
            remote_call(Module, Name, Args, Anno, State0)
    end.

%% Whether a module exports a function without translating its body.
exported(Module, Name, Arity, Anno, State) ->
    {Context, Callback} = State#state.remote,
    {Exported, Funs, NewContext} =
        Callback(Context, Module, {exported, Name}, Arity, Anno, State#state.funs),
    {Exported, State#state{funs = Funs, remote = {NewContext, Callback}}}.

%% Whether a remote function is cut off by the translation.
cut_off(Module, Name, Arity, Anno, State) ->
    {Context, Callback} = State#state.remote,
    {Cut, Funs, NewContext} =
        Callback(Context, Module, {cut, Name}, Arity, Anno, State#state.funs),
    {Cut, State#state{funs = Funs, remote = {NewContext, Callback}}}.

%% Whether a module exports a function, which OTP requires to call it by
%% name. The remote callback loads other modules, and reports functions they
%% do not export as undefined.
defined(Module, Name, Arity, Anno, State) ->
    {Context, Callback} = State#state.remote,
    case Callback(Context, Module, Name, Arity, Anno, State#state.funs) of
        {undefined, Funs, NewContext} ->
            {false, State#state{funs = Funs, remote = {NewContext, Callback}}};
        local ->
            {true, State};
        {_Callee, Funs, NewContext} ->
            {true, State#state{funs = Funs, remote = {NewContext, Callback}}}
    end.

remote_call(Module, Name, Args, Anno, State0) ->
    Arity = length(Args),
    {Context, Callback} = State0#state.remote,
    case Callback(Context, Module, Name, Arity, Anno, State0#state.funs) of
        {undefined, _, _} ->
            core_error(#c_call{anno = Anno, module = #c_literal{val = Module},
                               name = #c_literal{val = Name}, args = Args},
                <<"undefined function ", ('Elixir.Exception':format_mfa(Module, Name, Arity))/binary>>);
        local when Module =:= State0#state.module ->
            expression(#c_apply{anno = Anno, op = #c_var{name = {Name, Arity}}, args = Args},
                State0);
        {Callee, NewFuns, NewContext} ->
            {TranslatedArgs, State1} = lists:mapfoldl(fun value/2,
                State0#state{funs = NewFuns, remote = {NewContext, Callback}}, Args),
            Call = remote_call_node(module_name(Module), atom_to_binary(Name, utf8),
                TranslatedArgs, Callee, Anno),
            {Call, call_purity(Callee, State1)}
    end.

%% Core lowers orelse and andalso to a case on the left operand, raising badarg
%% on other values unless the compiler knows the operand is a Boolean. Elixir
%% lowers its strict and/or the same way, matching false first and raising
%% {badbool, Op, Value} instead. When Elixir's operators nest to the left, the
%% outer cases raise case_clause, which cannot happen for Boolean operands. The
%% combinators keep the short circuit: the right operand is selected only after
%% the left one returns.
short_circuit(#c_case{arg = #c_values{}}) ->
    none;
short_circuit(#c_case{clauses = [
        #c_clause{pats = [#c_literal{val = FirstVal}], guard = #c_literal{val = true}, body = FirstBody} = First,
        #c_clause{pats = [#c_literal{val = SecondVal}], guard = #c_literal{val = true}, body = SecondBody}
        | Rest]} = Case) when {FirstVal, SecondVal} =:= {true, false}; {FirstVal, SecondVal} =:= {false, true} ->
    {OnTrue, OnFalse} = case FirstVal of
        true -> {FirstBody, SecondBody};
        false -> {SecondBody, FirstBody}
    end,
    Raises = case Rest of
        [] ->
            case lists:member(compiler_generated, cerl:get_ann(First)) of
                true -> any;
                false -> none
            end;
        [#c_clause{pats = [#c_var{name = Var}], guard = #c_literal{val = true}, body = Raise}] ->
            fallback_raise(Raise, Var);
        _ -> none
    end,
    Badbool = case Raises of
        any -> false;
        badarg -> false;
        {badbool, Op} -> Op;
        case_clause ->
            case boolean(cerl:case_arg(Case)) of
                true -> false;
                false -> none
            end;
        none -> none
    end,
    case {Badbool, OnTrue, OnFalse} of
        {none, _, _} -> none;
        {_, #c_literal{val = true}, Right} when Badbool =/= 'and' ->
            {~"orelse", Badbool =:= 'or', Right};
        {_, Right, #c_literal{val = false}} when Badbool =/= 'or' ->
            {~"andalso", Badbool =:= 'and', Right};
        _ -> none
    end;
short_circuit(_) ->
    none.

%% The operands of a right-nested chain of the same operator and error.
operands(Kind, Badbool, Expression) ->
    case short_circuit(Expression) of
        {Kind, Badbool, Right} -> [cerl:case_arg(Expression) | operands(Kind, Badbool, Right)];
        _ -> [Expression]
    end.

short_circuit_chain(_Kind, _Badbool, _Anno, [Last], State) ->
    operand(Last, State);
short_circuit_chain(Kind, Badbool, Anno, [Left | Rest], State0) ->
    {TranslatedLeft, State1} = operand(Left, State0),
    {TranslatedRight, State2} = short_circuit_chain(Kind, Badbool, Anno, Rest, State1),
    Fields = #{~"left" => TranslatedLeft, ~"right" => TranslatedRight},
    {node(Kind, Anno, case Badbool of
        true -> Fields#{~"badbool" => true};
        false -> Fields
    end), State2}.

operand({in, Anno, Var, Literals}, State0) ->
    {Value, State1} = value(Var, State0),
    {Elements, State2} = lists:mapfoldl(fun(Literal, Acc) -> value(cerl:abstract(Literal), Acc) end,
                                        State1, Literals),
    {node(~"in", Anno, #{~"value" => Value, ~"elements" => Elements}), State2};
operand(Expression, State) ->
    expression(Expression, State).

%% Runs of exact comparisons between one variable and literals, as expanded from
%% guard macros such as X =:= $1 orelse X =:= $2, become a single membership test
%% over a flat list of the literals, compared exactly. Neither form raises.
membership([]) ->
    [];
membership([Operand | Rest] = Operands) ->
    case literal_equality(Operand) of
        {Name, Var, _} ->
            {Run, After} = lists:splitwith(fun(Other) ->
                case literal_equality(Other) of
                    {Name, _, _} -> true;
                    _ -> false
                end
            end, Operands),
            case Run of
                [_, _ | _] ->
                    Literals = [Literal || Equality <- Run, {_, _, Literal} <- [literal_equality(Equality)]],
                    [{in, cerl:get_ann(Operand), Var, Literals} | membership(After)];
                _ ->
                    [Operand | membership(Rest)]
            end;
        none ->
            [Operand | membership(Rest)]
    end.

%% == only differs from =:= on numbers, so it is exact for atoms and bitstrings.
literal_equality(#c_call{module = #c_literal{val = erlang}, name = #c_literal{val = Op},
                         args = [Left, Right]}) when Op =:= '=:='; Op =:= '==' ->
    case {Left, Right} of
        {#c_var{name = Name} = Var, #c_literal{val = Literal}} -> exact_equality(Op, Name, Var, Literal);
        {#c_literal{val = Literal}, #c_var{name = Name} = Var} -> exact_equality(Op, Name, Var, Literal);
        _ -> none
    end;
literal_equality(_) ->
    none.

exact_equality('=:=', Name, Var, Literal) ->
    {Name, Var, Literal};
exact_equality('==', Name, Var, Literal) when is_atom(Literal); is_bitstring(Literal) ->
    {Name, Var, Literal};
exact_equality('==', _Name, _Var, _Literal) ->
    none.

fallback_raise(#c_call{module = #c_literal{val = erlang}, name = #c_literal{val = error},
                       args = [#c_tuple{es = [#c_literal{val = badarg}, #c_var{name = Var}]}]}, Var) ->
    badarg;
fallback_raise(#c_call{module = #c_literal{val = erlang}, name = #c_literal{val = error},
                       args = [#c_tuple{es = [#c_literal{val = badbool}, #c_literal{val = Op},
                                              #c_var{name = Var}]}]}, Var)
        when Op =:= 'and'; Op =:= 'or' ->
    {badbool, Op};
fallback_raise(#c_primop{name = #c_literal{val = match_fail},
                         args = [#c_tuple{es = [#c_literal{val = case_clause}, #c_var{name = Var}]}]},
               Var) ->
    case_clause;
fallback_raise(_, _) ->
    none.

%% Whether an expression returns a Boolean whenever it returns: comparisons,
%% type tests, and short circuits whose right operands are Booleans, including
%% after the bindings that compute their arguments.
boolean(#c_literal{val = Value}) ->
    is_boolean(Value);
boolean(#c_call{module = #c_literal{val = erlang}, name = #c_literal{val = Name}, args = Args}) ->
    erl_internal:comp_op(Name, length(Args)) orelse
        erl_internal:new_type_test(Name, length(Args)) orelse
        erl_internal:bool_op(Name, length(Args));
boolean(#c_let{body = Body}) ->
    boolean(Body);
boolean(#c_seq{body = Body}) ->
    boolean(Body);
boolean(#c_case{} = Case) ->
    case short_circuit(Case) of
        {_, _, Right} -> boolean(Right);
        none -> false
    end;
boolean(_) ->
    false.

%% Whether a short-circuit case is the only use of its bound left operand.
left_operand(Name, #c_case{clauses = Clauses} = Case, Others) ->
    short_circuit(Case) =/= none andalso
        not lists:any(fun(Tree) -> lists:member(Name, cerl_trees:free_variables(Tree)) end,
                      Clauses ++ Others).

let_bind(#c_let{anno = Anno, vars = Vars, arg = Arg, body = Body}, State0) ->
    {TranslatedArg, State1} = expression(Arg, State0),
    {TranslatedBody, State2} = expression(Body, State1),
    {node(~"bind", Anno, #{~"vars" => [variable(V) || V <- Vars],
        ~"computation" => TranslatedArg, ~"body" => TranslatedBody}), State2}.

computation_case(#c_case{anno = Anno, arg = Arg, clauses = Clauses0}, State0) ->
    Clauses = segment_patterns(Clauses0),
    {Translated, Next} = expression(Arg, State0),
    {Args, Bind, State1} = case Translated of
        #{~"kind" := ~"return", ~"values" := Values} ->
            {Values, none, Next};
        _ ->
            [#c_clause{pats = Patterns} | _] = Clauses,
            {Vars, BoundState} = lists:mapfoldl(fun(_, Acc) ->
                Var = var_node(#{~"generated" => Acc#state.next_var}, Anno),
                {Var, Acc#state{next_var = Acc#state.next_var + 1}}
            end, Next, lists:seq(1, length(Patterns))),
            {Vars, {Vars, Translated}, BoundState}
    end,
    Scrutinees = case Arg of
        #c_values{es = Elements} -> Elements;
        _ -> [Arg]
    end,
    {TranslatedClauses, State2} = lists:mapfoldl(fun(#c_clause{pats = Patterns} = Clause, Acc) ->
        Facts = Acc#state.size_facts,
        Bound = [Binding || {Scrutinee, Pattern} <- lists:zip(Scrutinees, Patterns, trim),
                            Fact <- [size_fact(Scrutinee, Facts)], Fact =/= unknown,
                            Binding <- pattern_facts(Pattern, Fact, false)],
        {TranslatedClause, ClauseState} =
            clause(Clause, Acc#state{size_facts = maps:merge(Facts, maps:from_list(Bound))}),
        {TranslatedClause, ClauseState#state{size_facts = Facts}}
    end, State1, Clauses),
    Match = node(~"match", Anno, #{~"expressions" => Args, ~"cases" => TranslatedClauses}),
    case Bind of
        none -> {Match, State2};
        {Binders, Computation} ->
            {node(~"bind", Anno, #{~"vars" => Binders,
                ~"computation" => Computation, ~"body" => Match}), State2}
    end.

%% Literal bitstring patterns become Lean constructor patterns, unless another
%% clause matches segments at the same position. Lean then extracts from that
%% position in every clause, rather than also matching it against a
%% constructor: functional induction cannot be derived for recursion over the
%% remaining bits when a constructor match on the input precedes extractions.
segment_patterns([#c_clause{pats = Patterns} | _] = Clauses) ->
    Positions = [Position || Position <- lists:seq(1, length(Patterns)),
        lists:any(fun(#c_clause{pats = Pats}) ->
            case lists:nth(Position, Pats) of
                #c_binary{segments = Segments} -> binary_pattern_literal(Segments, <<>>) =:= error;
                _ -> false
            end
        end, Clauses)],
    [Clause#c_clause{pats = [segment_pattern(Pattern, lists:member(Position, Positions)) ||
        {Position, Pattern} <- lists:enumerate(Pats)]} || #c_clause{pats = Pats} = Clause <- Clauses];
segment_patterns([]) ->
    [].

segment_pattern(#c_binary{anno = Anno} = Pattern, true) ->
    Pattern#c_binary{anno = [lynx_segments | Anno]};
segment_pattern(Pattern, _) ->
    Pattern.

computation_local_function(Letrec, State) ->
    local_function(Letrec, fun expression/2, State).

%% Lifts a local function and translates the letrec's body with it in scope.
local_function(#c_letrec{anno = Anno, defs = [{#c_var{name = Loop},
             #c_fun{vars = Vars} = Fun}], body = Body}, Translate, State0) ->
    Captures = local_captures(Fun, State0, [Loop]),
    Name = local_function_name(Loop, length(Captures) + length(Vars), State0),
    Root = maps:get(State0#state.name, State0#state.local_roots, State0#state.name),
    %% A named fun and its self-references share one name.
    {Compiled, State0a} = compiled_name(Fun, State0),
    %% Keep recursive arguments first for structural purity proofs.
    LiftedFun = generator_widths(Anno, Fun#c_fun{vars = Vars ++ Captures}),
    State1 = State0a#state{
        local_funs = (State0a#state.local_funs)#{Loop => {Name, Compiled, Captures}},
        defs = (State0a#state.defs)#{Name => {function, LiftedFun}},
        local_roots = (State0a#state.local_roots)#{Name => Root}},
    {TranslatedBody, State2} = Translate(Body, State1),
    {TranslatedBody, State2#state{local_funs = State0#state.local_funs}}.

%% Whether a letrec is the loop OTP lowers a receive to.
receive_loop(#c_letrec{defs = [{#c_var{name = Loop}, #c_fun{vars = [], body = #c_let{arg = #c_primop{
                 name = #c_literal{val = ReceiveOp}}}}}],
             body = #c_apply{op = #c_var{name = Loop}, args = []}}) ->
    ReceiveOp =:= recv_peek_message orelse ReceiveOp =:= recv_wait_timeout;
receive_loop(_) ->
    false.

%% Erlang repeats a bitstring generator forever when its pattern consumes no
%% bits. Comprehensions raise badarg instead: patterns whose widths are all zero
%% literals always raise, and variable widths that may be zero are checked on
%% each iteration. The checks also give Lean the facts to prove that the loop
%% consumes bits.
generator_widths(Anno, #c_fun{body = #c_case{clauses = Clauses} = Case} = Fun) ->
    case lists:member(list_comprehension, Anno) of
        true ->
            Sizes = lists:usort([cerl:set_ann(Size, []) ||
                #c_clause{pats = Patterns} <- Clauses, #c_binary{segments = Segments} = Pattern <- Patterns,
                Consumed <- [generator_segments(Segments)], Consumed =/= [],
                not lists:any(fun consumes_bits/1, Consumed),
                #c_bitstr{size = Size} <- Consumed,
                not lists:member(cerl:set_ann(Size, []),
                                 [cerl:set_ann(Var, []) || Var <- cerl:pat_vars(Pattern)])]),
            case lists:partition(fun cerl:is_c_var/1, Sizes) of
                {[], []} ->
                    Fun;
                {Variables, []} ->
                    Fun#c_fun{anno = cerl:get_ann(Fun) ++ [{lynx_nonzero_widths, Variables}]};
                {_, _Literals} ->
                    %% Literal zero widths never consume bits, even from an empty input.
                    Fun#c_fun{body = cerl:ann_c_call(cerl:get_ann(Case), cerl:c_atom(erlang),
                                                     cerl:c_atom(error), [cerl:c_atom(badarg)])}
            end;
        false ->
            Fun
    end;
generator_widths(_Anno, Fun) ->
    Fun.

%% Segments matched before the remaining bits, which are passed to the next iteration.
generator_segments(Segments) ->
    case lists:reverse(Segments) of
        [#c_bitstr{size = #c_literal{val = all}} | Consumed] -> lists:reverse(Consumed);
        _ -> Segments
    end.

consumes_bits(#c_bitstr{type = #c_literal{val = Type}}) when Type =:= utf8; Type =:= utf16; Type =:= utf32 ->
    true;
consumes_bits(#c_bitstr{size = #c_literal{val = Size}}) ->
    is_integer(Size) andalso Size > 0;
consumes_bits(#c_bitstr{}) ->
    false.

%% Local functions are named after the function that defines them and the name
%% the compiler gives them, such as '-filter/2-lc$^0/1-' for the comprehension of
%% lists:filter/2, so their names do not depend on what else is translated.
%% Nested local functions are named after the outermost function, as the compiler
%% names them uniquely within it. Other local functions are numbered.
local_function_name({Loop, LoopArity}, Arity, #state{name = Name, local_roots = Roots, defs = Definitions} = State)
        when is_atom(Loop) ->
    case maps:get(Name, Roots, Name) of
        {Function, FunctionArity} when is_atom(Function) ->
            Base = lists:flatten(io_lib:format("-~ts/~b-~ts/~b-", [Function, FunctionArity, Loop, LoopArity])),
            unique_function_name(Base, 0, Arity, Definitions);
        _ ->
            local_function_name(none, Arity, State)
    end;
local_function_name(_Loop, Arity, #state{translated = Translated, defs = Definitions}) ->
    unique_function_name("lynx_local_", map_size(Translated), Arity, Definitions).

unique_function_name(Base, Index, Arity, Definitions) ->
    Suffix = case Base of
        "lynx_local_" -> integer_to_list(Index);
        _ when Index =:= 0 -> "";
        _ -> integer_to_list(Index) ++ "-"
    end,
    Name = {list_to_atom(Base ++ Suffix), Arity},
    case maps:is_key(Name, Definitions) of
        true -> unique_function_name(Base, Index + 1, Arity, Definitions);
        false -> Name
    end.

%% A closure calling an enclosing local function also needs that function's
%% captured environment, even when those variables are absent from its syntax.
local_captures(Fun, State, Ignored) ->
    Free = cerl_trees:free_variables(Fun) ++ pattern_used_variables(Fun),
    Indirect = lists:append([Captures || Name <- Free,
        not lists:member(Name, Ignored),
        {ok, {_, _, Captures}} <- [maps:find(Name, State#state.local_funs)]]),
    Names = lists:usort([V || V <- Free, not is_tuple(V)] ++
                        [V || #c_var{name = V} <- Indirect]),
    [#c_var{name = V} || V <- Names].

%% cerl_trees:free_variables/1 omits variables patterns use rather than bind:
%% sizes in bitstring patterns, such as N in <<X:N>>, and keys in map patterns,
%% such as K in #{K := V}. Those bound outside the function are captures.
pattern_used_variables(Fun) ->
    {Sizes, Bound} = cerl_trees:fold(fun
        (#c_bitstr{size = #c_var{name = Name}}, {Sizes, Bound}) -> {[Name | Sizes], Bound};
        (#c_map_pair{op = #c_literal{val = exact}, key = #c_var{name = Name}}, {Sizes, Bound}) ->
            {[Name | Sizes], Bound};
        (#c_fun{vars = Vars}, {Sizes, Bound}) -> {Sizes, var_names(Vars) ++ Bound};
        (#c_let{vars = Vars}, {Sizes, Bound}) -> {Sizes, var_names(Vars) ++ Bound};
        (#c_try{vars = Vars, evars = EVars}, {Sizes, Bound}) ->
            {Sizes, var_names(Vars ++ EVars) ++ Bound};
        (#c_letrec{defs = Defs}, {Sizes, Bound}) ->
            {Sizes, var_names([Name || {Name, _} <- Defs]) ++ Bound};
        (#c_clause{} = Clause, {Sizes, Bound}) ->
            {Sizes, var_names(cerl:pat_list_vars(cerl:clause_pats(Clause))) ++ Bound};
        (_, Acc) -> Acc
    end, {[], []}, Fun),
    lists:usort(Sizes) -- Bound.

var_names(Vars) -> [Name || #c_var{name = Name} <- Vars].

computation_apply(#c_apply{anno = Anno, op = #c_var{name = Name}, args = Args} = Core, State0) ->
    case maps:is_key(Name, State0#state.labels) of
        true when Args =:= [] ->
            {node(~"jump", Anno, #{~"label" => function_name(Name)}), State0};
        true -> unsupported(Core);
        false when is_map_key(Name, State0#state.defs),
                   element(1, map_get(Name, State0#state.defs)) =:= cutoff ->
            %% Cut off functions are defined in a file of their own, by their
            %% qualified names, and do not return.
            {TranslatedArgs, State1} = lists:mapfoldl(fun value/2, State0, Args),
            State2 = translate_def(Name, State1),
            {FunctionName, _} = Name,
            {remote_call_node(module_name(State2#state.module), atom_to_binary(FunctionName, utf8),
                              TranslatedArgs, {pure, false}, Anno), State2};
        false ->
            {TranslatedArgs, State1} = lists:mapfoldl(fun value/2, State0, Args),
            State2 = translate_def(Name, State1),
            Calls = case State2#state.name of
                Name -> State2#state.local_calls;
                _ -> (State2#state.local_calls)#{Name => true}
            end,
            SizeCall = {Name, [size_fact(Arg, State2#state.size_facts) || Arg <- Args]},
            {local_call_node(function_name(Name), TranslatedArgs, Anno),
             State2#state{local_calls = Calls, size_calls = [SizeCall | State2#state.size_calls]}}
    end.

%% Erlang: f([]) -> ok.
%% Core inserts match_fail for arguments that match no function clause, with
%% a tuple of function_clause and the arguments, which the compiler folds into
%% a literal when they are known, as in (fun(a) -> ok end)(b). Erlang raises
%% function_clause alone.
%% Lean (the generated fallback body):
%%   Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))
%% The writable binary primop only preallocates storage; its Erlang value is empty.
prim_op(bs_init_writable, Anno, [#c_literal{}], State) ->
    expression(#c_literal{anno = Anno, val = <<>>}, State);
prim_op(match_fail, Anno, [#c_literal{val = Reason}], State)
        when tuple_size(Reason) > 0, element(1, Reason) =:= function_clause ->
    {error_node(function_clause, Anno), State};
prim_op(match_fail, Anno, [#c_tuple{es = [#c_literal{val = function_clause} | _]}], State) ->
    {error_node(function_clause, Anno), State};
%% The runtime retains class and reason, but does not record stack frames.
prim_op(build_stacktrace, Anno, [Trace], State0) ->
    {Translated, State1} = value(Trace, State0),
    {node(~"stacktrace", Anno, #{~"exception" => Translated}), State1};
prim_op(raise, Anno, [Trace, Reason], State0) ->
    {TranslatedTrace, State1} = value(Trace, State0),
    {TranslatedReason, State2} = value(Reason, State1),
    {node(~"reraise", Anno, #{~"exception" => TranslatedTrace,
        ~"reason" => TranslatedReason}), State2};
prim_op(raw_raise, Anno, [Class, Reason, Trace], State0) ->
    {TranslatedClass, State1} = value(Class, State0),
    {TranslatedReason, State2} = value(Reason, State1),
    {TranslatedTrace, State3} = value(Trace, State2),
    {node(~"raise_dynamic", Anno, #{~"class" => TranslatedClass,
        ~"reason" => TranslatedReason, ~"exception" => TranslatedTrace}), State3};
prim_op(match_fail, Anno, [Reason], State0) ->
    {Translated, State1} = value(Reason, State0),
    {node(~"raise", Anno, #{~"class" => ~"error", ~"reason" => Translated}), State1};
prim_op(Op, Anno, Args, _State) ->
    unsupported(#c_primop{anno = Anno, name = #c_literal{val = Op}, args = Args}).

%% What is known about a value's size: equal to a parameter, strictly smaller
%% than one when bound inside a pattern matching it (bits when left after a
%% bitstring's segments), or unknown.
size_fact(#c_var{name = Name}, Facts) -> maps:get(Name, Facts, unknown);
size_fact(_, _Facts) -> unknown.

pattern_facts(#c_var{name = Name}, {Param, _} = Fact, Inside) ->
    [{Name, case Inside of true -> {Param, lt}; false -> Fact end}];
pattern_facts(#c_alias{var = Var, pat = Pattern}, Fact, Inside) ->
    pattern_facts(Var, Fact, Inside) ++ pattern_facts(Pattern, Fact, Inside);
pattern_facts(#c_cons{hd = Head, tl = Tail}, Fact, _Inside) ->
    pattern_facts(Head, Fact, true) ++ pattern_facts(Tail, Fact, true);
pattern_facts(#c_tuple{es = Elements}, Fact, _Inside) ->
    lists:append([pattern_facts(Element, Fact, true) || Element <- Elements]);
pattern_facts(#c_map{es = Pairs}, Fact, _Inside) ->
    lists:append([pattern_facts(Value, Fact, true) || #c_map_pair{val = Value} <- Pairs]);
%% A pattern of only the remaining bits, such as <<Rest/bits>>, is the whole bitstring.
pattern_facts(#c_binary{segments = [#c_bitstr{val = #c_var{} = Var, size = #c_literal{val = all}}]},
              Fact, Inside) ->
    pattern_facts(Var, Fact, Inside);
%% The bits left after a bitstring's segments are fewer than the bitstring's.
pattern_facts(#c_binary{segments = [_ | _] = Segments}, {Param, _}, _Inside) ->
    case lists:last(Segments) of
        #c_bitstr{val = #c_var{name = Name}, type = #c_literal{val = binary}}
                when length(Segments) > 1 ->
            [{Name, {Param, bits}}];
        _ ->
            []
    end;
pattern_facts(_Pattern, _Fact, _Inside) ->
    [].

clause(#c_clause{anno = Anno, pats = Patterns, guard = #c_literal{val = true}, body = Body}, State0) ->
    {Pats, State1} = lists:mapfoldl(fun pattern/2, State0, Patterns),
    {TranslatedBody, State2} = expression(Body, State1),
    {#{~"span" => span(Anno), ~"patterns" => Pats,
       ~"body" => TranslatedBody}, State2};
clause(#c_clause{anno = Anno, pats = Patterns, guard = Guard, body = Body}, State0) ->
    {Pats, State1} = lists:mapfoldl(fun pattern/2, State0, Patterns),
    {TranslatedGuard, State2} = expression(guard_test(Guard), State1),
    {TranslatedBody, State3} = expression(Body, State2),
    {#{~"span" => span(Anno), ~"patterns" => Pats,
       ~"guard" => TranslatedGuard,
       ~"body" => TranslatedBody}, State3};
clause(Core, _State) ->
    unsupported(Core).

%% Core wraps guards that may raise as
%% try (let V = Test in V =:= true) of Try -> Try catch _ -> false.
%% Guards already select their body only on true and fall through on exceptions,
%% so the test is enough.
guard_test(#c_try{arg = #c_let{vars = [#c_var{name = Value}], arg = Test,
                               body = #c_call{module = #c_literal{val = erlang},
                                              name = #c_literal{val = '=:='},
                                              args = [#c_var{name = Value}, #c_literal{val = true}]}},
                  vars = [#c_var{name = Try}], body = #c_var{name = Try},
                  handler = #c_literal{val = false}}) ->
    Test;
guard_test(Guard) ->
    Guard.

receive_parts(#c_let{vars = [#c_var{name = Available}, Message],
        arg = #c_primop{name = #c_literal{val = recv_peek_message}, args = []},
        body = #c_case{arg = #c_var{name = Available}, clauses = Branches}}, Loop, Core) ->
    {Scan, Wait} = receive_booleans(Branches, Core),
    {Timeout, Action} = receive_wait(Wait, Loop, Core),
    {Message, receive_clauses(Scan, Message, Loop, Core), Timeout, Action};
receive_parts(Wait, Loop, Core) ->
    {Timeout, Action} = receive_wait(Wait, Loop, Core),
    {none, [], Timeout, Action}.

receive_booleans([
        #c_clause{pats = [#c_literal{val = true}], guard = #c_literal{val = true}, body = Yes},
        #c_clause{pats = [#c_literal{val = false}], guard = #c_literal{val = true}, body = No}], _) ->
    {Yes, No};
receive_booleans(_, Core) -> unsupported(Core).

receive_wait(#c_let{vars = [#c_var{name = Expired}],
        arg = #c_primop{name = #c_literal{val = recv_wait_timeout}, args = [Timeout]},
        body = #c_case{arg = #c_var{name = Expired}, clauses = Branches}}, Loop, Core) ->
    case receive_booleans(Branches, Core) of
        {Action, #c_apply{op = #c_var{name = Loop}, args = []}} -> {Timeout, Action};
        _ -> unsupported(Core)
    end;
receive_wait(_, _, Core) -> unsupported(Core).

receive_clauses(#c_case{arg = #c_var{name = Message}, clauses = Clauses},
                #c_var{name = Message}, Loop, Core) ->
    receive_scan_clauses(Clauses, Loop, Core);
receive_clauses(Received, Message, _, Core) ->
    case received_body(Received) of
        {ok, Body} -> [#c_clause{pats = [Message], guard = #c_literal{val = true}, body = Body}];
        error -> unsupported(Core)
    end.

receive_scan_clauses([#c_clause{pats = [#c_var{}], guard = #c_literal{val = true},
        body = #c_seq{arg = #c_primop{name = #c_literal{val = recv_next}, args = []},
        body = #c_apply{op = #c_var{name = Loop}, args = []}}}], Loop, _) -> [];
receive_scan_clauses([#c_clause{body = Received} = Clause | Rest], Loop, Core) ->
    case received_body(Received) of
        {ok, Body} -> [Clause#c_clause{body = Body} | receive_scan_clauses(Rest, Loop, Core)];
        error -> unsupported(Core)
    end;
receive_scan_clauses([], _, _) -> [];
receive_scan_clauses(_, _, Core) -> unsupported(Core).

%% A matched clause removes its message before its body. When the receive's
%% value is unused, the compiler drops the body, so any value stands in for it.
received_body(#c_seq{arg = #c_primop{name = #c_literal{val = remove_message}, args = []},
                     body = Body}) ->
    {ok, Body};
received_body(#c_primop{name = #c_literal{val = remove_message}, args = []}) ->
    {ok, #c_literal{val = ok}};
received_body(_) ->
    error.

receive_clause(#c_clause{anno = Anno, pats = [Pattern], guard = Guard, body = Body}, State0) ->
    {Pat, State1} = pattern(Pattern, State0),
    {TranslatedGuard, State2} = expression(guard_test(Guard), State1),
    {TranslatedBody, State3} = expression(Body, State2),
    Bound = ordsets:intersection(cerl_trees:variables(Pattern), cerl_trees:free_variables(Body)),
    Vars = [variable(#c_var{name = Name}) || Name <- Bound],
    {#{~"span" => span(Anno), ~"pattern" => Pat, ~"vars" => Vars,
       ~"guard" => TranslatedGuard, ~"body" => TranslatedBody}, State3}.

%% Patterns share the syntax of values, but binaries in patterns match
%% segments rather than construct them, and patterns never nest computations.
pattern(Core, State0) ->
    {Translated, State1} = value(Core, State0#state{pattern = true}),
    {Translated, State1#state{pattern = State0#state.pattern}}.

%% The elements of a list of values, which can be evaluated before spawning.
spawn_arguments(#c_literal{val = List}) when is_list(List) ->
    {ok, [#c_literal{val = Value} || Value <- List]};
spawn_arguments(#c_cons{hd = Head, tl = Tail}) ->
    case cerl:is_c_var(Head) orelse cerl:is_literal(Head) of
        true ->
            case spawn_arguments(Tail) of
                {ok, Rest} -> {ok, [Head | Rest]};
                error -> error
            end;
        false -> error
    end;
spawn_arguments(_) -> error.

%% Core separates values from computations; only computations produce Result.
%% Computations the optimizer nests in values are bound by expression/2.
value(#c_fun{vars = Vars} = Fun, State0) ->
    Captures = local_captures(Fun, State0, []),
    %% Function values and their definitions take the name the compiler gave
    %% the fun, which erlang:fun_info_mfa/1 reports.
    {Compiled, State0a} = compiled_name(Fun, State0),
    Name = {Compiled, length(Captures) + length(Vars)},
    Key = {State0#state.module, Compiled, length(Vars)},
    Entry = #{module => State0#state.module, name => Name, arity => length(Vars),
              captures => Captures},
    State1 = State0a#state{funs = (State0a#state.funs)#{Key => Entry}},
    State2 = translate_def(Name, {function, Fun#c_fun{vars = Captures ++ Vars}}, State1),
    function_node(Key, Entry, false, cerl:get_ann(Fun), State2);
value(#c_var{anno = Anno, name = {_, Arity} = Name} = Core, State0) ->
    case maps:find(Name, State0#state.local_funs) of
        {ok, {Lifted, Compiled, Captures}} ->
            local_function_value(Lifted, Compiled, Captures, Arity, Anno, State0);
        error -> named_function_value(Core, State0)
    end;
value(#c_alias{anno = Anno, var = Var, pat = Pattern}, State0) ->
    {Translated, State1} = value(Pattern, State0),
    {node(~"alias", Anno, #{~"var" => variable(Var), ~"pattern" => Translated}), State1};
value(#c_var{} = Var, State) ->
    {variable(Var), State};
value(#c_binary{anno = Anno, segments = Segments}, #state{pattern = true} = State0) ->
    case not lists:member(lynx_segments, Anno) andalso binary_pattern_literal(Segments, <<>>) of
        {ok, Bits} -> value(#c_literal{anno = Anno, val = Bits}, State0);
        _ ->
            {Translated, State1} = binary_pattern_segments(Segments, State0),
            {node(~"bitstring_pattern", Anno, #{~"segments" => Translated}), State1}
    end;
%% Large compound literals, such as lookup tables, are pooled into module
%% definitions. Inline, they are traversed by every termination, induction, and
%% purity proof of the functions using them, even when they appear once. Their
%% elements stay inline in the definition. Names derive from the value, so
%% proofs referring to them do not depend on other literals or on translation
%% order; the module's pool shares equal values and rejects name collisions.
value(#c_literal{anno = Anno, val = Value} = Literal, State0)
        when is_tuple(Value); is_map(Value); is_bitstring(Value); is_list(Value), Value =/= [] ->
    case not lists:member(lynx_inline, Anno) andalso literal_size(Value) >= 32 of
        true ->
            Literals = State0#state.literals,
            {Name, State1} = case Literals of
                #{Value := Existing} -> {Existing, State0};
                #{} ->
                    Hash = erlang:md5(term_to_binary(Value, [deterministic])),
                    Encoded = 'Elixir.Base':encode32(Hash, [{'case', lower}, {padding, false}]),
                    New = <<"lynx_literal_", (binary:part(Encoded, 0, 8))/binary>>,
                    lists:member(New, maps:values(Literals)) andalso
                        core_error(Literal, <<"literal name collision: ", New/binary>>),
                    {New, State0#state{literals = Literals#{Value => New}}}
            end,
            {Translated, State2} = value(Literal#c_literal{anno = [lynx_inline | Anno]}, State1),
            {Translated#{~"pooled" => Name}, State2};
        false ->
            literal_value(Literal, State0)
    end;
value(#c_literal{} = Literal, State) ->
    literal_value(Literal, State);

%% Erlang builds lists from their tail, so the last operation of a computation
%% in the head runs after the tail, while what it computes first runs before
%% it, as in beam_core_to_ssa (head_computation/2). Compiled Erlang binds its
%% heads to variables first.
value(#c_cons{anno = Anno, hd = Head, tl = Tail}, State0) ->
    {TranslatedHead, TranslatedTail, State1} =
        case State0#state.pattern =:= false andalso computation_value(Head) of
            true ->
                {Computation, Next0} = head_computation(Head, State0),
                {Tail1, Next1} = value(Tail, Next0),
                {Head1, Next2} = bind_value(Computation, cerl:get_ann(Head), Next1),
                {Head1, Tail1, Next2};
            false ->
                {Head1, Next0} = value(Head, State0),
                {Tail1, Next1} = value(Tail, Next0),
                {Head1, Tail1, Next1}
        end,
    {node(~"cons", Anno, #{~"head" => TranslatedHead, ~"tail" => TranslatedTail}), State1};
value(#c_tuple{anno = Anno, es = Elements}, State0) ->
    {Translated, State1} = lists:mapfoldl(fun value/2, State0, Elements),
    {node(~"tuple", Anno, #{~"elements" => Translated}), State1};
value(#c_map{anno = Anno, es = Pairs, is_pat = true}, State0) ->
    {Entries, State1} = lists:mapfoldl(fun map_pattern_entry/2, State0, Pairs),
    {node(~"map", Anno, #{~"entries" => Entries}), State1};
value(#c_map{anno = Anno, arg = #c_literal{val = Base}, es = Pairs,
             is_pat = false}, State0) when is_map(Base), map_size(Base) =:= 0 ->
    {Entries, State1} = lists:mapfoldl(fun map_entry/2, State0, Pairs),
    {node(~"map", Anno, #{~"entries" => Entries}), State1};
value(Core, #state{pattern = true}) ->
    unsupported(Core);
value(Core, State0) ->
    {Computation, State1} = expression(Core, State0),
    bind_value(Computation, cerl:get_ann(Core), State1).

%% Binds a computation nested in a value to a generated variable.
bind_value(Computation, Anno, State) ->
    Var = var_node(#{~"generated" => State#state.next_var}, Anno),
    {Var, push_bind([Var], Computation, State#state{next_var = State#state.next_var + 1})}.

%% Binds a computation to translated variables before the expression being translated.
push_bind(Vars, Computation, State) ->
    State#state{binds = [{Vars, Computation} | State#state.binds]}.

%% Whether value/2 translates a node as a computation bound to a variable.
computation_value(#c_var{}) -> false;
computation_value(#c_fun{}) -> false;
computation_value(#c_alias{}) -> false;
computation_value(#c_literal{}) -> false;
computation_value(#c_cons{}) -> false;
computation_value(#c_tuple{}) -> false;
computation_value(#c_map{arg = #c_literal{val = Base}}) when is_map(Base), map_size(Base) =:= 0 ->
    false;
computation_value(_) -> true.

%% The last operation of a computation in a cons head, which runs after the
%% tail. What it computes first is bound before the tail, as beam_core_to_ssa
%% puts it among the expressions before the cons: the argument of a let or a
%% seq, the scrutinee of a case, the body of a local function, the computations
%% in the arguments of a call, and the steps of a map update before its last.
%% Other computations, such as try and receive, run whole after the tail.
head_computation(#c_let{vars = Vars, arg = Arg, body = Body} = Let, State0) ->
    case rename_bound(Vars, Body, State0) of
        {ok, Renamed, RenamedBody, State1} ->
            {Translated, State2} = expression(Arg, State1),
            head_computation(RenamedBody, push_bind([variable(V) || V <- Renamed], Translated, State2));
        error ->
            computation(Let, State0)
    end;
head_computation(#c_seq{anno = Anno, arg = Arg, body = Body}, State0) ->
    {Translated, State1} = expression(Arg, State0),
    head_computation(Body, push_bind([node(~"wildcard", Anno, #{})], Translated, State1));
head_computation(#c_case{arg = #c_values{es = Elements} = Values} = Case, State0) ->
    {Hoisted, State1} = lists:mapfoldl(fun hoist/2, State0, Elements),
    computation(Case#c_case{arg = Values#c_values{es = Hoisted}}, State1);
head_computation(#c_case{arg = Arg} = Case, State0) ->
    {Hoisted, State1} = hoist(Arg, State0),
    computation(Case#c_case{arg = Hoisted}, State1);
head_computation(#c_letrec{anno = Anno, defs = [{#c_var{}, #c_fun{}}]} = Letrec, State0) ->
    %% Receive loops and compiler labels run whole.
    case lists:member(letrec_goto, Anno) orelse receive_loop(Letrec) of
        true -> computation(Letrec, State0);
        false -> local_function(Letrec, fun head_computation/2, State0)
    end;
head_computation(#c_call{module = Module, name = Name, args = Args} = Call, State0) ->
    {[HoistedModule, HoistedName | HoistedArgs], State1} =
        lists:mapfoldl(fun hoist/2, State0, [Module, Name | Args]),
    computation(Call#c_call{module = HoistedModule, name = HoistedName, args = HoistedArgs}, State1);
head_computation(#c_apply{args = Args} = Apply, State0) ->
    {HoistedArgs, State1} = lists:mapfoldl(fun hoist/2, State0, Args),
    computation(Apply#c_apply{args = HoistedArgs}, State1);
head_computation(#c_primop{args = Args} = Primop, State0) ->
    {HoistedArgs, State1} = lists:mapfoldl(fun hoist/2, State0, Args),
    computation(Primop#c_primop{args = HoistedArgs}, State1);
head_computation(#c_map{arg = Base, es = [_ | _] = Pairs, is_pat = false} = Map, State0) ->
    %% The keys and values first, then the base.
    {HoistedPairs, State1} = lists:mapfoldl(fun(#c_map_pair{key = Key, val = Value} = Pair, Acc0) ->
        {HoistedKey, Acc1} = hoist(Key, Acc0),
        {HoistedValue, Acc2} = hoist(Value, Acc1),
        {Pair#c_map_pair{key = HoistedKey, val = HoistedValue}, Acc2}
    end, State0, Pairs),
    {HoistedBase, State2} = hoist(Base, State1),
    map_groups(Map#c_map{arg = HoistedBase}, map_update_groups(HoistedPairs), State2);
head_computation(Core, State) ->
    computation(Core, State).

%% A value without computations, with the computations in it bound before,
%% in the order beam_core_to_ssa evaluates them.
hoist(#c_cons{hd = Head, tl = Tail} = Cons, State0) ->
    case computation_value(Head) of
        true ->
            {Computation, State1} = head_computation(Head, State0),
            {HoistedTail, State2} = hoist(Tail, State1),
            {Var, State3} = fresh_var(cerl:get_ann(Head), State2),
            {Cons#c_cons{hd = Var, tl = HoistedTail}, push_bind([variable(Var)], Computation, State3)};
        false ->
            {HoistedHead, State1} = hoist(Head, State0),
            {HoistedTail, State2} = hoist(Tail, State1),
            {Cons#c_cons{hd = HoistedHead, tl = HoistedTail}, State2}
    end;
hoist(#c_tuple{es = Elements} = Tuple, State0) ->
    {Hoisted, State1} = lists:mapfoldl(fun hoist/2, State0, Elements),
    {Tuple#c_tuple{es = Hoisted}, State1};
hoist(#c_map{arg = #c_literal{val = Base}, es = Pairs} = Map, State0)
        when is_map(Base), map_size(Base) =:= 0 ->
    {Hoisted, State1} = lists:mapfoldl(fun(#c_map_pair{key = Key, val = Value} = Pair, Acc0) ->
        {HoistedKey, Acc1} = hoist(Key, Acc0),
        {HoistedValue, Acc2} = hoist(Value, Acc1),
        {Pair#c_map_pair{key = HoistedKey, val = HoistedValue}, Acc2}
    end, State0, Pairs),
    {Map#c_map{es = Hoisted}, State1};
hoist(Core, State0) ->
    case computation_value(Core) of
        true ->
            {Computation, State1} = head_computation(Core, State0),
            {Var, State2} = fresh_var(cerl:get_ann(Core), State1),
            {Var, push_bind([variable(Var)], Computation, State2)};
        false ->
            {Core, State0}
    end.

%% A Core variable no source or compiler variable is named after.
fresh_var(Anno, State) ->
    Name = list_to_atom("@lynx" ++ integer_to_list(State#state.next_var)),
    {#c_var{anno = Anno, name = Name}, State#state{next_var = State#state.next_var + 1}}.

%% The variables of a let renamed apart, so that binding them before the tail
%% does not capture variables of the same name, or error when the let's body
%% binds them again.
rename_bound(Vars, Body, State0) ->
    Names = [Name || #c_var{name = Name} <- Vars],
    case lists:any(fun(Name) -> lists:member(Name, Names) end, binders(Body)) of
        true -> error;
        false ->
            {Renamed, State1} = lists:mapfoldl(fun(#c_var{anno = Anno}, Acc) ->
                fresh_var(Anno, Acc)
            end, State0, Vars),
            Renames = maps:from_list(lists:zip(Names, [Name || #c_var{name = Name} <- Renamed])),
            RenamedBody = cerl_trees:map(fun
                (#c_var{name = Name} = Var) when is_map_key(Name, Renames) ->
                    Var#c_var{name = map_get(Name, Renames)};
                (Node) -> Node
            end, Body),
            {ok, Renamed, RenamedBody, State1}
    end.

%% The variables a Core expression binds anywhere within it.
binders(Core) ->
    cerl_trees:fold(fun
        (#c_let{vars = Vars}, Acc) -> [Name || #c_var{name = Name} <- Vars] ++ Acc;
        (#c_clause{} = Clause, Acc) -> [Name || #c_var{name = Name} <- cerl:clause_vars(Clause)] ++ Acc;
        (#c_fun{vars = Vars}, Acc) -> [Name || #c_var{name = Name} <- Vars] ++ Acc;
        (#c_try{vars = Vars, evars = EVars}, Acc) -> [Name || #c_var{name = Name} <- Vars ++ EVars] ++ Acc;
        (_, Acc) -> Acc
    end, [], Core).

%% The operations a map update takes in beam_core_to_ssa (map_split_pairs/5):
%% each pair with a variable key alone, and each run of literal keys as its
%% `=>` pairs, then its `:=` pairs, after merging pairs with the same key.
map_update_groups([]) ->
    [];
map_update_groups([#c_map_pair{key = #c_literal{}} | _] = Pairs) ->
    {Literal, Rest} = lists:splitwith(fun(#c_map_pair{key = Key}) -> is_record(Key, c_literal) end, Pairs),
    Merged = map_merge_keys(Literal, #{}),
    Assoc = [Pair || #c_map_pair{op = #c_literal{val = assoc}} = Pair <- Merged],
    Exact = [Pair || #c_map_pair{op = #c_literal{val = exact}} = Pair <- Merged],
    [Group || Group <- [Assoc, Exact], Group =/= []] ++ map_update_groups(Rest);
map_update_groups([Pair | Rest]) ->
    [[Pair] | map_update_groups(Rest)].

%% A later pair with the same key keeps the earlier pair's operator, as
%% map_remove_dup_keys/2 does, and the merged pairs are sorted by key.
map_merge_keys([#c_map_pair{op = #c_literal{val = Op} = OpNode, key = #c_literal{val = Key}} = Pair | Rest], Used) ->
    Kept = case Used of
        #{Key := #c_map_pair{op = #c_literal{val = Previous}}} when Previous =/= Op ->
            Pair#c_map_pair{op = OpNode#c_literal{val = Previous}};
        #{} -> Pair
    end,
    map_merge_keys(Rest, Used#{Key => Kept});
map_merge_keys([], Used) ->
    [Pair || {_, Pair} <- lists:sort(maps:to_list(Used))].

%% Every group of a map update but the last, bound before the tail, and the last.
map_groups(Map, [Last], State) ->
    computation(Map#c_map{es = Last}, State);
map_groups(#c_map{anno = Anno} = Map, [Group | Rest], State0) ->
    {Computation, State1} = computation(Map#c_map{es = Group}, State0),
    {Var, State2} = fresh_var(Anno, State1),
    map_groups(Map#c_map{arg = Var}, Rest, push_bind([variable(Var)], Computation, State2)).

literal_value(#c_literal{anno = Anno, val = Fun} = Core, State0) when is_function(Fun) ->
    case erlang:fun_info(Fun, type) of
        {type, external} ->
            {module, Module} = erlang:fun_info(Fun, module),
            {name, Name} = erlang:fun_info(Fun, name),
            {arity, Arity} = erlang:fun_info(Fun, arity),
            external_function_value(Module, Name, Arity, Anno, State0);
        _ -> unsupported(Core)
    end;
literal_value(#c_literal{anno = Anno, val = []}, State) ->
    {node(~"nil", Anno, #{}), State};
literal_value(#c_literal{anno = Anno, val = [Head | Tail]}, State0) ->
    {TranslatedHead, State1} = value(#c_literal{anno = Anno, val = Head}, State0),
    {TranslatedTail, State2} = value(#c_literal{anno = Anno, val = Tail}, State1),
    {node(~"cons", Anno, #{~"head" => TranslatedHead, ~"tail" => TranslatedTail}), State2};
literal_value(#c_literal{anno = Anno, val = N}, State) when is_integer(N) ->
    {node(~"integer", Anno, #{~"value" => N}), State};
literal_value(#c_literal{anno = Anno, val = N}, State) when is_float(N) ->
    <<Sign:1, Exponent:11, Fraction:52>> = <<N:64/float>>,
    {node(~"float", Anno, #{~"negative" => Sign =:= 1,
        ~"exponent" => Exponent, ~"fraction" => Fraction}), State};
literal_value(#c_literal{anno = Anno, val = Bits}, State) when is_bitstring(Bits) ->
    Padding = (8 - bit_size(Bits) rem 8) rem 8,
    Bytes = binary_to_list(<<Bits/bitstring, 0:Padding>>),
    {node(~"bitstring", Anno, #{~"bytes" => Bytes, ~"last_bits" => bit_size(Bits) rem 8}), State};
literal_value(#c_literal{anno = Anno, val = Atom}, State) when is_atom(Atom) ->
    {node(~"atom", Anno, #{~"value" => atom_to_binary(Atom, utf8)}), State};
literal_value(#c_literal{anno = Anno, val = Tuple}, State) when is_tuple(Tuple) ->
    value(#c_tuple{anno = Anno, es = [#c_literal{anno = Anno, val = V} || V <- tuple_to_list(Tuple)]}, State);
literal_value(#c_literal{anno = Anno, val = Map}, State0) when is_map(Map) ->
    Pairs = [#c_map_pair{anno = Anno, op = #c_literal{val = assoc},
                       key = #c_literal{anno = Anno, val = K},
                       val = #c_literal{anno = Anno, val = V}}
             || {K, V} <- maps:to_list(maps:iterator(Map, ordered))],
    value(#c_map{anno = Anno, arg = #c_literal{val = #{}}, es = Pairs}, State0).

%% The number of terms a literal renders to in Lean, counting each byte.
literal_size(Value) when is_tuple(Value) ->
    lists:foldl(fun(Element, Size) -> Size + literal_size(Element) end, 1, tuple_to_list(Value));
literal_size([Head | Tail]) ->
    1 + literal_size(Head) + literal_size(Tail);
literal_size(Value) when is_map(Value) ->
    maps:fold(fun(Key, Element, Size) -> Size + literal_size(Key) + literal_size(Element) end, 1, Value);
literal_size(Value) when is_bitstring(Value) ->
    1 + byte_size(Value);
literal_size(_) ->
    1.

%% Fold constant bitstring patterns into ordinary literals. Bound each segment
%% expansion; larger segments retain matching without changing their semantics.
binary_pattern_literal([], Bits) -> {ok, Bits};
binary_pattern_literal([#c_bitstr{val = #c_literal{val = Value},
        size = #c_literal{val = Size}, unit = #c_literal{val = Unit},
        type = #c_literal{val = integer}, flags = #c_literal{val = Flags}} | Rest], Bits)
        when is_integer(Value), is_integer(Size), Size >= 0,
             is_integer(Unit), Unit >= 1, Unit =< 256, is_list(Flags) ->
    case binary_segment_flags(Flags) of
        [Endian, Signed] when (Endian =:= big orelse Endian =:= little),
                              (Signed =:= signed orelse Signed =:= unsigned) ->
            Width = Size * Unit,
            case Width =< 4096 andalso integer_pattern_value(Value, Width, Signed) of
                true ->
                    Segment = case Endian of
                        big -> <<Value:Width/big>>;
                        little -> <<Value:Width/little>>
                    end,
                    binary_pattern_literal(Rest, <<Bits/bitstring, Segment/bitstring>>);
                false -> error
            end;
        _ -> error
    end;
binary_pattern_literal(_, _) -> error.

%% Pattern literals must be representable; unlike construction, they do not truncate.
integer_pattern_value(Value, 0, _) -> Value =:= 0;
integer_pattern_value(Value, Width, unsigned) -> Value >= 0 andalso Value < (1 bsl Width);
integer_pattern_value(Value, Width, signed) ->
    Bound = 1 bsl (Width - 1),
    Value >= -Bound andalso Value < Bound.

binary_pattern_segments([], State) -> {[], State};
binary_pattern_segments([#c_bitstr{anno = Anno, val = Value,
        type = #c_literal{val = binary}, size = Size,
        unit = #c_literal{val = Unit}} | Rest], State0)
        when is_integer(Unit), Unit >= 1, Unit =< 256 ->
    {TranslatedValue, State1} = value(Value, State0),
    {TranslatedSize, State2} = value(Size, State1),
    {Remaining, State3} = binary_pattern_segments(Rest, State2),
    {[#{~"type" => ~"binary", ~"span" => span(Anno), ~"size" => TranslatedSize,
        ~"value" => TranslatedValue, ~"unit" => Unit} | Remaining], State3};
binary_pattern_segments([#c_bitstr{type = #c_literal{val = Type}} = Segment | Rest], State0)
        when Type =:= integer; Type =:= float; Type =:= utf8; Type =:= utf16; Type =:= utf32 ->
    {Translated, State1} = binary_segment(Segment, State0),
    {Remaining, State2} = binary_pattern_segments(Rest, State1),
    {[Translated | Remaining], State2};
binary_pattern_segments([Core | _], _State) ->
    unsupported(#c_binary{anno = cerl:get_ann(Core), segments = [Core]}).

binary_segment(#c_bitstr{anno = Anno, val = Value, size = Size,
        unit = #c_literal{val = Unit}, type = #c_literal{val = binary}}, State0)
        when is_integer(Unit), Unit >= 1, Unit =< 256 ->
    {TranslatedValue, State1} = value(Value, State0),
    {TranslatedSize, State2} = value(Size, State1),
    {#{~"type" => ~"binary", ~"span" => span(Anno), ~"value" => TranslatedValue,
       ~"size" => TranslatedSize, ~"unit" => Unit}, State2};
binary_segment(#c_bitstr{unit = #c_literal{val = Unit}, type = #c_literal{val = integer},
        flags = #c_literal{val = Flags}} = Core, State0)
        when is_integer(Unit), Unit >= 1, Unit =< 256, is_list(Flags) ->
    binary_integer_segment(binary_segment_flags(Flags), Core, State0);
binary_segment(#c_bitstr{unit = #c_literal{val = Unit},
        type = #c_literal{val = float}, flags = #c_literal{val = Flags}} = Core, State0)
        when is_integer(Unit), Unit >= 1, Unit =< 256, is_list(Flags) ->
    binary_float_segment(binary_segment_flags(Flags), Core, State0);
binary_segment(#c_bitstr{size = #c_literal{val = undefined},
        unit = #c_literal{val = undefined}, type = #c_literal{val = Type},
        flags = #c_literal{val = Flags}} = Core, State0)
        when (Type =:= utf8 orelse Type =:= utf16 orelse Type =:= utf32), is_list(Flags) ->
    binary_utf_segment(binary_segment_flags(Flags), Core, State0);
binary_segment(Core, _State) ->
    core_error(Core, ~"unsupported binary segment (expected integer, float, binary, or utf8/utf16/utf32 segment)").

%% Resolve native on the translating VM so Lean only needs explicit endianness.
binary_segment_flags(Flags) ->
    lists:sort([case Flag of native -> erlang:system_info(endian); _ -> Flag end || Flag <- Flags]).

binary_integer_segment([Endian, Signed], #c_bitstr{anno = Anno, val = Value, size = Size,
        unit = #c_literal{val = Unit}}, State0)
        when (Endian =:= big orelse Endian =:= little),
             (Signed =:= signed orelse Signed =:= unsigned) ->
    {TranslatedValue, State1} = value(Value, State0),
    {TranslatedSize, State2} = value(Size, State1),
    {#{~"type" => ~"integer", ~"span" => span(Anno), ~"value" => TranslatedValue, ~"size" => TranslatedSize,
       ~"unit" => Unit, ~"signed" => Signed =:= signed,
       ~"endian" => atom_to_binary(Endian, utf8)}, State2};
binary_integer_segment(_Flags, Core, _State) ->
    core_error(Core, ~"unsupported binary segment flags (expected signed/unsigned and big/little/native)").

%% Sizes may be computed at runtime; invalid widths raise badarg or fail to match.
binary_float_segment([Endian, Signed], #c_bitstr{anno = Anno, val = Value,
        size = Size, unit = #c_literal{val = Unit}}, State0)
        when (Endian =:= big orelse Endian =:= little),
             (Signed =:= signed orelse Signed =:= unsigned) ->
    {TranslatedValue, State1} = value(Value, State0),
    {TranslatedSize, State2} = value(Size, State1),
    {#{~"type" => ~"float", ~"span" => span(Anno), ~"value" => TranslatedValue,
       ~"size" => TranslatedSize, ~"unit" => Unit,
       ~"endian" => atom_to_binary(Endian, utf8)}, State2};
binary_float_segment(_Flags, Core, _State) ->
    core_error(Core, ~"unsupported float segment flags (expected big/little/native)").

binary_utf_segment([Endian, unsigned], #c_bitstr{anno = Anno, val = Value,
        type = #c_literal{val = Type}}, State0)
        when Endian =:= big; Endian =:= little ->
    {TranslatedValue, State1} = value(Value, State0),
    {#{~"type" => atom_to_binary(Type, utf8), ~"span" => span(Anno),
       ~"value" => TranslatedValue, ~"endian" => atom_to_binary(Endian, utf8)}, State1};
binary_utf_segment(_Flags, Core, _State) ->
    core_error(Core, ~"unsupported UTF segment flags (expected unsigned and big/little/native)").

local_function_value(Lifted, Compiled, Captures, Arity, Anno, State0) ->
    Key = {State0#state.module, Compiled, Arity},
    case maps:find(Key, State0#state.funs) of
        {ok, Entry} -> function_node(Key, Entry, false, Anno, State0);
        error ->
            %% Reuse one wrapper so a named fun and its self-reference have
            %% the same identity. Adapt capture-first dispatch to the lifted ABI.
            {Args, State1} = lists:mapfoldl(fun(_, Acc) ->
                Arg = var_node(#{~"generated" => Acc#state.next_var}, Anno),
                {Arg, Acc#state{next_var = Acc#state.next_var + 1}}
            end, State0, lists:seq(1, Arity)),
            Name = {Compiled, length(Captures) + Arity},
            Entry = #{module => State0#state.module, name => Name, arity => Arity,
                      captures => Captures},
            State2 = translate_def(Lifted,
                State1#state{funs = (State1#state.funs)#{Key => Entry}}),
            {CaptureArgs, State3} = lists:mapfoldl(fun value/2, State2, Captures),
            Definition = node(~"def", Anno, #{
                ~"name" => function_name(Name), ~"params" => CaptureArgs ++ Args,
                ~"body" => local_call_node(function_name(Lifted), Args ++ CaptureArgs, Anno)}),
            Wrapper = #{translation => Definition, local_calls => [Lifted], size_calls => [],
                        purity => pure, dispatches => false},
            State4 = State3#state{translated = (State3#state.translated)#{Name => Wrapper}},
            function_node(Key, Entry, false, Anno, State4)
    end.

%% External captures share one dispatch entry per MFA, including repeated literals
%% and local captures of the same function, which call the same function but are
%% distinct values. The entry calls the function through a wrapper named
%% Module:Function.
external_function_value(Module, Function, Arity, Anno, State0) ->
    Key = {Module, Function, Arity},
    case maps:find(Key, State0#state.funs) of
        {ok, Entry} -> function_node(Key, Entry, true, Anno, State0);
        error ->
            Name = {list_to_atom(atom_to_list(Module) ++ ":" ++ atom_to_list(Function)), Arity},
            Args = [#c_var{name = Index} || Index <- lists:seq(0, Arity - 1)],
            Entry = #{module => State0#state.module, name => Name, arity => Arity,
                      captures => []},
            Fun = #c_fun{anno = Anno, vars = Args, body = #c_call{anno = Anno,
                module = #c_literal{val = Module}, name = #c_literal{val = Function}, args = Args}},
            State1 = State0#state{funs = (State0#state.funs)#{Key => Entry}},
            State2 = translate_def(Name, {function, Fun}, State1),
            function_node(Key, Entry, true, Anno, State2)
    end.

named_function_value(#c_var{anno = Anno, name = {Function, Arity} = Name}, State0) ->
    Key = {State0#state.module, Function, Arity},
    case maps:find(Key, State0#state.funs) of
        {ok, Entry} -> function_node(Key, Entry, false, Anno, State0);
        error ->
            Entry = #{module => State0#state.module, name => Name, arity => Arity, captures => []},
            State1 = State0#state{funs = (State0#state.funs)#{Key => Entry}},
            State2 = translate_def(Name, State1),
            function_node(Key, Entry, false, Anno, State2)
    end.

%% The name the compiler gave a fun. Copies the compiler inlines have none, and
%% are named as the compiler names them later, counting them in translation order.
compiled_name(#c_fun{} = Fun, #state{name = {Function, Arity}, anonymous = Count} = State) ->
    case [Compiled || {id, {_, _, Compiled}} <- cerl:get_ann(Fun)] of
        [Compiled | _] -> {Compiled, State};
        [] ->
            Name = list_to_atom(lists:flatten(io_lib:format("-~ts/~b-anonymous-~b-",
                [Function, Arity, Count]))),
            {Name, State#state{anonymous = Count + 1}}
    end.

map_update(#c_map{anno = Anno, arg = Base, es = Pairs}, State0) ->
    {TranslatedBase, State1} = value(Base, State0),
    map_updates(Pairs, TranslatedBase, Anno, State1).

map_updates([], Base, Anno, State) ->
    {node(~"return", Anno, #{~"values" => [Base]}), State};
map_updates([#c_map_pair{anno = Anno, op = #c_literal{val = Op},
                         key = Key, val = Value} | Rest], Base, MapAnno, State0)
        when Op =:= assoc; Op =:= exact ->
    Name = case Op of assoc -> put; exact -> update end,
    {Context, Callback} = State0#state.remote,
    {Callee, NewFuns, NewContext} = Callback(Context, maps, Name, 3, Anno, State0#state.funs),
    {TranslatedKey, State1} = value(Key,
        State0#state{funs = NewFuns, remote = {NewContext, Callback}}),
    {TranslatedValue, State2} = value(Value, State1),
    Call = remote_call_node(module_name(maps), atom_to_binary(Name, utf8),
        [TranslatedKey, TranslatedValue, Base], Callee, Anno),
    State3 = call_purity(Callee, State2),
    case Rest of
        [] -> {Call, State3};
        _ ->
            Var = var_node(#{~"generated" => State3#state.next_var}, Anno),
            {Body, State4} = map_updates(Rest, Var, MapAnno,
                State3#state{next_var = State3#state.next_var + 1}),
            {node(~"bind", MapAnno, #{~"vars" => [Var],
                ~"computation" => Call, ~"body" => Body}), State4}
    end;
map_updates([Core | _], _, _, _) -> unsupported(Core).

map_pattern_entry(#c_map_pair{anno = Anno, op = #c_literal{val = exact},
                               key = Key, val = Pattern}, State0) ->
    {TranslatedKey, State1} = value(Key, State0),
    {TranslatedPattern, State2} = value(Pattern, State1),
    {#{~"span" => span(Anno), ~"key" => TranslatedKey,
       ~"value" => TranslatedPattern}, State2};
map_pattern_entry(Core, _) -> unsupported(Core).

map_entry(#c_map_pair{anno = Anno, op = #c_literal{val = assoc},
                       key = Key, val = Value}, State0) ->
    {TranslatedKey, State1} = value(Key, State0),
    {TranslatedValue, State2} = value(Value, State1),
    {#{~"span" => span(Anno), ~"key" => TranslatedKey,
       ~"value" => TranslatedValue}, State2};
map_entry(Core, _State) ->
    unsupported(Core).

%% The table contains code; every function value carries its name and its own
%% capture values.
%% External functions, such as fun m:f/0, are distinct values from local ones,
%% such as fun f/0, even when they share a dispatch entry.
function_node({Module, Name, Arity}, #{captures := Captures}, External, Anno, State0) ->
    {Values, State1} = lists:mapfoldl(fun value/2, State0, Captures),
    {node(~"function", Anno, #{~"external" => External, ~"module" => atom_to_binary(Module, utf8),
        ~"name" => atom_to_binary(Name, utf8), ~"arity" => Arity, ~"captures" => Values}), State1}.

%% Preserve Core names. Lean owns identifier escaping and separates integer
%% compiler temporaries from atom-named source variables.
variable(#c_var{anno = Anno, name = Name}) when is_integer(Name), Name >= 0 ->
    var_node(Name, Anno);
variable(#c_var{anno = Anno, name = Name}) when is_atom(Name) ->
    var_node(atom_to_binary(Name, utf8), Anno);
variable(Core) ->
    unsupported(Core).

function_name({Name, Arity}) when is_atom(Name), is_integer(Arity), Arity >= 0 ->
    atom_to_binary(Name, utf8).

var_node(Name, Anno) ->
    node(~"var", Anno, #{~"name" => Name}).

error_node(Reason, Anno) ->
    node(~"raise", Anno, #{~"class" => ~"error",
        ~"reason" => node(~"atom", Anno, #{~"value" => atom_to_binary(Reason, utf8)})}).

local_call_node(Name, Args, Anno) ->
    node(~"local_call", Anno, #{~"name" => Name, ~"args" => Args}).

%% Calls carry the callee's purity: other computations embed pure callees.
%% Marked callees are built-ins called through their marked variants.
remote_call_node(Module, Name, Args, {marked, Callee}, Anno) ->
    Node = remote_call_node(Module, Name, Args, Callee, Anno),
    Node#{~"marked" => true};
remote_call_node(Module, Name, Args, Callee, Anno) ->
    node(~"remote_call", Anno,
         with_purity(#{~"module" => Module, ~"name" => Name, ~"args" => Args}, Callee)).

%% A caller is as impure as its callees, and calls function values when they do.
call_purity({marked, Callee}, State) ->
    call_purity(Callee, State);
call_purity({Purity, Dispatches}, State) ->
    State#state{purity = join_purity(State#state.purity, Purity),
                dispatches = State#state.dispatches orelse Dispatches}.

node(Kind, Anno, Fields) ->
    Fields#{~"kind" => Kind, ~"span" => span(Anno)}.

span([{Line, Column} | _]) when is_integer(Line), Line > 0, is_integer(Column), Column > 0 ->
    [Line, Column];
span([Line | _]) when is_integer(Line), Line > 0 ->
    [Line];
span([_ | Rest]) ->
    span(Rest);
span([]) ->
    [].

unsupported(Core) ->
    core_error(Core, <<"unsupported Core expression:\n\n",
                       (unicode:characters_to_binary(core_pp:format(Core)))/binary>>).

core_error(Core, Reason) ->
    throw({error, Core, Reason}).

