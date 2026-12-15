defmodule Lynx.Translation do
  @moduledoc false

  defstruct termination_suffixes: %{},
            cutoffs: MapSet.new(),
            dynamic: [],
            modules: %{},
            funs: %{},
            external_calls: %{},
            builtin_modules: %{},
            exports?: false,
            cut: %{},
            marked: MapSet.new(),
            stack: []

  # Runtime functions that are not pure use the process environment, except
  # those that make process requests. Those receiving the dispatcher, to call
  # function values or read their information, are otherwise pure.
  # The helpers a theorem calls, each as `%{"name" => name}`, to which
  # assembling adds its purity and whether it dispatches.
  @helper_keys ["requires", "ensures", "reaches", "always"]

  @runtime_purity %{
    {:erlang, :spawn, 1} => {:concurrent, false},
    {:erlang, :spawn_link, 1} => {:concurrent, false},
    {:erlang, :spawn_monitor, 1} => {:concurrent, false},
    {:erlang, :spawn_opt, 2} => {:concurrent, false},
    {:erlang, :send, 2} => {:concurrent, false},
    {:erlang, :send, 3} => {:concurrent, false},
    {:erlang, :monitor, 2} => {:concurrent, false},
    {:erlang, :monitor, 3} => {:concurrent, false},
    {:erlang, :demonitor, 1} => {:concurrent, false},
    {:erlang, :demonitor, 2} => {:concurrent, false},
    {:erlang, :link, 1} => {:concurrent, false},
    {:erlang, :unlink, 1} => {:concurrent, false},
    {:erlang, :exit, 2} => {:concurrent, false},
    {:erlang, :exit_signal, 2} => {:concurrent, false},
    {:erlang, :process_flag, 2} => {:concurrent, false},
    {:erlang, :is_process_alive, 1} => {:concurrent, false},
    {:erlang, :process_info, 2} => {:concurrent, false},
    {:erlang, :send_after, 3} => {:concurrent, false},
    {:erlang, :send_after, 4} => {:concurrent, false},
    {:erlang, :cancel_timer, 1} => {:concurrent, false},
    {:erlang, :cancel_timer, 2} => {:concurrent, false},
    {:persistent_term, :get, 1} => {:concurrent, false},
    {:persistent_term, :get, 2} => {:concurrent, false},
    {:persistent_term, :put, 2} => {:concurrent, false},
    {:persistent_term, :put_new, 2} => {:concurrent, false},
    {:persistent_term, :erase, 1} => {:concurrent, false},
    {:atomics, :new, 2} => {:concurrent, false},
    {:atomics, :get, 2} => {:concurrent, false},
    {:atomics, :put, 3} => {:concurrent, false},
    {:atomics, :add, 3} => {:concurrent, false},
    {:atomics, :add_get, 3} => {:concurrent, false},
    {:atomics, :exchange, 3} => {:concurrent, false},
    {:atomics, :compare_exchange, 4} => {:concurrent, false},
    {:atomics, :info, 1} => {:concurrent, false},
    {:ets, :new, 2} => {:concurrent, false},
    {:ets, :insert, 2} => {:concurrent, false},
    {:ets, :lookup, 2} => {:concurrent, false},
    {:ets, :delete, 1} => {:concurrent, false},
    {:ets, :delete, 2} => {:concurrent, false},
    {:ets, :insert_new, 2} => {:concurrent, false},
    {:ets, :member, 2} => {:concurrent, false},
    {:ets, :lookup_element, 3} => {:concurrent, false},
    {:ets, :lookup_element, 4} => {:concurrent, false},
    {:ets, :update_element, 3} => {:concurrent, false},
    {:ets, :delete_object, 2} => {:concurrent, false},
    {:ets, :setopts, 2} => {:concurrent, false},
    {:ets, :give_away, 3} => {:concurrent, false},
    {:gen_server, :call, 2} => {:concurrent, false},
    {:gen_server, :call, 3} => {:concurrent, false},
    {:gen_server, :cast, 2} => {:concurrent, false},
    {:gen_server, :reply, 2} => {:concurrent, false},
    {:gen_server, :stop, 1} => {:concurrent, false},
    {:gen_server, :stop, 3} => {:concurrent, false},
    {:gen_statem, :call, 2} => {:concurrent, false},
    {:gen_statem, :call, 3} => {:concurrent, false},
    {:gen_statem, :cast, 2} => {:concurrent, false},
    {:gen_statem, :reply, 1} => {:concurrent, false},
    {:gen_statem, :reply, 2} => {:concurrent, false},
    {:gen_statem, :stop, 1} => {:concurrent, false},
    {:gen_statem, :stop, 3} => {:concurrent, false},
    {GenServer, :call, 2} => {:concurrent, false},
    {Lynx.Client, :choose, 1} => {:concurrent, false},
    {Lynx.Client, :__choices__, 1} => {:concurrent, false},
    {Lynx.Client, :update, 1} => {:concurrent, false},
    {GenServer, :call, 3} => {:concurrent, false},
    {GenServer, :cast, 2} => {:concurrent, false},
    {GenServer, :reply, 2} => {:concurrent, false},
    {GenServer, :stop, 1} => {:concurrent, false},
    {GenServer, :stop, 2} => {:concurrent, false},
    {GenServer, :stop, 3} => {:concurrent, false},
    {:erlang, :apply, 2} => {:pure, true},
    {:erlang, :apply, 3} => {:pure, true},
    {:erlang, :make_fun, 3} => {:pure, true},
    {:erlang, :function_exported, 3} => {:pure, true},
    {:erlang, :module_loaded, 1} => {:pure, true},
    {:maps, :filter, 2} => {:pure, true},
    {:maps, :fold, 3} => {:pure, true},
    {:maps, :intersect_with, 3} => {:pure, true},
    {:maps, :merge_with, 3} => {:pure, true}
  }

  @external_resource Path.expand("../../Lean/modules.json", __DIR__)
  @modules JSON.decode!(File.read!(@external_resource))

  # Built-ins that observe pids or references beyond equality: ordering,
  # hashing, enumerating a map, or canceling a timer. Each has a marked
  # variant, which exhausts on pids or references.
  @marked_builtins (for {module, functions} <- @modules,
                        {name, %{"marked" => true}} <- functions do
                      [arity | parts] = name |> String.split("/") |> Enum.reverse()
                      function = parts |> Enum.reverse() |> Enum.join("/")
                      {String.to_atom(module), String.to_atom(function), String.to_integer(arity)}
                    end)

  def marked_builtins, do: MapSet.new(@marked_builtins)

  for {module, functions} <- @modules,
      {name, %{"pure" => pure}} <- functions do
    [arity | parts] = name |> String.split("/") |> Enum.reverse()
    function = parts |> Enum.reverse() |> Enum.join("/") |> String.to_atom()
    module = String.to_atom(module)
    arity = String.to_integer(arity)

    purity =
      Map.get_lazy(@runtime_purity, {module, function, arity}, fn ->
        if pure, do: {:pure, false}, else: {:sequential, false}
      end)

    defp lean_bif(unquote(module), unquote(function), unquote(arity)),
      do: {:ok, unquote(purity)}
  end

  defp lean_bif(_, _, _), do: :error

  def new(opts \\ []) do
    cutoffs = MapSet.new(Keyword.get(opts, :cutoffs, []))

    for cutoff <- cutoffs do
      case cutoff do
        {module, function, arity}
        when is_atom(module) and is_atom(function) and is_integer(arity) ->
          if lean_bif(module, function, arity) != :error do
            raise ArgumentError,
                  "cannot cut off #{Exception.format_mfa(module, function, arity)}, which is built into Lean"
          end

        module when is_atom(module) ->
          :ok

        _ ->
          raise ArgumentError,
                "cutoffs must be modules or {module, function, arity}, got: #{inspect(cutoff)}"
      end
    end

    marked =
      case Keyword.get(opts, :marked, false) do
        true -> marked_builtins()
        false -> MapSet.new()
        other -> raise ArgumentError, "marked must be a boolean, got: #{inspect(other)}"
      end

    %__MODULE__{
      termination_suffixes: Keyword.get(opts, :termination_suffixes, %{}),
      cutoffs: cutoffs,
      marked: marked,
      dynamic: Enum.to_list(Keyword.get(opts, :dynamic, []))
    }
  end

  def add(%__MODULE__{} = translation, {file, core}) when is_binary(file) do
    name = core |> :cerl.module_name() |> :cerl.atom_val()
    put_in(translation.modules[name], module_data(file, core))
  end

  def add(%__MODULE__{} = translation, beam) when is_binary(beam) do
    {name, module} = load_beam!(beam, fn -> [] end)
    put_in(translation.modules[name], module)
  end

  def verify(%__MODULE__{} = translation, name, laws) when is_atom(name) and is_list(laws) do
    translation =
      if Enum.any?(laws, &(is_map(&1) and &1[:turns] == :infinity and &1[:instances] != nil)),
        do: %{translation | marked: marked_builtins()},
        else: translation

    laws = Enum.map(laws, &law!/1)

    Enum.reduce(laws, MapSet.new(), fn {{law, arity} = key, _, _}, seen ->
      if key in seen do
        raise ArgumentError, "law #{law}/#{arity} is given more than once"
      end

      MapSet.put(seen, key)
    end)

    helpers =
      for {{_, arity}, law, server} <- laws,
          key <- @helper_keys,
          %{"name" => helper} <- [law[key]],
          uniq: true,
          do: {String.to_atom(helper), helper_arity(key, arity, server != nil)}

    invariants =
      for {{_, arity}, _, server} <- laws,
          server != nil,
          {_, functions} <-
            Enum.concat([server.invariants, server.eventually_always, server.infinitely_often]),
          invariant <- functions,
          do: {invariant, arity + 2}

    helpers = Enum.uniq(helpers ++ invariants)

    translation = translate(translation, name, helpers)

    # Server laws carry their servers and client roles, encoded in the module's
    # translation context.
    {laws, translation} =
      Enum.map_reduce(laws, translation, fn
        {key, theorem, nil}, translation ->
          {{key, theorem}, translation}

        {key, theorem, server}, translation ->
          {encoded, translation} = server_law!(translation, name, theorem["name"], server)
          {{key, Map.put(theorem, "server", encoded)}, translation}
      end)

    put_in(translation.modules[name].laws, laws)
  end

  # The ensures or reaches property of a server law also receives the servers
  # and the clients.
  defp helper_arity("requires", arity, _server?), do: arity
  defp helper_arity(_key, arity, server?), do: if(server?, do: arity + 2, else: arity)

  defp law!(%{name: {name, params}} = law) when is_atom(name) and is_list(params) do
    for key <- Map.keys(law),
        key not in ~w(name requires ensures reaches always invariants eventually_always infinitely_often history proof servers clients turns instances fairness trust)a do
      raise ArgumentError, "unknown law key #{inspect(key)} in #{inspect(law)}"
    end

    names = for %Lynx.Var{name: name} when is_atom(name) <- params, do: name

    if length(names) != length(params) or Enum.uniq(names) != names do
      raise ArgumentError,
            "law parameters must be variables with unique names, got: #{inspect(params)}"
    end

    # What the law states, as the name of its helper under its kind. A law over
    # servers whose clients take any number of turns states none.
    # A server law for any number of clients gives no instances.
    unbounded? = Map.has_key?(law, :servers) and not Map.has_key?(law, :instances)
    unlimited? = law[:turns] == :infinity and not unbounded?

    {kind, helper} =
      case Map.to_list(Map.take(law, [:ensures, :reaches])) do
        [{kind, helper}] when is_atom(helper) ->
          {kind, helper}

        [{kind, other}] ->
          raise ArgumentError,
                "law #{name} :#{kind} must be a function name, got: #{inspect(other)}"

        [] when unbounded? or unlimited? ->
          {nil, nil}

        [] ->
          raise ArgumentError, "law #{name} requires an :ensures or :reaches function name"

        _ ->
          raise ArgumentError, "law #{name} accepts only one of :ensures and :reaches"
      end

    requires =
      case law do
        %{requires: requires} when is_atom(requires) ->
          %{"requires" => %{"name" => Atom.to_string(requires)}}

        %{requires: other} ->
          raise ArgumentError,
                "law #{name} :requires must be a function name, got: #{inspect(other)}"

        %{} ->
          %{}
      end

    proof =
      case law do
        %{proof: %Lynx.Lean{} = proof} ->
          %{
            "source" => proof.source,
            "file" => proof.file,
            "indentation" => proof.indentation,
            "span" =>
              case proof.span do
                {line, column} -> [line, column]
                line -> [line]
              end
          }

        %{proof: proof} when is_binary(proof) ->
          %{"source" => proof, "indentation" => 0, "span" => []}

        %{} ->
          raise ArgumentError, "law #{name} requires a :proof, as a binary or Lynx.Lean value"
      end

    server =
      case law do
        %{servers: servers, clients: clients} ->
          server_entries!(name, names, servers, clients, law)

        %{servers: _} ->
          raise ArgumentError, "law #{name} runs servers, so it requires :clients"

        %{clients: _} ->
          raise ArgumentError, "law #{name} runs clients, so it requires :servers"

        %{turns: _} ->
          raise ArgumentError, "law #{name} accepts :turns only with :servers and :clients"

        %{instances: _} ->
          raise ArgumentError, "law #{name} accepts :instances only with :servers and :clients"

        %{fairness: _} ->
          raise ArgumentError, "law #{name} accepts :fairness only with :servers and :clients"

        %{} ->
          nil
      end

    # Each invariant is checked by the loop of the server it names, so it is
    # encoded with that server.
    server =
      case law do
        %{invariants: invariants} ->
          %{server | invariants: server_predicates!(name, :invariants, invariants, server)}

        %{} ->
          server
      end

    # What a law states its servers' states settle into, or return to again
    # and again, is returned by the loop of the server it names, in a law whose
    # clients take any number of turns and progress.
    server =
      for option <- [:eventually_always, :infinitely_often], reduce: server do
        server ->
          case law do
            %{^option => _} when server != nil and not (unlimited? and server.fairness) ->
              raise ArgumentError,
                    "law #{name} #{inspect(option)} requires turns: :infinity for a given " <>
                      "number of instances, without fairness: false"

            %{^option => predicates} ->
              Map.put(server, option, server_predicates!(name, option, predicates, server))

            %{} ->
              server
          end
      end

    # Servers and clients record their states for a law that reads them, which
    # its `ensures`, `reaches` and `always` properties may.
    server =
      if server != nil and (kind != nil or Map.has_key?(law, :always)),
        do: Map.put(server, :publishes, true),
        else: server

    # A history is the list of events, or what the law's collector keeps, from
    # its argument. Laws whose clients take any number of turns keep one only
    # with a collector, as a list grows with every turn, and laws over any
    # number of clients and turns keep none yet.
    server =
      case law do
        %{history: _} when server != nil and unbounded? ->
          raise ArgumentError,
                "law #{name} runs any number of clients for any number of turns, so it accepts " <>
                  "no :history yet"

        %{history: true} when server != nil and unlimited? ->
          raise ArgumentError,
                "law #{name} runs its clients for any number of turns, so its :history must be " <>
                  "{collector, argument}, as a list of events grows with every turn"

        %{history: true} when server != nil ->
          Map.put(server, :histories, true)

        %{history: {collector, _}}
        when server != nil and
               (not is_atom(collector) or is_boolean(collector) or is_nil(collector)) ->
          raise ArgumentError,
                "law #{name} :history collector must be a module, got: #{inspect(collector)}"

        %{history: {collector, arg}} when server != nil ->
          vars =
            names
            |> Map.new(fn var -> {var, :cerl.c_var(var)} end)
            |> Map.put(:lynx_instances, :cerl.abstract(server.instances))

          server
          |> Map.put(:histories, true)
          |> Map.put(:collector, {collector, argument_core!(name, ":history", arg, vars)})

        %{history: other} ->
          raise ArgumentError,
                "law #{name} :history must be true or {collector, argument} with :servers, " <>
                  "got: #{inspect(other)}"

        %{} ->
          server
      end

    if kind != nil and unbounded? do
      raise ArgumentError,
            "law #{name} without :instances, for any number of clients, states only its " <>
              ":invariants and :always, so it accepts no :#{kind}"
    end

    if kind != nil and unlimited? do
      raise ArgumentError,
            "law #{name} runs its clients for any number of turns, so it states that " <>
              "every point of every run is safe, and accepts no :#{kind}"
    end

    # What a law over any number of clients and turns states at every point
    # of every run, over the states its servers and clients last carried.
    always =
      case law do
        %{always: always} when is_atom(always) and server != nil and unbounded? ->
          %{"always" => %{"name" => Atom.to_string(always)}}

        %{always: always} when is_atom(always) ->
          raise ArgumentError,
                "law #{name} accepts :always only without :instances, for any number of clients"

        %{always: other} ->
          raise ArgumentError,
                "law #{name} :always must be a function name, got: #{inspect(other)}"

        %{} ->
          %{}
      end

    if unbounded? and map_size(server.invariants) == 0 and always == %{} do
      raise ArgumentError,
            "law #{name} without :instances, for any number of clients, requires " <>
              ":invariants or :always"
    end

    trust =
      case law do
        %{trust: :native} ->
          %{"trust" => "native"}

        %{trust: :kernel} ->
          %{}

        %{trust: other} ->
          raise ArgumentError,
                "law #{name} :trust must be :kernel or :native, got: #{inspect(other)}"

        %{} ->
          %{}
      end

    theorem =
      requires
      |> Map.merge(trust)
      |> Map.merge(always)
      |> Map.merge(%{
        "kind" => "theorem",
        "name" => Atom.to_string(name),
        "params" => Enum.map(names, &Atom.to_string/1),
        "proof" => proof,
        "span" => []
      })

    theorem =
      if kind,
        do: Map.put(theorem, Atom.to_string(kind), %{"name" => Atom.to_string(helper)}),
        else: theorem

    {{name, length(params)}, theorem, server}
  end

  defp law!(law) do
    raise ArgumentError,
          "law must be a map with :name as {name, params}, got: #{inspect(law)}"
  end

  # A server option mapping names in the law's :servers to function names, as
  # each server's functions in order, as a server may be given several times.
  defp server_predicates!(name, option, entries, server)
       when is_list(entries) and server != nil do
    for entry <- entries do
      case entry do
        {target, function}
        when is_atom(target) and is_atom(function) and is_map_key(server.names, target) ->
          :ok

        _ ->
          raise ArgumentError,
                "law #{name} :#{option} must map names in its :servers to " <>
                  "function names, got: #{inspect(entry)}"
      end
    end

    Enum.group_by(entries, &elem(&1, 0), &elem(&1, 1))
  end

  defp server_predicates!(name, option, entries, _server) do
    raise ArgumentError,
          "law #{name} :#{option} must map names in its :servers to function " <>
            "names, got: #{inspect(entries)}"
  end

  # The servers and client roles of a server law as {name, module, argument} in
  # the order given, with arguments as Core whose law variables are its
  # parameters.
  defp server_entries!(name, names, servers, roles, law) do
    # A server's state is passed to its invariant as `state`, and the
    # servers and clients to the ensures or reaches property as `servers`
    # and `clients`. A law over any number of clients and turns takes them as
    # `lynx_turns` and `lynx_instances`.
    for var <- [:state, :history, :servers, :clients, :instances, :lynx_turns, :lynx_instances],
        var in names do
      raise ArgumentError, "law #{name} runs servers, so no variable may be named #{var}"
    end

    # Clients take a positive number of turns, or any number, and each role
    # has a positive number of instances. A law whose clients take any number
    # of turns, for a given number of instances, also states that they
    # progress in every fair run, unless it gives `fairness: false`. A law
    # without instances is for any number of clients and turns.
    {turns, instances, fairness} =
      case law do
        %{instances: instances} ->
          turns = law[:turns]

          if not ((is_integer(turns) and turns > 0) or turns == :infinity) do
            raise ArgumentError,
                  "law #{name} :turns must be a positive integer or :infinity, " <>
                    "got: #{inspect(turns)}"
          end

          if not (is_integer(instances) and instances > 0) do
            raise ArgumentError,
                  "law #{name} :instances must be a positive integer, got: #{inspect(instances)}"
          end

          fairness =
            case law do
              %{fairness: fairness} when turns != :infinity ->
                raise ArgumentError,
                      "law #{name} accepts :fairness only with turns: :infinity, " <>
                        "got: #{inspect(fairness)}"

              %{fairness: fairness} when is_boolean(fairness) ->
                fairness

              %{fairness: other} ->
                raise ArgumentError,
                      "law #{name} :fairness must be a boolean, got: #{inspect(other)}"

              %{} ->
                true
            end

          {if(turns == :infinity, do: "infinity", else: turns), instances, fairness}

        # Any number of clients, each taking any number of turns.
        %{} ->
          for key <- [:turns, :fairness], Map.has_key?(law, key) do
            raise ArgumentError,
                  "law #{name} accepts #{inspect(key)} only with :instances, got: " <>
                    inspect(law[key])
          end

          {"infinity", "infinity", true}
      end

    # The servers and clients read the instances of each role as
    # `lynx_instances`: the count the law quantifies, or its own.
    instances_core =
      if instances == "infinity",
        do: :cerl.c_var(:lynx_instances),
        else: :cerl.abstract(instances)

    vars =
      names
      |> Map.new(fn var -> {var, :cerl.c_var(var)} end)
      |> Map.put(:lynx_instances, instances_core)

    entries = fn entries, kind ->
      if not (is_list(entries) and Keyword.keyword?(entries) and
                entries == Enum.uniq_by(entries, &elem(&1, 0))) do
        raise ArgumentError,
              "law #{name} #{kind} must be a keyword list of unique names, got: " <>
                inspect(entries)
      end

      for {entry, spec} <- entries do
        case spec do
          {module, arg} when is_atom(module) ->
            {entry, module, argument_core!(name, kind, arg, vars)}

          _ ->
            raise ArgumentError,
                  "law #{name} #{kind} must map names to {module, argument}, got: " <>
                    inspect({entry, spec})
        end
      end
    end

    %{
      servers: entries.(servers, ":servers"),
      roles: entries.(roles, ":clients"),
      names: Map.new(servers, fn {entry, _} -> {entry, true} end),
      invariants: %{},
      eventually_always: %{},
      infinitely_often: %{},
      turns: turns,
      instances: instances,
      fairness: fairness
    }
  end

  @unsupported_server_behaviours [:supervisor, :supervisor_bridge, :gen_event, Supervisor]

  # Encodes the servers and client roles of a server law, translating the
  # callbacks of their modules, which must be other modules than the law's.
  defp server_law!(%__MODULE__{stack: stack} = translation, name, law, server) do
    collector = Map.get(server, :collector, :none)
    collectors = if collector == :none, do: [], else: [{:collector, elem(collector, 0), nil}]

    for {_, module, _} <- server.servers ++ server.roles ++ collectors, module == name do
      raise ArgumentError,
            "law #{law} uses #{inspect(module)}, the module of the law, which must define " <>
              "its servers, clients and collector in other modules"
    end

    law_file = translation.modules[name].file

    {servers_with_behaviour, translation} =
      Enum.map_reduce(server.servers, translation, fn {entry, module, arg}, translation ->
        {target, translation} = fetch_module!(translation, module, fn -> [file: law_file] end)
        behaviour = server_behaviour!(module, target.behaviours, law, law_file)
        {{entry, module, arg, behaviour}, translation}
      end)

    case :lynx_core_to_leanj.server_law(
           name,
           servers_with_behaviour,
           server.roles,
           collector,
           %{},
           translation.funs,
           {%{translation | stack: [name | stack]}, &remote_call/6}
         ) do
      {:ok, encoded_servers, roles, encoded_collector, dispatches, funs, translation} ->
        # Each invariant is encoded with the server whose loop checks it, and
        # what the law states it settles into or returns to with the server
        # whose loop returns it, as the list of helpers the law gives the server.
        servers =
          for {{entry, _, _}, encoded} <- Enum.zip(server.servers, encoded_servers) do
            for option <- [:invariants, :eventually_always, :infinitely_often],
                reduce: encoded do
              encoded ->
                case Map.fetch!(server, option) do
                  %{^entry => predicates} ->
                    names =
                      for predicate <- predicates, do: %{"name" => Atom.to_string(predicate)}

                    Map.put(encoded, Atom.to_string(option), names)

                  %{} ->
                    encoded
                end
            end
          end

        # Pooled literals are defined where the law's file uses them.
        translation = %{translation | stack: stack, funs: funs}

        # The run of the servers is in the runtime module of erlang, which is
        # imported even when erlang has no file. Laws with gen_statem servers
        # also import the runtime module of gen_statem.
        translation =
          update_in(translation.external_calls[name], &MapSet.put(&1 || MapSet.new(), :erlang))

        translation = put_in(translation.builtin_modules[:erlang], true)

        has_gen_statem? =
          Enum.any?(servers_with_behaviour, fn {_, _, _, behaviour} ->
            behaviour == :gen_statem
          end)

        translation =
          if has_gen_statem? do
            translation
            |> update_in(
              [Access.key!(:external_calls), name],
              &MapSet.put(&1 || MapSet.new(), :gen_statem)
            )
            |> put_in([Access.key!(:builtin_modules), :gen_statem], true)
          else
            translation
          end

        encoded = %{
          "servers" => servers,
          "roles" => roles,
          "turns" => server.turns,
          "instances" => server.instances,
          "module" => :lynx_core_to_leanj.module_name(name)
        }

        encoded = if dispatches, do: Map.put(encoded, "dispatches", true), else: encoded
        encoded = if server[:publishes], do: Map.put(encoded, "publishes", true), else: encoded
        encoded = if server[:histories], do: Map.put(encoded, "histories", true), else: encoded

        encoded =
          if server.fairness,
            do: encoded,
            else: Map.put(encoded, "fairness", false)

        encoded =
          if encoded_collector == :none,
            do: encoded,
            else: Map.put(encoded, "collector", encoded_collector)

        {encoded, translation}

      {:error, anno, reason} ->
        raise CompileError,
              source_location(anno, translation.modules[name].file) ++ [description: reason]
    end
  end

  defp server_behaviour!(module, behaviours, law, file) do
    gen_server? = :gen_server in behaviours or GenServer in behaviours
    gen_statem? = :gen_statem in behaviours
    unsupported = Enum.filter(@unsupported_server_behaviours, &(&1 in behaviours))

    cond do
      gen_server? and gen_statem? ->
        raise CompileError,
          file: file,
          description:
            "law #{law} server #{inspect(module)} declares both :gen_server and :gen_statem behaviours"

      gen_statem? ->
        :gen_statem

      gen_server? ->
        :gen_server

      unsupported != [] ->
        raise CompileError,
          file: file,
          description:
            "law #{law} server #{inspect(module)} declares unsupported server behaviour " <>
              Enum.map_join(unsupported, ", ", &inspect/1)

      true ->
        :gen_server
    end
  end

  # A server or client argument as Core, with each law variable in place of its
  # Lynx.Var.
  defp argument_core!(name, kind, %Lynx.Var{name: var} = value, vars) do
    case vars do
      %{^var => core} ->
        core

      %{} ->
        raise ArgumentError, "law #{name} #{kind} uses an unknown variable: #{inspect(value)}"
    end
  end

  defp argument_core!(name, kind, tuple, vars) when is_tuple(tuple),
    do:
      tuple
      |> Tuple.to_list()
      |> Enum.map(&argument_core!(name, kind, &1, vars))
      |> :cerl.c_tuple_skel()

  defp argument_core!(name, kind, [head | tail], vars),
    do:
      :cerl.c_cons_skel(
        argument_core!(name, kind, head, vars),
        argument_core!(name, kind, tail, vars)
      )

  defp argument_core!(name, kind, map, vars) when is_map(map) do
    pairs =
      for {key, value} <- map |> Map.to_list() |> Enum.sort() do
        :cerl.c_map_pair(
          argument_core!(name, kind, key, vars),
          argument_core!(name, kind, value, vars)
        )
      end

    :cerl.c_map(pairs)
  end

  defp argument_core!(name, kind, value, _vars) do
    if :cerl.is_literal_term(value) do
      :cerl.abstract(value)
    else
      raise ArgumentError, "law #{name} #{kind} must contain only data, got: #{inspect(value)}"
    end
  end

  @doc "Translates the requested functions and their local and remote callees."
  def translate(%__MODULE__{stack: stack} = translation, name, names) do
    {module, translation} = fetch_module!(translation, name, fn -> [] end)

    for {function, arity} <- names do
      validate_function!(module, name, function, arity, fn -> [file: module.file] end)
    end

    # Every function of a cut off module is cut off, so none reaches the
    # protocol it implements.
    cut_module? = name in translation.cutoffs

    {dispatch, translation} =
      if cut_module?, do: {:none, translation}, else: local_dispatch(translation, module)

    cutoffs =
      if cut_module?,
        do: for({function, arity} <- Map.keys(module.definitions), do: {name, function, arity}),
        else: translation.cutoffs

    definitions =
      Enum.reduce(cutoffs, module.definitions, fn
        {^name, function, arity}, definitions ->
          validate_function!(module, name, function, arity, fn -> [file: module.file] end)

          Map.update!(definitions, {function, arity}, fn
            {:function, core} -> {:cutoff, core}
          end)

        _, definitions ->
          definitions
      end)

    context = {%{translation | stack: [name | stack]}, &remote_call/6}
    %{translations: translations, literals: literals} = module
    %{funs: funs} = translation

    suffixed =
      for {^name, function, arity} <- Map.keys(translation.termination_suffixes),
          do: {function, arity}

    case :lynx_core_to_leanj.translate(
           name,
           definitions,
           names,
           translations,
           literals,
           funs,
           suffixed,
           translation.dynamic,
           context,
           dispatch
         ) do
      {:ok, functions, literals, funs, translation} ->
        updated = %{module | translations: propagate_purity(functions), literals: literals}

        %{
          translation
          | modules: Map.put(translation.modules, name, updated),
            funs: funs,
            stack: stack
        }

      {:error, span_anno, reason} ->
        raise CompileError,
              source_location(span_anno, module.file) ++
                [description: String.replace(reason, "\n", "\n    ")]
    end
  end

  # Implementations calling their own protocol would form a module cycle
  # through it, so they call local copies of its dispatch instead. Cut off
  # functions of the protocol are not copied, so calling them reaches the cutoff.
  defp local_dispatch(translation, %{protocol: {protocol, calls}} = module) do
    cut =
      if protocol in translation.cutoffs,
        do: calls,
        else: for({^protocol, function, arity} <- translation.cutoffs, do: {function, arity})

    if calls -- cut == [] do
      {:none, translation}
    else
      {data, translation} = fetch_module!(translation, protocol, fn -> [file: module.file] end)
      {{protocol, data.definitions, cut}, translation}
    end
  end

  defp local_dispatch(translation, _module), do: {:none, translation}

  # GenServer.start_link/2 is replaced by Lynx.Servers.GenServer.start, which
  # the runtime module of erlang exports, so its callers import that module.
  defp remote_call(
         %__MODULE__{stack: [caller | _]} = translation,
         module,
         function,
         arity,
         _,
         funs
       )
       when {module, function, arity} == {GenServer, :start_link, 2} do
    translation =
      update_in(%{translation | funs: funs}.external_calls[caller], fn
        nil -> MapSet.new([:erlang])
        set -> MapSet.put(set, :erlang)
      end)

    # The runtime module of erlang is imported even when erlang has no file.
    translation = put_in(translation.builtin_modules[:erlang], true)

    {{:concurrent, false}, translation.funs, translation}
  end

  # :gen_statem.start_link/3 is replaced by Lynx.Servers.GenStatem.start (or
  # startWithOptions), which the runtime module of gen_statem exports, so its
  # callers import that module. When cut off, fall through to the cutoff path.
  defp remote_call(
         %__MODULE__{stack: [caller | _]} = translation,
         :gen_statem,
         :start_link,
         3,
         span_anno,
         funs
       ) do
    if cut?(translation, :gen_statem, :start_link, 3) do
      remote_call_regular(translation, :gen_statem, :start_link, 3, span_anno, funs)
    else
      translation =
        update_in(%{translation | funs: funs}.external_calls[caller], fn
          nil -> MapSet.new([:gen_statem])
          set -> MapSet.put(set, :gen_statem)
        end)

      # The runtime module of gen_statem is imported even when gen_statem has no file.
      translation = put_in(translation.builtin_modules[:gen_statem], true)

      {{:concurrent, false}, translation.funs, translation}
    end
  end

  # Check whether a remote function is cut off without loading or translating it.
  defp remote_call(
         %__MODULE__{} = translation,
         module,
         {:cut, function},
         arity,
         _,
         funs
       ) do
    translation = %{translation | funs: funs}
    {cut?(translation, module, function, arity), translation.funs, translation}
  end

  # Check whether a module exports a function without translating its body or
  # adding a module dependency (used for gen_statem format_status/1,2 checks).
  defp remote_call(
         %__MODULE__{stack: [caller | _]} = translation,
         module,
         {:exported, function},
         arity,
         span_anno,
         funs
       ) do
    translation = %{translation | funs: funs}
    location = fn -> source_location(span_anno, translation.modules[caller].file) end
    {target, translation} = fetch_module!(translation, module, location)
    {MapSet.member?(target.beam_exports, {function, arity}), translation.funs, translation}
  end

  defp remote_call(
         %__MODULE__{stack: [_caller | _]} = translation,
         module,
         function,
         arity,
         span_anno,
         funs
       ) do
    remote_call_regular(translation, module, function, arity, span_anno, funs)
  end

  defp remote_call_regular(
         %__MODULE__{stack: [caller | _]} = translation,
         module,
         function,
         arity,
         span_anno,
         funs
       ) do
    translation = %{translation | funs: funs}
    bif = lean_bif(module, function, arity)

    # Cut off functions are defined in a file of their own for each module,
    # which imports nothing, so calling one imports only that file.
    dependency =
      if bif == :error and cut?(translation, module, function, arity),
        do: {:cutoffs, module},
        else: module

    translation =
      if module == caller do
        translation
      else
        update_in(translation.external_calls[caller], fn
          nil -> MapSet.new([dependency])
          set -> MapSet.put(set, dependency)
        end)
      end

    case bif do
      {:ok, purity} ->
        translation = put_in(translation.builtin_modules[module], true)

        # Asking which functions a module exports needs the program to list them.
        translation =
          if {module, function, arity} in [
               {:erlang, :function_exported, 3},
               {:erlang, :module_loaded, 1}
             ],
             do: %{translation | exports?: true},
             else: translation

        # Code reached by laws over any number of turns calls the marked
        # variants of built-ins observing pids or references.
        purity =
          if {module, function, arity} in translation.marked,
            do: {:marked, purity},
            else: purity

        {purity, translation.funs, translation}

      :error ->
        # Built-ins OTP implements in C must be built into Lean, unless they
        # are cut off. Their modules' sources hold only stubs for them.
        if :erlang.is_builtin(module, function, arity) and
             not cut?(translation, module, function, arity) do
          location = fn -> source_location(span_anno, translation.modules[caller].file) end
          raise_unsupported!(module, function, arity, location)
        end

        # Calls by module name reach only exported functions, as in OTP.
        cond do
          module != caller ->
            translate_remote(translation, module, function, arity, span_anno)

          exported?(translation.modules[caller], function, arity) ->
            :local

          true ->
            {:undefined, translation.funs, translation}
        end
    end
  end

  defp translate_remote(
         %__MODULE__{stack: [caller | _]} = translation,
         module,
         function,
         arity,
         span_anno
       ) do
    location = fn -> source_location(span_anno, translation.modules[caller].file) end
    {target, translation} = fetch_module!(translation, module, location)

    cond do
      not exported?(target, function, arity) ->
        {:undefined, translation.funs, translation}

      cut?(translation, module, function, arity) ->
        translation = define_cutoff(translation, module, function, arity)
        {{:pure, false}, translation.funs, translation}

      true ->
        translate_defined(translation, module, function, arity, location)
    end
  end

  # A cut off function is defined without translating its module, which may
  # be the caller's own caller: it does not return, whatever its arguments.
  # Its module may be being translated, which then replaces its translations,
  # so the definition is kept apart until the program is assembled.
  defp define_cutoff(translation, module, function, arity) do
    if Map.has_key?(translation.cut, {module, function, arity}) do
      translation
    else
      definition = %{
        "kind" => "def",
        "name" => Atom.to_string(function),
        "params" =>
          for(index <- 0..(arity - 1)//1, do: %{"kind" => "var", "name" => index, "span" => []}),
        "body" => %{
          "kind" => "cutoff",
          "function" => Exception.format_mfa(module, function, arity),
          "span" => []
        },
        "span" => []
      }

      entry = %{
        translation: definition,
        local_calls: [],
        size_calls: [],
        purity: :pure,
        dispatches: false
      }

      put_in(translation.cut[{module, function, arity}], entry)
    end
  end

  defp raise_unsupported!(module, function, arity, location) do
    mfa = Exception.format_mfa(module, function, arity)

    raise CompileError,
          location.() ++
            [
              description:
                "unsupported built-in function #{mfa}. If the laws' inputs never reach it, " <>
                  "cut it off with `cutoff &#{mfa}` in the laws group " <>
                  "(cutoffs can also be supplied to Lynx.verify/3 as " <>
                  "`cutoffs: [#{inspect({module, function, arity})}]`)"
            ]
  end

  defp translate_defined(translation, module, function, arity, location) do
    if module in translation.stack do
      cycle = Enum.map_join(Enum.reverse([module | translation.stack]), " -> ", &inspect/1)

      raise CompileError,
            location.() ++
              [
                description:
                  "cyclic module call to #{Exception.format_mfa(module, function, arity)} (#{cycle})"
              ]
    end

    translation =
      try do
        translate(translation, module, [{function, arity}])
      rescue
        error in CompileError ->
          reraise called_from(error, module, function, arity, location.()), __STACKTRACE__
      end

    %{purity: purity, dispatches: dispatches} =
      translation.modules[module].translations[{function, arity}]

    {{purity, dispatches}, translation.funs, translation}
  end

  # Errors in dependencies list the remote calls that reached them, innermost
  # first, as stack traces do.
  defp called_from(%CompileError{description: description} = error, module, function, arity, at) do
    call =
      "#{Path.relative_to_cwd(at[:file])}:#{at[:line]}: #{Exception.format_mfa(module, function, arity)}"

    %{error | description: description <> "\n    " <> call}
  end

  defp source_location(annotations, default_file) do
    file =
      case List.keyfind(annotations, :file, 0) do
        {:file, file} when file not in [[], ""] -> :unicode.characters_to_binary(file)
        _ -> default_file
      end

    line =
      Enum.find_value(annotations, fn
        {line, column} when is_integer(line) and line > 0 and is_integer(column) -> line
        line when is_integer(line) and line > 0 -> line
        _ -> nil
      end)

    [file: file, line: line]
  end

  defp fetch_module!(translation, module, location) do
    case translation.modules do
      %{^module => data} ->
        {data, translation}

      %{} ->
        data = load_module!(module, location)
        {data, put_in(translation.modules[module], data)}
    end
  end

  defp cut?(translation, module, function, arity) do
    module in translation.cutoffs or {module, function, arity} in translation.cutoffs
  end

  # Where a module's BEAM is. The runtime loads preloaded modules from itself,
  # but OTP also ships their BEAMs, which translate as any other module.
  defp which_beam(module) do
    case :code.which(module) do
      :preloaded -> :code.where_is_file(~c"#{module}.beam")
      other -> other
    end
  end

  defp load_module!(module, location) do
    beam =
      case which_beam(module) do
        # Modules compiled in memory, as in scripts, have no BEAM file.
        [] ->
          case Lynx.Recorder.fetch(module) do
            {:ok, beam} ->
              beam

            :error ->
              raise CompileError,
                    location.() ++
                      [
                        description:
                          "#{inspect(module)} was compiled in memory without a BEAM file; " <>
                            "add `use Lynx.Recorder` to it, and compile it while the :lynx " <>
                            "application runs"
                      ]
          end

        path when is_list(path) ->
          path

        :non_existing ->
          raise CompileError, location.() ++ [description: "unknown module #{inspect(module)}"]

        # `mix test --cover` loads modules cover-compiled in memory, without debug
        # information, but leaves the BEAM file they were compiled from on the code path.
        :cover_compiled ->
          case :code.where_is_file(~c"#{module}.beam") do
            path when is_list(path) ->
              path

            :non_existing ->
              raise CompileError,
                    location.() ++
                      [
                        description:
                          "#{inspect(module)} is cover-compiled and its BEAM file is not on the code path"
                      ]
          end

        reason ->
          raise CompileError,
                location.() ++
                  [description: "cannot locate BEAM for #{inspect(module)}: #{inspect(reason)}"]
      end

    {^module, data} = load_beam!(beam, location, module)
    data
  end

  defp load_beam!(beam, location, expected_module \\ nil) do
    case :beam_lib.chunks(beam, [:debug_info, :compile_info]) do
      {:ok, {module, [debug_info: {:debug_info_v1, backend, data}, compile_info: info]}} ->
        case backend.debug_info(:core_v1, module, data, []) do
          {:ok, core} ->
            default_file = if is_list(beam), do: beam, else: "nofile"
            file = info |> Keyword.get(:source, default_file) |> :unicode.characters_to_binary()

            {module, module_data(file, core)}

          {:error, reason} ->
            raise CompileError,
                  location.() ++
                    [
                      description:
                        "cannot convert debug information for #{inspect(module)} to Core: #{inspect(reason)}"
                    ]
        end

      {:error, :beam_lib, _} = error ->
        message = error |> :beam_lib.format_error() |> IO.chardata_to_string()
        context = if expected_module, do: " for #{inspect(expected_module)}", else: ""

        raise CompileError,
              location.() ++ [description: "cannot read BEAM#{context}: #{message}"]

      {:ok, {module, _}} ->
        raise CompileError,
              location.() ++
                [
                  description:
                    "no supported debug information for #{inspect(module)}; compile with debug_info"
                ]
    end
  end

  defp module_data(file, core) do
    case :lynx_core_to_leanj.to_definitions(core) do
      {:error, span_anno, reason} ->
        raise CompileError, source_location(span_anno, file) ++ [description: reason]

      definitions ->
        # The gen_server callbacks that `use GenServer` injects, which its
        # source holds, are left out: the model gives modules that do not
        # define them OTP's defaults.
        source = {:file, GenServer.module_info(:compile)[:source]}
        callbacks = MapSet.new(:gen_server.behaviour_info(:callbacks))

        injected =
          for {key, {_, fun}} <- definitions,
              key in callbacks and source in :cerl.get_ann(fun),
              into: MapSet.new(),
              do: key

        exports = MapSet.new(:cerl.module_exports(core), &:cerl.var_name/1)

        behaviours =
          for {key, value} <- :cerl.module_attrs(core),
              :cerl.is_literal(key) and :cerl.concrete(key) in [:behaviour, :behavior],
              :cerl.is_literal(value),
              behaviour <- List.wrap(:cerl.concrete(value)),
              is_atom(behaviour),
              into: MapSet.new(),
              do: behaviour

        %{
          definitions: definitions,
          exports: MapSet.difference(exports, injected),
          # What the module exports on the BEAM, which programs may ask about.
          beam_exports: exports,
          behaviours: behaviours,
          protocol: :lynx_core_to_leanj.called_protocol(core),
          translations: %{},
          literals: %{},
          laws: [],
          file: file
        }
    end
  end

  defp exported?(%{exports: exports}, function, arity),
    do: MapSet.member?(exports, {function, arity})

  defp validate_function!(target, module, function, arity, location) do
    if not Map.has_key?(target.definitions, {function, arity}) do
      raise CompileError,
            location.() ++
              [description: "undefined function #{Exception.format_mfa(module, function, arity)}"]
    end
  end

  @doc """
  Assembles translated modules in dependency order.

  The runner adds the group's prelude and postlude modules to their imports and
  computes the cache keys.
  """
  def assemble(
        %__MODULE__{
          modules: modules,
          termination_suffixes: suffixes,
          funs: funs,
          external_calls: external_calls,
          builtin_modules: builtin_modules,
          cut: cut
        } = translation
      ) do
    # Cut off functions other modules called join their modules' translations.
    modules =
      Enum.reduce(cut, modules, fn {{module, function, arity}, entry}, modules ->
        update_in(modules[module].translations, &Map.put_new(&1, {function, arity}, entry))
      end)

    # Targets of `recur: true` suffixes share them with their recursive group.
    {modules, recursive} =
      Enum.reduce(suffixes, {modules, %{}}, fn {{module, function, arity}, suffix},
                                               {modules, recursive} ->
        {%Lynx.Lean{} = suffix, opts} =
          case suffix do
            {suffix, opts} -> {suffix, Keyword.validate!(opts, recur: false, chunk_clauses: nil)}
            suffix -> {suffix, [recur: false, chunk_clauses: nil]}
          end

        path = [module, :translations, {function, arity}, :translation]

        # A cut off function does not return, so it has nothing to terminate.
        if cut?(translation, module, function, arity) do
          raise CompileError,
            file: suffix.file,
            line: suffix_line(suffix),
            description:
              "cannot attach termination suffix to #{Exception.format_mfa(module, function, arity)}: function is cut off"
        end

        if get_in(modules, path ++ ["kind"]) != "def" do
          raise CompileError,
            file: suffix.file,
            line: suffix_line(suffix),
            description:
              "cannot attach termination suffix to #{Exception.format_mfa(module, function, arity)}: function is not translated"
        end

        json = %{
          "source" => suffix.source,
          "file" => suffix.file,
          "span" =>
            case suffix.span do
              {line, column} -> [line, column]
              line -> [line]
            end,
          "indentation" => suffix.indentation
        }

        json =
          case opts[:chunk_clauses] do
            nil ->
              json

            size when is_integer(size) and size >= 2 ->
              Map.put(json, "chunk_clauses", size)

            other ->
              raise CompileError,
                file: suffix.file,
                line: suffix_line(suffix),
                description:
                  "expected :chunk_clauses to be an integer of at least 2, got: #{inspect(other)}"
          end

        modules = update_in(modules, path, &Map.put(&1, "termination_suffix", json))

        recursive =
          if opts[:recur],
            do: Map.update(recursive, module, [{function, arity}], &[{function, arity} | &1]),
            else: recursive

        {modules, recursive}
      end)

    dispatcher_purity = dispatcher_purity(modules, funs)
    {cutoffs, files_modules} = split_cutoffs(modules)
    graph = :digraph.new()

    try do
      for {name, _} <- files_modules, do: :digraph.add_vertex(graph, [name])

      for {name, dependencies} <- external_calls,
          dependency <- dependencies,
          Map.has_key?(files_modules, dependency) do
        :digraph.add_edge(graph, [dependency], [name])
      end

      names = topsort(graph)

      # The cut off functions of each module, which import nothing, come first.
      cutoffs_files =
        for {name, defined} <- Enum.sort(cutoffs) do
          file = %{
            "module" => cutoffs_module(name),
            "file" => modules[name].file,
            "imports" => [],
            "contents" => defined
          }

          # Laws over any number of turns reach cut off functions too, and the
          # equivariance of their callers needs a lemma for each.
          if MapSet.size(translation.marked) > 0,
            do: Map.put(file, "equivariant", true),
            else: file
        end

      # Programs asking which functions a module exports need the table to list
      # them, even when they make no function values.
      exports = exports(translation)
      table? = map_size(funs) > 0 or exports != []

      # Laws follow the program, so their statements may reference its table.
      laws_contents =
        for [name] <- names,
            module = Map.fetch!(modules, name),
            module.laws != [],
            into: %{},
            do: {name, assemble_laws(module, table?, dispatcher_purity)}

      files =
        cutoffs_files ++
          Enum.map(names, fn [name] ->
            module = Map.fetch!(files_modules, name)

            # Modules holding only cut off functions have no file, so calls that
            # name them, such as to callbacks they do not define, import nothing.
            # A module calling its own cut off functions imports them too.
            own =
              if Enum.any?(translation.modules[name].translations, &cutoff?/1),
                do: [{:cutoffs, name}],
                else: []

            imports =
              for dependency <- Enum.concat(Map.get(external_calls, name, MapSet.new()), own),
                  importable?(dependency, files_modules, cutoffs, modules, builtin_modules),
                  into: MapSet.new(),
                  do: dependency

            imports = if builtin_modules[name], do: MapSet.put(imports, name), else: imports

            # The runs of the module's server laws are definitions of its own
            # file, after its functions, so that postludes can state what their
            # laws prove about them.
            server_laws =
              Enum.filter(Map.get(laws_contents, name, []), &Map.has_key?(&1, "server"))

            file = %{
              "module" => :lynx_core_to_leanj.module_name(name),
              "file" => module.file,
              "imports" => imports |> Enum.map(&import_name/1) |> Enum.sort(),
              "contents" =>
                assemble_module(module.translations, Map.get(recursive, name, [])) ++
                  Enum.map(server_laws, &server_run/1)
            }

            # Code reached by laws over any number of turns is proven
            # equivariant, function by function, as their proofs need.
            file =
              if MapSet.size(translation.marked) > 0,
                do: Map.put(file, "equivariant", true),
                else: file

            dispatches? =
              Enum.any?(module.translations, fn {_, definition} -> definition.dispatches end) or
                laws_dispatch?(server_laws)

            with_dispatcher_purity(file, dispatches?, dispatcher_purity)
          end)

      program =
        if not table? do
          []
        else
          entries = :lynx_core_to_leanj.fun_table(funs, modules, exports)

          program = %{
            "module" => "Erlang.program",
            "file" => "Erlang/program.lean",
            "imports" => Enum.map(files, & &1["module"]),
            "contents" => [
              %{"kind" => "fun_table", "span" => [], "name" => "fun_table", "entries" => entries}
            ]
          }

          dispatches? = Enum.any?(entries, &Map.has_key?(&1, "dispatches"))

          [with_dispatcher_purity(program, dispatches?, dispatcher_purity)]
        end

      # Their namespace nests below the module's, so proofs keep resolving
      # unqualified names as before.
      laws =
        Enum.flat_map(names, fn [name] ->
          # Law helpers may be cut off, so they are found among every translation.
          case laws_contents do
            %{^name => contents} ->
              module = Map.fetch!(modules, name)
              module_name = :lynx_core_to_leanj.module_name(name)

              file = %{
                "module" => module_name <> "._laws",
                "file" => module.file,
                "imports" =>
                  if(Map.has_key?(cutoffs, name), do: [cutoffs_module(name)], else: []) ++
                    [module_name | Enum.map(program, & &1["module"])],
                "contents" => contents
              }

              [with_dispatcher_purity(file, laws_dispatch?(contents), dispatcher_purity)]

            %{} ->
              []
          end
        end)

      files ++ program ++ laws
    after
      :digraph.delete(graph)
    end
  end

  # A definition is as impure as its callees, and calls function values when they do.
  defp propagate_purity(functions) do
    {functions, changed?} =
      Enum.reduce(functions, {functions, false}, fn {name, definition}, {functions, changed?} ->
        {purity, dispatches} =
          Enum.reduce(definition.local_calls, {definition.purity, definition.dispatches}, fn
            callee, {purity, dispatches} ->
              callee = Map.fetch!(functions, callee)
              {join_purity(purity, callee.purity), dispatches or callee.dispatches}
          end)

        if purity != definition.purity or dispatches != definition.dispatches do
          {Map.put(functions, name, %{definition | purity: purity, dispatches: dispatches}), true}
        else
          {functions, changed?}
        end
      end)

    if changed?, do: propagate_purity(functions), else: functions
  end

  # Calls to function values may reach any entry in the complete program table.
  # They are concurrent when an entry is, sequential when an entry is, and
  # otherwise only apply functions returning `Except`. An entry's own calls to
  # function values have this same purity, so they do not raise it.
  defp dispatcher_purity(modules, funs) do
    Enum.reduce(funs, :apply, fn {_, %{module: module, name: name}}, purity ->
      join_purity(purity, modules[module].translations[name].purity)
    end)
  end

  # Whether laws call the dispatcher: their helpers, or, for server laws, the
  # callbacks of their servers and clients.
  defp laws_dispatch?(laws) do
    Enum.any?(laws, fn law ->
      Enum.any?(@helper_keys, &get_in(law, [&1, "dispatches"])) ||
        get_in(law, ["server", "dispatches"]) ||
        Enum.any?(get_in(law, ["server", "servers"]) || [], fn server ->
          Enum.any?(["invariants", "eventually_always", "infinitely_often"], fn key ->
            Enum.any?(server[key] || [], & &1["dispatches"])
          end)
        end)
    end)
  end

  # The run of a server law, with only what defines it, so that changing its
  # proof keeps the module's file, and the postludes importing it, as they are.
  defp server_run(law) do
    law = Map.take(law, ["kind", "name", "params", "server", "ensures", "reaches", "always"])
    %{"kind" => "server_run", "law" => law, "span" => []}
  end

  # The runner raises dispatching definitions to the program's dispatcher purity,
  # which is therefore part of their files' cache keys.
  defp with_dispatcher_purity(file, false, _purity), do: file

  defp with_dispatcher_purity(file, true, purity),
    do: Map.put(file, "dispatcher_purity", Atom.to_string(purity))

  defp join_purity(left, right), do: :lynx_core_to_leanj.join_purity(left, right)

  defp suffix_line(%Lynx.Lean{span: {line, _}}), do: line
  defp suffix_line(%Lynx.Lean{span: line}), do: line

  # Cut off functions do not return, whatever their arguments, so they call
  # nothing and need no imports. Each module's are defined, by their qualified
  # names, in a file of their own, which only their callers import, so calling
  # one never makes two modules import each other. Modules left without
  # functions or laws have no file.
  defp split_cutoffs(modules) do
    Enum.reduce(modules, {%{}, %{}}, fn {name, module}, {cutoffs, kept} ->
      {cut, rest} = Map.split_with(module.translations, &cutoff?/1)

      cutoffs =
        if cut == %{} do
          cutoffs
        else
          defined =
            for key <- Enum.sort(Map.keys(cut)) do
              [key]
              |> emit_group(cut)
              |> Map.put("module", :lynx_core_to_leanj.module_name(name))
            end

          Map.put(cutoffs, name, defined)
        end

      if rest == %{} and cut != %{} and module.laws == [] do
        {cutoffs, kept}
      else
        {cutoffs, Map.put(kept, name, %{module | translations: rest})}
      end
    end)
  end

  defp cutoff?({_, entry}),
    do: match?(%{"kind" => "def", "body" => %{"kind" => "cutoff"}}, entry.translation)

  # Elixir aliases cannot start with an underscore, so no module's name differs
  # from its cut off functions' module only by case, which some file systems ignore.
  defp cutoffs_module(name), do: :lynx_core_to_leanj.module_name(name) <> "._cutoffs"

  # Files import modules that have a file, or that only the runtime defines.
  defp importable?({:cutoffs, name}, _files_modules, cutoffs, _modules, _builtin),
    do: Map.has_key?(cutoffs, name)

  defp importable?(name, files_modules, _cutoffs, modules, builtin_modules) do
    Map.has_key?(files_modules, name) or Map.has_key?(builtin_modules, name) or
      not Map.has_key?(modules, name)
  end

  defp import_name({:cutoffs, name}), do: cutoffs_module(name)
  defp import_name(name), do: :lynx_core_to_leanj.module_name(name)

  defp assemble_module(functions, recursive) do
    graph = :digraph.new()

    try do
      for {name, _definition} <- functions do
        :digraph.add_vertex(graph, name)
      end

      # Edges point from callees to callers, so dependencies are emitted first.
      for {name, definition} <- functions,
          callee <- definition.local_calls,
          callee != name do
        :digraph.add_edge(graph, callee, name)
      end

      components = :digraph_utils.condensation(graph)

      groups = topsort(components, &declaration_location(functions, &1))
      :digraph.delete(components)
      functions = share_recursive_suffixes(functions, graph, recursive)
      for group <- groups, do: emit_group(group, functions)
    after
      :digraph.delete(graph)
    end
  end

  # Proof strings can reference preceding theorems, so laws keep their given order.
  # The helpers' purity selects how the runner states and proves each law.
  defp assemble_laws(
         %{laws: laws, translations: translations} = module,
         table?,
         dispatcher_purity
       ) do
    Enum.map(laws, fn {{_, arity}, law} ->
      law =
        for key <- @helper_keys, Map.has_key?(law, key), reduce: law do
          law ->
            arity = helper_arity(key, arity, law["server"] != nil)
            Map.update!(law, key, &with_helper_purity(&1, translations, arity))
        end

      # Some run reaching an outcome only differs from every run reaching it
      # for concurrent code, which a server law always runs.
      case law do
        %{"reaches" => reaches} when not is_map_key(law, "server") ->
          level = helper_level(reaches, dispatcher_purity)

          if level != "concurrent" do
            raise CompileError,
              description:
                "law #{law["name"]} uses reaches, which requires concurrent code, " <>
                  "but its reaches property is #{level}"
          end

        %{} ->
          :ok
      end

      # A law over no variables, unless it runs concurrent code, checks the
      # result of a single evaluation, as a test would.
      case law do
        %{"ensures" => ensures} when arity == 0 and not is_map_key(law, "server") ->
          if helper_level(ensures, dispatcher_purity) != "concurrent" do
            IO.warn(
              "law #{law["name"]}/0 has no variables and does not run concurrent code, " <>
                "so it checks a single example. Write it as a test, or make it range over variables",
              law_location(law, module.file)
            )
          end

        %{} ->
          :ok
      end

      # A server law checks its ensures or reaches property of the states at
      # the end of a run.
      for key <- ["ensures", "reaches", "always"],
          purity = get_in(law, [key, "purity"]),
          law["server"] && purity in ["sequential", "concurrent"] do
        property = if key == "always", do: "always", else: "ensures or reaches"

        raise CompileError,
          description:
            "law #{law["name"]} runs servers, so its #{property} property " <>
              "may only depend on " <>
              "the servers, the clients, and the law's arguments, but it is #{purity}"
      end

      # A server checks its state within one step, so its invariant, and what
      # the law states it settles into or returns to, may not read or change the server's
      # process, as sequential and concurrent code do.
      law =
        case law do
          %{"server" => %{"servers" => servers}} ->
            servers =
              for server <- servers do
                for option <- [:invariants, :eventually_always, :infinitely_often],
                    reduce: server do
                  server ->
                    key = Atom.to_string(option)

                    case server do
                      %{^key => entries} ->
                        entries =
                          for entry <- entries do
                            entry = with_helper_purity(entry, translations, arity + 2)

                            if entry["purity"] in ["sequential", "concurrent"] do
                              raise CompileError,
                                description:
                                  "law #{law["name"]} checks servers' states, so its #{inspect(option)} " <>
                                    "#{entry["name"]} may only depend on a state, a history and " <>
                                    "the law's arguments, but it is #{entry["purity"]}"
                            end

                            entry
                          end

                        Map.put(server, key, entries)

                      %{} ->
                        server
                    end
                end
              end

            put_in(law, ["server", "servers"], servers)

          %{} ->
            law
        end

      # A server collects its history within one step, so its collector's
      # callbacks may not read or change the server's process either.
      for %{"name" => callback, "arity" => callback_arity, "call" => call} <-
            get_in(law, ["server", "collector", "callbacks"]) || [],
          call["purity"] in ["sequential", "concurrent"] do
        raise CompileError,
          description:
            "law #{law["name"]} keeps servers' histories, so its collector's " <>
              "#{callback}/#{callback_arity} may only depend on its arguments, " <>
              "but it is #{call["purity"]}"
      end

      if table?, do: Map.put(law, "table", "Erlang.program.fun_table"), else: law
    end)
  end

  # The level a helper runs at, as the runner resolves it: its own purity,
  # raised to the program's dispatcher purity when it calls function values.
  defp helper_level(%{"purity" => purity, "dispatches" => true}, dispatcher_purity),
    do: Atom.to_string(join_purity(String.to_existing_atom(purity), dispatcher_purity))

  defp helper_level(%{"purity" => purity}, _dispatcher_purity), do: purity

  # Where a law's proof is written when it is a Lynx.Lean value, and otherwise
  # the file of the law's module.
  defp law_location(%{"proof" => %{"file" => file, "span" => [line, column]}}, _file),
    do: [file: file, line: line, column: column]

  defp law_location(%{"proof" => %{"file" => file, "span" => [line]}}, _file),
    do: [file: file, line: line]

  defp law_location(%{}, file) when is_binary(file), do: [file: file]
  defp law_location(%{}, _file), do: []

  # A helper's purity, and whether it dispatches.
  defp with_helper_purity(%{"name" => name} = entry, translations, arity) do
    helper = translations[{String.to_existing_atom(name), arity}]
    entry = Map.put(entry, "purity", Atom.to_string(helper.purity))
    if helper.dispatches, do: Map.put(entry, "dispatches", true), else: entry
  end

  defp declaration_location(functions, name) do
    span = functions[name].translation["span"]
    {List.wrap(span), name}
  end

  # Source locations order declarations; module names break ties between modules.
  defp topsort(graph, location \\ &Function.identity/1) do
    ready =
      for group <- :digraph.vertices(graph), :digraph.in_degree(graph, group) == 0 do
        names = Enum.sort_by(group, location)
        {Enum.map(names, location), names, group}
      end
      |> Enum.sort()

    case ready do
      [] ->
        if :digraph.no_vertices(graph) != 0 do
          raise_cycle(graph)
        end

        []

      _ ->
        groups =
          for {_, names, group} <- ready do
            :digraph.del_vertex(graph, group)
            names
          end

        groups ++ topsort(graph, location)
    end
  end

  # Reports a cycle between modules, which translation rejects only when it
  # closes on a module still being translated. Functions are sorted by their
  # condensation, which has no cycles. Edges go from callee to caller, so the
  # cycle is reversed to read as calls.
  defp raise_cycle(graph) do
    start =
      graph
      |> :digraph_utils.cyclic_strong_components()
      |> Enum.concat()
      |> Enum.min()

    cycle =
      graph
      |> :digraph.get_short_cycle(start)
      |> Enum.reverse()
      |> Enum.map_join(" -> ", fn [name] -> inspect(name) end)

    raise CompileError, description: "cyclic module call (#{cycle})"
  end

  # Members of a recursive group reach each other, so they share their purity.
  defp emit_group([name | _] = names, functions) do
    %{purity: purity, dispatches: dispatches} = Map.fetch!(functions, name)

    defs =
      for name <- names do
        %{translation: translation} = Map.fetch!(functions, name)

        if translation["kind"] == "def",
          do: :lynx_core_to_leanj.with_purity(translation, {purity, dispatches}),
          else: translation
      end

    [first | _] = defs
    span = first["span"]

    case group_measures(names, defs, functions) do
      [definition] ->
        definition

      defs ->
        :lynx_core_to_leanj.with_purity(
          %{"kind" => "mutual", "span" => span, "defs" => defs},
          {purity, dispatches}
        )
    end
  end

  # Programs that ask which functions a module exports list the exports of the
  # modules their calls by name reach: those of the dynamic targets.
  defp exports(%__MODULE__{exports?: false}), do: []

  # They are those of the translated modules, which always export
  # module_info/0,1. Modules built into the runtime, which are not
  # translated, export what the running system does.
  defp exports(%__MODULE__{dynamic: dynamic, modules: modules}) do
    for module <- Enum.uniq(for {module, _, _} <- dynamic, do: module),
        {function, arity} <- module_exports(modules, module),
        do: {module, function, arity}
  end

  defp module_exports(modules, module) do
    case modules do
      %{^module => %{beam_exports: exports}} ->
        MapSet.union(exports, MapSet.new(module_info: 0, module_info: 1))

      %{} ->
        module.module_info(:exports)
    end
  end

  # A suffix with `recur: true` extends to the members of its target's recursive
  # group without their own suffix: the functions it reaches that also reach it.
  defp share_recursive_suffixes(functions, graph, recursive) do
    for target <- recursive, reduce: functions do
      functions ->
        suffix = functions[target].translation["termination_suffix"]
        reached = MapSet.new(:digraph_utils.reachable([target], graph))

        for member <- :digraph_utils.reaching([target], graph),
            member in reached,
            reduce: functions do
          functions ->
            update_in(functions[member].translation, fn
              %{"kind" => "def"} = definition ->
                Map.put_new(definition, "termination_suffix", suffix)

              other ->
                other
            end)
        end
    end
  end

  # Recursive groups get a lexicographic measure whose coordinates are constants
  # or `sizeOf` of a parameter plus an offset, ordered by the facts each call
  # carries. Lean still checks every descent. Some groups need each function to
  # weigh its parameters differently, such as nested loops that resume their
  # enclosing loop, which Lean's own search cannot find. Lean's search also
  # gives up on large groups, such as state machines over a bitstring.
  #
  # Groups whose calls all pass a value bound inside a constructor pattern are
  # left to Lean, which then recurses structurally, so their definitions keep
  # reducing by evaluation. Remaining bits of a bitstring, and calls passing a
  # parameter unchanged to another function, rule out structural recursion, so
  # emitting a measure there loses nothing.
  @measure_budget 100_000

  defp group_measures(names, defs, functions) do
    if Enum.any?(defs, &Map.has_key?(&1, "termination_suffix")) do
      defs
    else
      index = names |> Enum.with_index() |> Map.new()

      calls =
        for {name, caller} <- Enum.with_index(names),
            {callee, args} <- Map.fetch!(functions, name).size_calls,
            Map.has_key?(index, callee),
            # A self-call decreases only through an argument bound strictly inside
            # its parameter. Lean checks every call of the resulting measures, so
            # self-calls without one, such as those removed by Lean's preprocessing,
            # are not searched.
            caller != index[callee] or
              Enum.any?(args, &match?({_, kind} when kind in [:lt, :bits], &1)),
            do: {caller, index[callee], args}

      sizes = fn offsets ->
        for definition <- defs do
          for param <- 0..(length(definition["params"]) - 1)//1,
              offset <- offsets,
              do: {:size, param, offset}
        end
      end

      structural? =
        Enum.all?(calls, fn {_, _, args} -> Enum.any?(args, &match?({_, :lt}, &1)) end)

      search = fn ->
        with :error <- lexicographic(sizes.([0]), length(defs), calls),
             do: lexicographic(Enum.map(sizes.([0, 1]), &[{:const, 0} | &1]), length(defs), calls)
      end

      with false <- calls == [] or structural?,
           {:ok, coordinates} <- search.() do
        for {definition, index} <- Enum.with_index(defs) do
          measure =
            Enum.map(coordinates, fn coordinate ->
              case Enum.at(coordinate, index) do
                {:const, value} -> %{"const" => value}
                {:size, param, offset} -> %{"param" => param, "offset" => offset}
              end
            end)

          Map.put(definition, "measure", measure)
        end
      else
        _ -> defs
      end
    end
  end

  # Whether a call strictly decreases a coordinate, keeps it equal, or neither.
  # Only equal coordinates move on to the next one, so Lean's default tactic
  # proves each descent.
  defp compare_rank(_args, {:const, a}, {:const, b}),
    do: if(a > b, do: :gt, else: if(a == b, do: :eq, else: :fail))

  defp compare_rank(_args, {:size, _, offset}, {:const, value}),
    do: if(offset > value, do: :gt, else: :fail)

  defp compare_rank(_args, {:const, _}, {:size, _, _}), do: :fail

  defp compare_rank(args, {:size, param, offset}, {:size, callee, callee_offset}) do
    case Enum.at(args, callee) do
      {^param, kind} when kind in [:lt, :bits] and offset >= callee_offset -> :gt
      {^param, :eq} when offset > callee_offset -> :gt
      {^param, :eq} when offset == callee_offset -> :eq
      _ -> :fail
    end
  end

  defp compare_call({caller, callee, args}, coordinate),
    do: compare_rank(args, Enum.at(coordinate, caller), Enum.at(coordinate, callee))

  # Greedily build coordinates until every call strictly decreases.
  defp lexicographic(_candidates, _functions, []), do: {:ok, []}

  defp lexicographic(candidates, functions, calls) do
    # Ordering the functions is a coordinate Lean always considers.
    orders =
      for function <- 0..(functions - 1)//1 do
        for other <- 0..(functions - 1)//1, do: {:const, if(function == other, do: 1, else: 0)}
      end

    options =
      List.wrap(best_coordinate(candidates, calls)) ++
        List.wrap(call_depths(functions, calls)) ++
        for order <- orders,
            results = Enum.map(calls, &compare_call(&1, order)),
            :fail not in results,
            do: {order, Enum.count(results, &(&1 == :gt))}

    case Enum.max_by(options, &elem(&1, 1), fn -> nil end) do
      {coordinate, strict} when strict > 0 ->
        remaining = Enum.reject(calls, &(compare_call(&1, coordinate) == :gt))

        with {:ok, coordinates} <- lexicographic(candidates, functions, remaining),
             do: {:ok, [coordinate | coordinates]}

      _ ->
        :error
    end
  end

  # When the calls are acyclic, ranking each function above its callees decides
  # all of them in a single coordinate. Otherwise every function would need its
  # own order coordinate, and each descent proof would traverse all of them.
  defp call_depths(functions, calls) do
    callees = Enum.group_by(calls, &elem(&1, 0), &elem(&1, 1))

    depths =
      Enum.reduce_while(0..(functions - 1)//1, %{}, fn function, depths ->
        case call_depth(function, callees, depths, MapSet.new()) do
          {:ok, _depth, depths} -> {:cont, depths}
          :cycle -> {:halt, :cycle}
        end
      end)

    if depths != :cycle do
      {for(function <- 0..(functions - 1)//1, do: {:const, Map.fetch!(depths, function)}),
       length(calls)}
    end
  end

  defp call_depth(function, callees, depths, visiting) do
    cond do
      Map.has_key?(depths, function) ->
        {:ok, depths[function], depths}

      function in visiting ->
        :cycle

      true ->
        visiting = MapSet.put(visiting, function)

        result =
          Enum.reduce_while(Map.get(callees, function, []), {:ok, -1, depths}, fn callee,
                                                                                  {:ok, max,
                                                                                   depths} ->
            case call_depth(callee, callees, depths, visiting) do
              {:ok, depth, depths} -> {:cont, {:ok, max(max, depth), depths}}
              :cycle -> {:halt, :cycle}
            end
          end)

        with {:ok, max, depths} <- result do
          {:ok, max + 1, Map.put(depths, function, max + 1)}
        end
    end
  end

  # The coordinate deciding the most calls while keeping the others equal,
  # assigning ranks function by function and pruning failed calls early.
  defp best_coordinate(candidates, calls) do
    {best, _budget} = assign_ranks(candidates, [], calls, {nil, @measure_budget})
    best
  end

  defp assign_ranks([], chosen, calls, {best, budget}) do
    strict = Enum.count(calls, &(compare_call(&1, chosen) == :gt))

    if strict > 0 and strict > elem(best || {nil, 0}, 1),
      do: {{chosen, strict}, budget},
      else: {best, budget}
  end

  defp assign_ranks([ranks | rest], chosen, calls, acc) do
    index = length(chosen)

    Enum.reduce_while(ranks, acc, fn rank, {best, budget} ->
      chosen = chosen ++ [rank]

      cond do
        budget == 0 ->
          {:halt, {best, 0}}

        Enum.any?(calls, fn {caller, callee, _} = call ->
          caller <= index and callee <= index and index in [caller, callee] and
              compare_call(call, chosen) == :fail
        end) ->
          {:cont, {best, budget - 1}}

        true ->
          {:cont, assign_ranks(rest, chosen, calls, {best, budget - 1})}
      end
    end)
  end
end
