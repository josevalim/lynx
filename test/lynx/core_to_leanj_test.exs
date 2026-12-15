defmodule Lynx.CoreToLeanjTest do
  use ExUnit.Case, async: true

  test "cutoffs retain the signature without traversing the original body" do
    body = :cerl.c_primop(:cerl.c_atom(:unsupported_body), [])
    defs = definitions([definition(:entry, body)])
    {:function, core} = defs[{:entry, 1}]
    defs = Map.put(defs, {:entry, 1}, {:cutoff, core})

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :pure,
                local_calls: [],
                translation: %{
                  "kind" => "def",
                  "name" => "entry",
                  "params" => [_],
                  "body" => %{"kind" => "cutoff"}
                }
              }
            }, []} = translate(defs)
  end

  test "calls nested in arguments are bound in order before the call" do
    abs = :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:abs), [:cerl.c_var(0)])
    neg = :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:-), [:cerl.c_var(0)])
    body = :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:+), [abs, neg])

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "bind",
                    "vars" => [%{"kind" => "var", "name" => %{"generated" => 0}} = first],
                    "computation" => %{"kind" => "remote_call", "name" => "abs"},
                    "body" => %{
                      "kind" => "bind",
                      "vars" => [%{"kind" => "var", "name" => %{"generated" => 1}} = second],
                      "computation" => %{"kind" => "remote_call", "name" => "-"},
                      "body" => %{
                        "kind" => "remote_call",
                        "name" => "+",
                        "args" => [first, second]
                      }
                    }
                  }
                }
              }
            }, _} = translate(definitions([definition(:entry, body)]))
  end

  test "calls nested in a cons head run after its tail, but their arguments before it" do
    call = fn name, args -> :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(name), args) end
    # [f(g()) | h()] runs g, h, then f, as the BEAM builds lists from their tail.
    body = :cerl.c_cons(call.(:f, [call.(:g, [])]), call.(:h, []))

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "bind",
                    "vars" => [%{"name" => "@lynx0"} = g],
                    "computation" => %{"kind" => "remote_call", "name" => "g"},
                    "body" => %{
                      "kind" => "bind",
                      "vars" => [%{"name" => %{"generated" => 1}} = h],
                      "computation" => %{"kind" => "remote_call", "name" => "h"},
                      "body" => %{
                        "kind" => "bind",
                        "vars" => [%{"name" => %{"generated" => 2}} = f],
                        "computation" => %{"kind" => "remote_call", "name" => "f", "args" => [g]},
                        "body" => %{
                          "kind" => "return",
                          "values" => [%{"kind" => "cons", "head" => f, "tail" => h}]
                        }
                      }
                    }
                  }
                }
              }
            }, _} = translate(definitions([definition(:entry, body)]))
  end

  test "a cons head runs what it computes first before the tail, and its last operation after" do
    # As beam_core_to_ssa orders them, checked against OTP 29 with erlc +from_core.
    for {head, order} <- [
          {"let <X> = call 'o':'g'() in call 'o':'f'(X)", ~w(g h f)},
          {"do call 'o':'g'() call 'o':'f'(1)", ~w(g h f)},
          {"case call 'o':'g'() of <X> when 'true' -> call 'o':'f'(X) end", ~w(g h match)},
          {"call 'example':'f'(call 'o':'g'())", ~w(g h f)},
          {"~{'a':=1,'b'=>2|M}~", ~w(put h update)},
          # A let whose body binds its variable again runs whole after the tail.
          {"let <X> = call 'o':'g'() in let <X> = call 'o':'f'(X) in X", ~w(h g f)}
        ] do
      source = """
      module 'example' ['entry'/1] attributes []
      'entry'/1 = fun (M) -> [#{head} | call 'o':'h'()]
      'f'/1 = fun (X) -> X
      end
      """

      {:ok, tokens, _} = :core_scan.string(String.to_charlist(source))
      {:ok, core} = :core_parse.parse(tokens)
      defs = :lynx_core_to_leanj.to_definitions(core)
      assert {:ok, %{{:entry, 1} => %{translation: %{"body" => translated}}}, _} = translate(defs)
      assert computations(translated) == order, head
    end
  end

  test "binaries nested in arguments are constructed before the call" do
    segment =
      :cerl.c_bitstr(
        :cerl.c_var(0),
        :cerl.c_int(8),
        :cerl.c_int(1),
        :cerl.c_atom(:integer),
        :cerl.abstract([:unsigned, :big])
      )

    body =
      :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:byte_size), [
        :cerl.c_binary([segment])
      ])

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "bind",
                    "vars" => [%{"kind" => "var"} = var],
                    "computation" => %{"kind" => "bitstring_constructor"},
                    "body" => %{"kind" => "remote_call", "name" => "byte_size", "args" => [var]}
                  }
                }
              }
            }, _} = translate(definitions([definition(:entry, body)]))
  end

  test "calls nested in constructors are bound before the constructor" do
    abs = :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:abs), [:cerl.c_var(0)])
    body = :cerl.c_cons(abs, :cerl.c_nil())

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "bind",
                    "vars" => [%{"kind" => "var"} = var],
                    "computation" => %{"kind" => "remote_call", "name" => "abs"},
                    "body" => %{
                      "kind" => "return",
                      "values" => [%{"kind" => "cons", "head" => var}]
                    }
                  }
                }
              }
            }, _} = translate(definitions([definition(:entry, body)]))
  end

  test "writable binary allocation starts with an empty binary" do
    body = :cerl.c_primop(:cerl.c_atom(:bs_init_writable), [:cerl.c_int(256)])

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :pure,
                translation: %{
                  "body" => %{
                    "kind" => "return",
                    "values" => [
                      %{"kind" => "bitstring", "bytes" => [], "last_bits" => 0}
                    ]
                  }
                }
              }
            }, []} = translate(definitions([definition(:entry, body)]))
  end

  test "external function literals share a capture-free remote-call wrapper" do
    capture = :cerl.abstract(&:erlang."=<"/2)
    body = :cerl.c_tuple([capture, capture])

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "values" => [
                      %{
                        "elements" => [
                          %{
                            "kind" => "function",
                            "external" => true,
                            "module" => "erlang",
                            "name" => "=<",
                            "arity" => 2,
                            "captures" => []
                          },
                          %{
                            "kind" => "function",
                            "external" => true,
                            "module" => "erlang",
                            "name" => "=<",
                            "arity" => 2,
                            "captures" => []
                          }
                        ]
                      }
                    ]
                  }
                }
              },
              {:"erlang:=<", 2} => %{
                purity: :pure,
                translation: %{
                  "params" => [%{"name" => 0}, %{"name" => 1}],
                  "body" => %{
                    "kind" => "remote_call",
                    "module" => "Erlang.erlang",
                    "name" => "=<",
                    "args" => [%{"name" => 0}, %{"name" => 1}]
                  }
                }
              }
            }, [{:erlang, :"=<", 2, []}]} = translate(definitions([definition(:entry, body)]))
  end

  test "local and external captures of a function are distinct values sharing an entry" do
    external = :cerl.abstract(Function.capture(:example, :helper, 1))
    body = :cerl.c_tuple([:cerl.c_fname(:helper, 1), external])
    defs = definitions([definition(:entry, body), definition(:helper, :cerl.c_var(0))])

    assert {:ok, functions, []} = translate(defs)

    assert %{
             {:entry, 1} => %{
               translation: %{
                 "body" => %{
                   "values" => [
                     %{
                       "elements" => [
                         %{
                           "kind" => "function",
                           "external" => false,
                           "module" => "example",
                           "name" => "helper",
                           "arity" => 1,
                           "captures" => []
                         },
                         %{
                           "kind" => "function",
                           "external" => true,
                           "module" => "example",
                           "name" => "helper",
                           "arity" => 1,
                           "captures" => []
                         }
                       ]
                     }
                   ]
                 }
               }
             },
             {:helper, 1} => %{}
           } = functions

    refute Map.has_key?(functions, {:"example:helper", 1})
  end

  test "spawning a literal function with arguments spawns an anonymous closure over them" do
    args = :cerl.c_cons(:cerl.c_var(0), :cerl.c_cons(:cerl.c_atom(:ok), :cerl.c_nil()))

    body =
      :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:spawn_link), [
        :cerl.c_atom(:other),
        :cerl.c_atom(:run),
        args
      ])

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "remote_call",
                    "module" => "Erlang.erlang",
                    "name" => "spawn_link",
                    "args" => [
                      %{
                        "kind" => "function",
                        "module" => "example",
                        "name" => "-entry/1-anonymous-0-",
                        "arity" => 0,
                        "captures" => [%{"name" => 0}]
                      }
                    ]
                  }
                }
              },
              {:"-entry/1-anonymous-0-", 1} => %{
                translation: %{
                  "params" => [%{"name" => 0}],
                  "body" => %{
                    "kind" => "remote_call",
                    "module" => "Erlang.other",
                    "name" => "run",
                    "args" => [%{"name" => 0}, %{"kind" => "atom", "value" => "ok"}]
                  }
                }
              }
            }, _} = translate(definitions([definition(:entry, body)]))
  end

  test "spawning with arguments that are not a list of values is rejected" do
    body =
      :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:spawn), [
        :cerl.c_atom(:other),
        :cerl.c_atom(:run),
        :cerl.c_var(0)
      ])

    assert {:error, _, message} = translate(definitions([definition(:entry, body)]))
    assert message =~ "spawning with arguments"
  end

  test "starting a server passes the callbacks the module defines as direct calls" do
    body = start_link([:cerl.c_atom(:other), :cerl.c_var(0)])
    purity = %{{:other, :init, 1} => :pure, {GenServer, :start_link, 2} => :concurrent}

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :concurrent,
                translation: %{
                  "body" => %{
                    "kind" => "gen_server",
                    "module" => %{"kind" => "atom", "value" => "other"},
                    "callbacks" => [
                      %{
                        "name" => "init",
                        "arity" => 1,
                        "vars" => [%{"kind" => "var", "name" => "lynx_callback_1"} = var],
                        "call" => %{
                          "kind" => "remote_call",
                          "module" => "Erlang.other",
                          "name" => "init",
                          "args" => [var],
                          "purity" => "pure"
                        }
                      },
                      %{"name" => "handle_call", "arity" => 3}
                      | _
                    ],
                    "argument" => %{"kind" => "var", "name" => 0}
                  }
                }
              }
            }, calls} = translate(definitions([definition(:entry, body)]), %{}, purity)

    assert {GenServer, :start_link, 2, []} in calls
    assert {:other, :init, 1, []} in calls
  end

  test "starting a server of this module passes the callbacks it defines" do
    body = start_link([:cerl.c_atom(:example), :cerl.c_nil()])

    callbacks =
      for {name, arity} <- [init: 1, handle_call: 3, handle_cast: 2, handle_info: 2] do
        vars = for index <- 1..arity, do: :cerl.c_var(index)
        {:cerl.c_fname(name, arity), :cerl.c_fun(vars, :cerl.c_atom(:ok))}
      end

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "gen_server",
                    "callbacks" => [
                      %{"name" => "init", "call" => %{"kind" => "local_call", "args" => [_]}},
                      %{"name" => "handle_call"},
                      %{"name" => "handle_cast"},
                      %{"name" => "handle_info"}
                    ]
                  }
                }
              }
            }, _} =
             translate(definitions([definition(:entry, body) | callbacks]), %{}, %{
               {GenServer, :start_link, 2} => :concurrent
             })
  end

  test "starting a server leaves out the callbacks the module does not define" do
    body = start_link([:cerl.c_atom(:example), :cerl.c_nil()])

    cast =
      {:cerl.c_fname(:handle_cast, 2),
       :cerl.c_fun([:cerl.c_var(1), :cerl.c_var(2)], :cerl.c_atom(:ok))}

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{"kind" => "gen_server", "callbacks" => [%{"name" => "handle_cast"}]}
                }
              }
            }, _} =
             translate(definitions([definition(:entry, body), cast]), %{}, %{
               {GenServer, :start_link, 2} => :concurrent
             })
  end

  test "starting a server requires a module known at compile time" do
    body = start_link([:cerl.c_var(0), :cerl.c_nil()])
    assert {:error, _, message} = translate(definitions([definition(:entry, body)]))
    assert message =~ "GenServer.start_link/2 expects a module known at compile time"

    body = start_link([:cerl.c_atom(:supervisor), :cerl.c_nil()])
    assert {:error, _, message} = translate(definitions([definition(:entry, body)]))
    assert message =~ "starting supervisor servers is not supported"
  end

  test "starting a gen_statem passes only modeled callbacks as direct calls" do
    body = gen_statem_start_link([:cerl.c_atom(:other), :cerl.c_var(0), :cerl.c_nil()])
    purity = %{{:other, :init, 1} => :pure, {:gen_statem, :start_link, 3} => :concurrent}

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :concurrent,
                translation: %{
                  "body" =>
                    %{
                      "kind" => "gen_statem",
                      "module" => %{"kind" => "atom", "value" => "other"},
                      "callbacks" => [
                        %{
                          "name" => "init",
                          "arity" => 1,
                          "vars" => [%{"kind" => "var", "name" => "lynx_callback_1"} = var],
                          "call" => %{
                            "kind" => "remote_call",
                            "module" => "Erlang.other",
                            "name" => "init",
                            "args" => [var],
                            "purity" => "pure"
                          }
                        },
                        %{"name" => "callback_mode", "arity" => 0, "vars" => []},
                        %{"name" => "handle_event", "arity" => 4, "vars" => [_, _, _, _]},
                        %{"name" => "terminate", "arity" => 3, "vars" => [_, _, _]}
                      ],
                      "argument" => %{"kind" => "var", "name" => 0},
                      "span" => []
                    } = node
                }
              }
            }, calls} = translate(definitions([definition(:entry, body)]), %{}, purity)

    refute Map.has_key?(node, "has_format_status")
    refute Map.has_key?(node, "options")
    assert {:gen_statem, :start_link, 3, []} in calls
    assert {:other, :init, 1, []} in calls

    refute Enum.any?(calls, fn {_, name, _, _} ->
             name in [:format_status, :code_change, :StateName]
           end)
  end

  test "starting a gen_statem of this module passes local callbacks and records format_status without translating it" do
    body = gen_statem_start_link([:cerl.c_atom(:example), :cerl.c_nil(), :cerl.c_nil()])

    callbacks = [
      {:cerl.c_fname(:callback_mode, 0), :cerl.c_fun([], :cerl.c_atom(:handle_event_function))},
      {:cerl.c_fname(:init, 1), :cerl.c_fun([:cerl.c_var(1)], :cerl.c_atom(:ignore))},
      {:cerl.c_fname(:format_status, 1),
       :cerl.c_fun([:cerl.c_var(1)], :cerl.c_primop(:cerl.c_atom(:unsupported), []))}
    ]

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :concurrent,
                translation: %{
                  "body" => %{
                    "kind" => "gen_statem",
                    "module" => %{"kind" => "atom", "value" => "example"},
                    "has_format_status" => true,
                    "callbacks" => [
                      %{
                        "name" => "init",
                        "arity" => 1,
                        "call" => %{"kind" => "local_call", "args" => [_]}
                      },
                      %{
                        "name" => "callback_mode",
                        "arity" => 0,
                        "call" => %{"kind" => "local_call", "args" => []}
                      }
                    ],
                    "argument" => %{"kind" => "nil"},
                    "span" => []
                  }
                }
              }
            } = functions, _} =
             translate(definitions([definition(:entry, body) | callbacks]), %{}, %{
               {:gen_statem, :start_link, 3} => :concurrent
             })

    refute Map.has_key?(functions, {:format_status, 1})
  end

  test "starting a gen_statem with format_status/2 sets has_format_status" do
    body = gen_statem_start_link([:cerl.c_atom(:other), :cerl.c_nil(), :cerl.c_nil()])

    purity = %{
      {:gen_statem, :start_link, 3} => :concurrent,
      {:other, {:exported, :format_status}, 2} => true
    }

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "gen_statem",
                    "has_format_status" => true,
                    "callbacks" => [
                      %{"name" => "init", "arity" => 1},
                      %{"name" => "callback_mode", "arity" => 0},
                      %{"name" => "handle_event", "arity" => 4},
                      %{"name" => "terminate", "arity" => 3}
                    ]
                  }
                }
              }
            }, _} = translate(definitions([definition(:entry, body)]), %{}, purity)
  end

  test "starting a gen_statem with non-empty or dynamic options includes options in evaluation order" do
    arg_call = :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(:make_arg), [])
    opts_call = :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(:make_opts), [])
    body = gen_statem_start_link([:cerl.c_atom(:other), arg_call, opts_call])

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :concurrent,
                translation: %{
                  "body" => %{
                    "kind" => "bind",
                    "vars" => [%{"kind" => "var", "name" => %{"generated" => 0}} = arg_var],
                    "computation" => %{"kind" => "remote_call", "name" => "make_arg"},
                    "body" => %{
                      "kind" => "bind",
                      "vars" => [%{"kind" => "var", "name" => %{"generated" => 1}} = opts_var],
                      "computation" => %{"kind" => "remote_call", "name" => "make_opts"},
                      "body" => %{
                        "kind" => "gen_statem",
                        "module" => %{"kind" => "atom", "value" => "other"},
                        "argument" => arg_var,
                        "options" => opts_var
                      }
                    }
                  }
                }
              }
            }, _} =
             translate(definitions([definition(:entry, body)]), %{}, %{
               {:gen_statem, :start_link, 3} => :concurrent
             })
  end

  test "starting a gen_statem requires a module known at compile time and forwards non-atom literals to runtime badarg" do
    body = gen_statem_start_link([:cerl.c_var(0), :cerl.c_nil(), :cerl.c_nil()])
    assert {:error, _, message} = translate(definitions([definition(:entry, body)]))
    assert message =~ "gen_statem:start_link/3 expects a module known at compile time"

    arg_call = :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(:make_arg), [])
    opts_call = :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(:make_opts), [])
    literal_bad = gen_statem_start_link([:cerl.c_int(123), arg_call, opts_call])

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :concurrent,
                translation: %{
                  "body" => %{
                    "kind" => "bind",
                    "vars" => [%{"kind" => "var", "name" => %{"generated" => 0}} = arg_var],
                    "computation" => %{"kind" => "remote_call", "name" => "make_arg"},
                    "body" => %{
                      "kind" => "bind",
                      "vars" => [%{"kind" => "var", "name" => %{"generated" => 1}} = opts_var],
                      "computation" => %{"kind" => "remote_call", "name" => "make_opts"},
                      "body" => %{
                        "kind" => "gen_statem",
                        "module" => %{"kind" => "integer", "value" => 123},
                        "callbacks" => [],
                        "argument" => arg_var,
                        "options" => opts_var
                      }
                    }
                  }
                }
              }
            }, _} =
             translate(definitions([definition(:entry, literal_bad)]), %{}, %{
               {:gen_statem, :start_link, 3} => :concurrent
             })

    bad_opts = gen_statem_start_link([:cerl.c_atom(:missing), :cerl.c_var(0), :cerl.c_atom(:bad)])

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :concurrent,
                translation: %{
                  "body" => %{
                    "kind" => "gen_statem",
                    "module" => %{"kind" => "atom", "value" => "missing"},
                    "callbacks" => [],
                    "argument" => %{"kind" => "var", "name" => 0},
                    "options" => %{"kind" => "atom", "value" => "bad"}
                  }
                }
              }
            }, calls} =
             translate(definitions([definition(:entry, bad_opts)]), %{}, %{
               {:gen_statem, :start_link, 3} => :concurrent
             })

    assert calls == [{:gen_statem, :start_link, 3, []}]
  end

  test "cutting off gen_statem:start_link/3 translates as a remote call without requiring a literal module or loading callbacks" do
    dynamic = gen_statem_start_link([:cerl.c_var(0), :cerl.c_nil(), :cerl.c_nil()])
    literal = gen_statem_start_link([:cerl.c_atom(:missing), :cerl.c_var(0), :cerl.c_nil()])

    for body <- [dynamic, literal] do
      assert {:ok,
              %{
                {:entry, 1} => %{
                  purity: :pure,
                  translation: %{
                    "body" => %{
                      "kind" => "remote_call",
                      "module" => "Erlang.gen_statem",
                      "name" => "start_link",
                      "args" => [_, _, _]
                    }
                  }
                }
              }, calls} =
               translate(definitions([definition(:entry, body)]), %{}, %{
                 {:gen_statem, {:cut, :start_link}, 3} => true,
                 {:gen_statem, :start_link, 3} => :pure
               })

      assert calls == [{:gen_statem, :start_link, 3, []}]
    end
  end

  test "server laws encode their servers, client roles and collector" do
    servers = [{:counter, :other, :cerl.c_var(:n)}]
    roles = [{:callers, :caller, :cerl.c_nil()}]

    assert {:ok,
            [
              %{
                "name" => %{"kind" => "atom", "value" => "counter"},
                "module" => %{"kind" => "atom", "value" => "other"},
                "callbacks" => [
                  %{
                    "name" => "init",
                    "arity" => 1,
                    "call" => %{
                      "kind" => "remote_call",
                      "module" => "Erlang.other",
                      "purity" => "pure"
                    }
                  }
                  | _
                ],
                "argument" => %{"kind" => "var", "name" => "n"}
              }
            ],
            [
              %{
                "name" => %{"kind" => "atom", "value" => "callers"},
                "callbacks" => [
                  %{"name" => "turn", "arity" => 1},
                  %{"name" => "init", "arity" => 2}
                ],
                "argument" => %{"kind" => "nil"}
              }
            ],
            %{
              "callbacks" => [
                %{"name" => "init", "arity" => 1, "call" => %{"module" => "Erlang.pending"}},
                %{"name" => "collect", "arity" => 2, "call" => %{"module" => "Erlang.pending"}}
              ],
              "argument" => %{"kind" => "var", "name" => "n"}
            }, _literals, _funs, calls} =
             :lynx_core_to_leanj.server_law(
               :example,
               servers,
               roles,
               {:pending, :cerl.c_var(:n)},
               %{},
               %{},
               {[],
                remote_callback(%{}, %{
                  {:other, :init, 1} => :pure,
                  {:pending, :init, 1} => :pure,
                  {:pending, :collect, 2} => :pure
                })}
             )

    assert {:caller, :turn, 1, []} in calls
  end

  test "server laws encode gen_statem and mixed gen_server + gen_statem servers without altering pure gen_server output" do
    # Pure gen_server (explicit 4-tuple) emits identical JSON with no behaviour key.
    assert {:ok, [pure_server], [], :none, false, _, _} =
             :lynx_core_to_leanj.server_law(
               :example,
               [{:counter, :other, :cerl.c_var(:n), :gen_server}],
               [],
               :none,
               %{},
               %{},
               {[], remote_callback(%{}, %{{:other, :init, 1} => :pure})}
             )

    assert %{
             "name" => %{"kind" => "atom", "value" => "counter"},
             "module" => %{"kind" => "atom", "value" => "other"},
             "callbacks" => [%{"name" => "init", "arity" => 1} | _],
             "argument" => %{"kind" => "var", "name" => "n"}
           } = pure_server

    refute Map.has_key?(pure_server, "behaviour")
    refute Map.has_key?(pure_server, "has_format_status")

    # Mixed gen_server + gen_statem (with and without format_status).
    servers = [
      {:ledger, :gs_mod, :cerl.c_int(0), :gen_server},
      {:gate, :sm_mod, :cerl.c_var(:n), :gen_statem},
      {:fmt, :fmt_mod, :cerl.c_nil(), :gen_statem}
    ]

    roles = [{:workers, :worker, :cerl.c_nil()}]

    purity = %{
      {:gs_mod, :init, 1} => :pure,
      {:sm_mod, :init, 1} => :pure,
      {:sm_mod, :callback_mode, 0} => :pure,
      {:sm_mod, :handle_event, 4} => :pure,
      {:fmt_mod, :init, 1} => :pure,
      {:fmt_mod, {:exported, :format_status}, 1} => true
    }

    assert {:ok, [ledger, gate, fmt], [_role], :none, false, _, calls} =
             :lynx_core_to_leanj.server_law(
               :example,
               servers,
               roles,
               :none,
               %{},
               %{},
               {[], remote_callback(%{}, purity)}
             )

    assert %{
             "name" => %{"kind" => "atom", "value" => "ledger"},
             "module" => %{"kind" => "atom", "value" => "gs_mod"}
           } = ledger

    refute Map.has_key?(ledger, "behaviour")
    refute Map.has_key?(ledger, "has_format_status")

    assert %{
             "name" => %{"kind" => "atom", "value" => "gate"},
             "module" => %{"kind" => "atom", "value" => "sm_mod"},
             "behaviour" => "gen_statem",
             "callbacks" => [
               %{"name" => "init", "arity" => 1, "vars" => [_]},
               %{"name" => "callback_mode", "arity" => 0, "vars" => []},
               %{"name" => "handle_event", "arity" => 4, "vars" => [_, _, _, _]},
               %{"name" => "terminate", "arity" => 3, "vars" => [_, _, _]}
             ],
             "argument" => %{"kind" => "var", "name" => "n"}
           } = gate

    refute Map.has_key?(gate, "has_format_status")

    assert %{
             "name" => %{"kind" => "atom", "value" => "fmt"},
             "module" => %{"kind" => "atom", "value" => "fmt_mod"},
             "behaviour" => "gen_statem",
             "has_format_status" => true
           } = fmt

    # format_status/1,2 bodies are never translated for gen_statem servers, only queried via {:exported, ...}.
    refute Enum.any?(calls, fn {mod, name, _, _} ->
             mod in [:sm_mod, :fmt_mod] and name in [:format_status, :code_change, :StateName]
           end)
  end

  test "passes captures explicitly through direct local recursion" do
    loop = :cerl.c_fname(:loop, 1)
    input = :cerl.c_var(:input)
    captured = :cerl.c_var(0)
    tail = :cerl.c_var(:tail)

    body =
      :cerl.c_case(input, [
        :cerl.c_clause([:cerl.c_nil()], captured),
        :cerl.c_clause(
          [:cerl.c_cons(:cerl.c_var(:head), tail)],
          :cerl.c_apply(loop, [tail])
        )
      ])

    local =
      :cerl.c_letrec(
        [{loop, :cerl.c_fun([input], body)}],
        :cerl.c_apply(loop, [:cerl.c_nil()])
      )

    assert {:ok,
            %{
              {:entry, 1} => %{
                purity: :pure,
                local_calls: [{:"-entry/1-loop/1-", 2}],
                translation: %{
                  "body" => %{
                    "kind" => "local_call",
                    "name" => "-entry/1-loop/1-",
                    "args" => [%{"kind" => "nil"}, %{"name" => 0}]
                  }
                }
              },
              {:"-entry/1-loop/1-", 2} => %{
                purity: :pure,
                local_calls: [],
                translation: %{
                  "params" => [%{"name" => "input"}, %{"name" => 0}],
                  "body" => %{
                    "cases" => [
                      _,
                      %{
                        "body" => %{
                          "kind" => "local_call",
                          "name" => "-entry/1-loop/1-",
                          "args" => [%{"name" => "tail"}, %{"name" => 0}]
                        }
                      }
                    ]
                  }
                }
              }
            }, []} = translate(definitions([definition(:entry, local)]))
  end

  test "escaping local functions preserve captures, generated arguments, and self identity" do
    loop = :cerl.c_fname(:loop, 1)
    input = :cerl.c_var(:input)
    captured = :cerl.c_var(0)
    call = :cerl.c_call(:cerl.c_atom(:external), :cerl.c_atom(:entry), [captured])

    body =
      :cerl.c_letrec(
        [
          {loop,
           :cerl.ann_c_fun(
             [{:id, {0, 0, :"-entry/1-fun-0-"}}],
             [input],
             :cerl.c_tuple([captured, input, loop])
           )}
        ],
        :cerl.c_case(call, [:cerl.c_clause([:cerl.c_var(:ignored)], loop)])
      )

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "body" => %{
                      "cases" => [
                        %{
                          "body" => %{
                            "values" => [
                              %{
                                "kind" => "function",
                                "module" => "example",
                                "name" => "-entry/1-fun-0-",
                                "arity" => 1,
                                "captures" => [%{"name" => 0}]
                              }
                            ]
                          }
                        }
                      ]
                    }
                  }
                }
              },
              {:"-entry/1-loop/1-", 2} => %{
                translation: %{
                  "body" => %{
                    "values" => [
                      %{
                        "kind" => "tuple",
                        "elements" => [
                          %{"name" => 0},
                          %{"name" => "input"},
                          %{
                            "kind" => "function",
                            "name" => "-entry/1-fun-0-",
                            "captures" => [%{"name" => 0}]
                          }
                        ]
                      }
                    ]
                  }
                }
              },
              {:"-entry/1-fun-0-", 2} => %{
                translation: %{
                  "params" => [%{"name" => 0}, %{"name" => %{"generated" => 1}}],
                  "body" => %{
                    "kind" => "local_call",
                    "name" => "-entry/1-loop/1-",
                    "args" => [%{"name" => %{"generated" => 1}}, %{"name" => 0}]
                  }
                }
              }
            }, [{:external, :entry, 1, []}]} = translate(definitions([definition(:entry, body)]))
  end

  test "resolves native segment endianness on the translating platform" do
    # Keep platform-dependent expectations here rather than in fixture snapshots.
    endian = Atom.to_string(:erlang.system_info(:endian))

    for {type, width} <- [{:integer, 13}, {:float, 64}],
        signed <- [:signed, :unsigned] do
      segment =
        :cerl.c_bitstr(
          :cerl.c_var(0),
          :cerl.c_int(width),
          :cerl.c_int(1),
          :cerl.c_atom(type),
          :cerl.abstract([signed, :native])
        )

      type = Atom.to_string(type)

      assert {:ok,
              %{
                {:entry, 1} => %{
                  translation: %{
                    "body" => %{
                      "kind" => "bitstring_constructor",
                      "segments" => [%{"type" => ^type, "endian" => ^endian}]
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, :cerl.c_binary([segment]))]))

      body =
        :cerl.c_case(:cerl.c_var(0), [
          :cerl.c_clause([:cerl.c_binary([segment])], :cerl.c_atom(true))
        ])

      assert {:ok,
              %{
                {:entry, 1} => %{
                  translation: %{
                    "body" => %{
                      "cases" => [
                        %{
                          "patterns" => [
                            %{
                              "kind" => "bitstring_pattern",
                              "segments" => [%{"type" => ^type, "endian" => ^endian}]
                            }
                          ]
                        }
                      ]
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, body)]))
    end
  end

  test "translates float segment sizes computed at runtime" do
    segment =
      :cerl.c_bitstr(
        :cerl.c_int(1),
        :cerl.c_var(0),
        :cerl.c_int(2),
        :cerl.c_atom(:float),
        :cerl.abstract([:unsigned, :big])
      )

    assert {:ok,
            %{
              {:entry, 1} => %{
                translation: %{
                  "body" => %{
                    "kind" => "bitstring_constructor",
                    "segments" => [
                      %{
                        "type" => "float",
                        "value" => %{"kind" => "integer", "value" => 1},
                        "size" => %{"kind" => "var", "name" => 0},
                        "unit" => 2
                      }
                    ]
                  }
                }
              }
            }, []} = translate(definitions([definition(:entry, :cerl.c_binary([segment]))]))
  end

  test "translates UTF construction with no size or unit and resolves native endianness" do
    for type <- [:utf8, :utf16, :utf32], endian <- [:big, :little, :native] do
      segment =
        :cerl.c_bitstr(
          :cerl.c_var(0),
          :cerl.c_atom(:undefined),
          :cerl.c_atom(:undefined),
          :cerl.c_atom(type),
          :cerl.abstract([:unsigned, endian])
        )

      type = Atom.to_string(type)

      endian =
        Atom.to_string(if endian == :native, do: :erlang.system_info(:endian), else: endian)

      assert {:ok,
              %{
                {:entry, 1} => %{
                  purity: :pure,
                  translation: %{
                    "body" => %{
                      "kind" => "bitstring_constructor",
                      "segments" => [translated]
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, :cerl.c_binary([segment]))]))

      assert %{"type" => ^type, "endian" => ^endian, "value" => %{"kind" => "var"}, "span" => _} =
               translated

      assert map_size(translated) == 4
    end
  end

  test "resolves native UTF pattern endianness on the translating platform" do
    endian = Atom.to_string(:erlang.system_info(:endian))

    for type <- [:utf8, :utf16, :utf32] do
      segment =
        :cerl.c_bitstr(
          :cerl.c_var(1),
          :cerl.c_atom(:undefined),
          :cerl.c_atom(:undefined),
          :cerl.c_atom(type),
          :cerl.abstract([:unsigned, :native])
        )

      body =
        :cerl.c_case(:cerl.c_var(0), [
          :cerl.c_clause([:cerl.c_binary([segment])], :cerl.c_atom(true))
        ])

      type = Atom.to_string(type)

      assert {:ok,
              %{
                {:entry, 1} => %{
                  translation: %{
                    "body" => %{
                      "cases" => [
                        %{
                          "patterns" => [
                            %{
                              "kind" => "bitstring_pattern",
                              "segments" => [%{"type" => ^type, "endian" => ^endian}]
                            }
                          ]
                        }
                      ]
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, body)]))
    end
  end

  test "folds native integer literals using the translating platform" do
    for {value, signed} <- [{0x123, :unsigned}, {-2, :signed}] do
      bytes = :binary.bin_to_list(<<value::native-size(12), 0::4>>)

      segment =
        :cerl.c_bitstr(
          :cerl.c_int(value),
          :cerl.c_int(12),
          :cerl.c_int(1),
          :cerl.c_atom(:integer),
          :cerl.abstract([:native, signed])
        )

      body =
        :cerl.c_case(:cerl.c_var(0), [
          :cerl.c_clause([:cerl.c_binary([segment])], :cerl.c_atom(true))
        ])

      assert {:ok,
              %{
                {:entry, 1} => %{
                  translation: %{
                    "body" => %{
                      "cases" => [
                        %{
                          "patterns" => [
                            %{"kind" => "bitstring", "bytes" => ^bytes, "last_bits" => 4}
                          ]
                        }
                      ]
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, body)]))
    end
  end

  test "keeps unrepresentable integer patterns and large literals as segment matches" do
    # The compiler removes impossible source clauses; exercise their Core forms directly.
    for {value, size, signed} <- [
          {256, 8, :unsigned},
          {-1, 8, :unsigned},
          {128, 8, :signed},
          {-129, 8, :signed},
          {1, 0, :unsigned},
          {0, 8192, :unsigned}
        ] do
      segment =
        :cerl.c_bitstr(
          :cerl.c_int(value),
          :cerl.c_int(size),
          :cerl.c_int(1),
          :cerl.c_atom(:integer),
          :cerl.abstract([signed, :big])
        )

      body =
        :cerl.c_case(:cerl.c_var(0), [
          :cerl.c_clause([:cerl.c_binary([segment])], :cerl.c_atom(true))
        ])

      assert {:ok,
              %{
                {:entry, 1} => %{
                  translation: %{
                    "body" => %{
                      "cases" => [
                        %{
                          "patterns" => [
                            %{
                              "kind" => "bitstring_pattern",
                              "segments" => [
                                %{
                                  "value" => %{"kind" => "integer", "value" => ^value},
                                  "size" => %{"kind" => "integer", "value" => ^size}
                                }
                              ]
                            }
                          ]
                        }
                      ]
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, body)]))
    end
  end

  test "allocates distinct generated message binders for timeout-only receives" do
    receive_after = fn action ->
      loop = :cerl.c_fname(:receive_loop, 0)
      expired = :cerl.c_var(:expired)

      wait =
        :cerl.c_let(
          [expired],
          :cerl.c_primop(:cerl.c_atom(:recv_wait_timeout), [:cerl.c_int(0)]),
          :cerl.c_case(expired, [
            :cerl.c_clause([:cerl.c_atom(true)], action),
            :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_apply(loop, []))
          ])
        )

      :cerl.c_letrec([{loop, :cerl.c_fun([], wait)}], :cerl.c_apply(loop, []))
    end

    body =
      :cerl.c_seq(
        receive_after.(:cerl.c_atom(:ok)),
        receive_after.(:cerl.c_atom(:done))
      )

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))
    assert functions[{:entry, 1}].purity == :concurrent

    assert %{
             "body" => %{
               "kind" => "bind",
               "computation" => %{
                 "kind" => "receive",
                 "message" => %{"name" => %{"generated" => 0}},
                 "cases" => []
               },
               "body" => %{
                 "kind" => "receive",
                 "message" => %{"name" => %{"generated" => 1}},
                 "cases" => []
               }
             }
           } = functions[{:entry, 1}].translation
  end

  test "translates receive clauses whose unused bodies the compiler dropped" do
    loop = :cerl.c_fname(:receive_loop, 0)
    available = :cerl.c_var(:available)
    message = :cerl.c_var(:message)
    expired = :cerl.c_var(:expired)
    remove = :cerl.c_primop(:cerl.c_atom(:remove_message), [])
    next = :cerl.c_seq(:cerl.c_primop(:cerl.c_atom(:recv_next), []), :cerl.c_apply(loop, []))

    scan =
      :cerl.c_case(message, [
        :cerl.c_clause([:cerl.c_tuple([:cerl.c_atom(:stop)])], remove),
        :cerl.c_clause([:cerl.c_var(:other)], next)
      ])

    wait =
      :cerl.c_let(
        [expired],
        :cerl.c_primop(:cerl.c_atom(:recv_wait_timeout), [:cerl.c_atom(:infinity)]),
        :cerl.c_case(expired, [
          :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_atom(:ok)),
          :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_apply(loop, []))
        ])
      )

    peek =
      :cerl.c_let(
        [available, message],
        :cerl.c_primop(:cerl.c_atom(:recv_peek_message), []),
        :cerl.c_case(available, [
          :cerl.c_clause([:cerl.c_atom(true)], scan),
          :cerl.c_clause([:cerl.c_atom(false)], wait)
        ])
      )

    receive = :cerl.c_letrec([{loop, :cerl.c_fun([], peek)}], :cerl.c_apply(loop, []))
    body = :cerl.c_seq(receive, :cerl.c_atom(:done))

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))

    assert %{
             "body" => %{
               "kind" => "bind",
               "computation" => %{
                 "kind" => "receive",
                 "cases" => [
                   %{
                     "pattern" => %{"kind" => "tuple"},
                     "body" => %{"kind" => "return", "values" => [%{"kind" => "atom"}]}
                   }
                 ]
               },
               "body" => %{"kind" => "return", "values" => [%{"value" => "done"}]}
             }
           } = functions[{:entry, 1}].translation
  end

  test "translates Core values into separate match expressions and patterns" do
    body =
      :cerl.c_case(:cerl.c_values([:cerl.c_var(0), :cerl.c_nil()]), [
        :cerl.c_clause([:cerl.c_tuple([:cerl.c_var(:X)]), :cerl.c_nil()], :cerl.c_var(:X))
      ])

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))

    assert %{
             "body" => %{
               "kind" => "match",
               "expressions" => [
                 %{"kind" => "var", "name" => 0},
                 %{"kind" => "nil"}
               ],
               "cases" => [
                 %{
                   "patterns" => [
                     %{"kind" => "tuple", "elements" => [%{"kind" => "var", "name" => "X"}]},
                     %{"kind" => "nil"}
                   ]
                 }
               ]
             }
           } = functions[{:entry, 1}].translation
  end

  test "names parameters after the variables every clause binds them to" do
    body =
      :cerl.c_case(:cerl.c_values([:cerl.c_var(0), :cerl.c_nil()]), [
        :cerl.c_clause([:cerl.c_var(:Acc), :cerl.c_nil()], :cerl.c_var(:Acc)),
        :cerl.c_clause([:cerl.c_var(2), :cerl.c_var(:Other)], :cerl.c_var(2))
      ])

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))

    assert %{
             "params" => [%{"name" => "Acc"}],
             "body" => %{
               "kind" => "match",
               "expressions" => [%{"kind" => "nil"}],
               "cases" => [
                 %{
                   "patterns" => [%{"kind" => "nil"}],
                   "body" => %{"values" => [%{"name" => "Acc"}]}
                 },
                 %{
                   "patterns" => [%{"kind" => "var", "name" => "Other"}],
                   "body" => %{"values" => [%{"name" => "Acc"}]}
                 }
               ]
             }
           } = functions[{:entry, 1}].translation
  end

  test "translates map construction" do
    key = :cerl.c_var(0)

    body =
      :cerl.c_map([
        :cerl.c_map_pair(key, :cerl.c_int(1)),
        :cerl.c_map_pair(key, :cerl.c_var(0))
      ])

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))
    assert functions[{:entry, 1}].purity == :pure

    assert %{
             "kind" => "return",
             "values" => [%{"kind" => "map", "entries" => [first, last]}]
           } = functions[{:entry, 1}].translation["body"]

    assert last["key"] == first["key"]
    assert last["value"] == %{"kind" => "var", "name" => 0, "span" => []}
    assert first["value"] == %{"kind" => "integer", "value" => 1, "span" => []}
  end

  test "translates literal maps with their keys in term order" do
    # Maps enumerate atom keys in the order the atoms were created.
    last = String.to_atom("lynx_literal_map_last")
    first = String.to_atom("lynx_literal_map_first")
    body = :cerl.abstract(%{last => 1, first => 2})

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))

    assert %{
             "kind" => "return",
             "values" => [
               %{
                 "kind" => "map",
                 "entries" => [
                   %{"key" => %{"value" => "lynx_literal_map_first"}},
                   %{"key" => %{"value" => "lynx_literal_map_last"}}
                 ]
               }
             ]
           } = functions[{:entry, 1}].translation["body"]
  end

  test "lowers mixed map updates to calls and fresh binds with dependencies" do
    base = :cerl.c_var(0)
    key = :cerl.c_atom(:a)
    assoc = :cerl.ann_c_map_pair([10], :cerl.c_atom(:assoc), key, :cerl.c_int(1))
    exact = :cerl.ann_c_map_pair([11], :cerl.c_atom(:exact), key, :cerl.c_int(2))
    update = :cerl.c_map(base, [assoc, exact, assoc])
    # A surrounding match also allocates a generated variable.
    body = :cerl.c_case(update, [:cerl.c_clause([:cerl.c_var(:result)], :cerl.c_var(:result))])

    assert {:ok, functions, calls} = translate(definitions([definition(:entry, body)]))
    assert functions[{:entry, 1}].purity == :pure
    assert calls == [{:maps, :put, 3, [10]}, {:maps, :update, 3, [11]}, {:maps, :put, 3, [10]}]
    outer = functions[{:entry, 1}].translation["body"]
    first = outer["computation"]
    second = first["body"]
    assert first["kind"] == "bind"
    assert first["computation"]["module"] == "Erlang.maps"
    assert first["computation"]["name"] == "put"

    assert first["computation"]["args"] |> List.last() == %{
             "kind" => "var",
             "name" => 0,
             "span" => []
           }

    assert second["computation"]["name"] == "update"
    assert List.last(second["computation"]["args"]) == hd(first["vars"])
    assert second["body"]["name"] == "put"
    assert List.last(second["body"]["args"]) == hd(second["vars"])

    assert Enum.map(first["vars"] ++ second["vars"] ++ outer["vars"], & &1["name"]) ==
             [%{"generated" => 0}, %{"generated" => 1}, %{"generated" => 2}]

    assert {:ok, impure, _} =
             translate(definitions([definition(:entry, update)]), %{}, %{
               {:maps, :update, 3} => :sequential
             })

    assert impure[{:entry, 1}].purity == :sequential
  end

  test "lowers exact updates even with an empty literal base" do
    pair = :cerl.c_map_pair_exact(:cerl.c_atom(:a), :cerl.c_int(1))
    body = :cerl.c_map(:cerl.abstract(%{}), [pair])

    assert {:ok, functions, [{:maps, :update, 3, []}]} =
             translate(definitions([definition(:entry, body)]))

    call = functions[{:entry, 1}].translation["body"]
    assert call["kind"] == "remote_call"
    assert call["name"] == "update"
    assert List.last(call["args"]) == %{"kind" => "map", "entries" => [], "span" => []}
  end

  test "map pattern keys remain values while nested values remain patterns" do
    literal_key = :cerl.abstract(%{a: 1})

    nested =
      :cerl.c_map_pattern([
        :cerl.c_map_pair_exact(:cerl.c_atom(:b), :cerl.c_var(:value))
      ])

    pat = :cerl.c_map_pattern([:cerl.c_map_pair_exact(literal_key, nested)])

    body =
      :cerl.c_case(:cerl.c_var(0), [
        :cerl.c_clause([pat], :cerl.c_var(:value)),
        :cerl.c_clause([:cerl.c_var(:other)], :cerl.c_atom(:fallback))
      ])

    assert {:ok, functions, []} =
             translate(definitions([definition(:entry, body)]))

    assert %{
             "kind" => "match",
             "cases" => [
               %{
                 "patterns" => [
                   %{
                     "kind" => "map",
                     "entries" => [
                       %{
                         "key" => %{
                           "kind" => "map",
                           "entries" => [
                             %{
                               "key" => %{"kind" => "atom", "value" => "a"},
                               "value" => %{"kind" => "integer", "value" => 1}
                             }
                           ]
                         },
                         "value" => %{
                           "kind" => "map",
                           "entries" => [
                             %{
                               "key" => %{"kind" => "atom", "value" => "b"},
                               "value" => %{"kind" => "var", "name" => "value"}
                             }
                           ]
                         }
                       }
                     ]
                   }
                 ]
               },
               _fallback
             ]
           } = functions[{:entry, 1}].translation["body"]
  end

  test "preserves compiler fallthrough labels and their jump sites" do
    label = :cerl.c_fname(:label, 0)
    fallback = :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(:fallback), [])

    guarded =
      :cerl.c_case(:cerl.c_var(0), [
        :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_atom(:matched)),
        :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_apply(label, [])),
        :cerl.c_clause([:cerl.c_var(:other)], :cerl.c_apply(label, []))
      ])

    body = :cerl.ann_c_letrec([:letrec_goto], [{label, :cerl.c_fun([], fallback)}], guarded)

    assert {:ok, functions, [{:other, :fallback, 0, []}]} =
             translate(definitions([definition(:entry, body)]))

    assert %{
             "kind" => "label",
             "label" => "label",
             "continuation" => %{
               "kind" => "remote_call",
               "module" => "Erlang.other",
               "name" => "fallback",
               "args" => []
             },
             "body" => %{
               "kind" => "match",
               "cases" => [
                 %{
                   "body" => %{
                     "kind" => "return",
                     "values" => [%{"kind" => "atom", "value" => "matched"}]
                   }
                 },
                 %{"body" => %{"kind" => "jump", "label" => "label"}},
                 %{"body" => %{"kind" => "jump", "label" => "label"}}
               ]
             }
           } = functions[{:entry, 1}].translation["body"]
  end

  test "preserves nested compiler labels with immediate jumps" do
    outer = :cerl.c_fname(:outer, 0)
    inner = :cerl.c_fname(:inner, 0)

    nested =
      :cerl.ann_c_letrec(
        [:letrec_goto],
        [{inner, :cerl.c_fun([], :cerl.c_apply(outer, []))}],
        :cerl.c_apply(inner, [])
      )

    body =
      :cerl.ann_c_letrec(
        [:letrec_goto],
        [{outer, :cerl.c_fun([], :cerl.c_atom(:fallback))}],
        nested
      )

    assert {:ok, functions, []} = translate(definitions([definition(:entry, body)]))

    assert %{
             local_calls: [],
             translation: %{
               "body" => %{
                 "kind" => "label",
                 "label" => "outer",
                 "continuation" => %{
                   "kind" => "return",
                   "values" => [%{"kind" => "atom", "value" => "fallback"}]
                 },
                 "body" => %{
                   "kind" => "label",
                   "label" => "inner",
                   "continuation" => %{"kind" => "jump", "label" => "outer"},
                   "body" => %{"kind" => "jump", "label" => "inner"}
                 }
               }
             }
           } = functions[{:entry, 1}]
  end

  test "translates zero and multiple Core try values" do
    x = :cerl.c_var(:x)
    a = :cerl.c_var(:a)
    b = :cerl.c_var(:b)
    evars = Enum.map([:class, :reason, :trace], &:cerl.c_var/1)
    empty = :cerl.c_var({:empty, 0})
    pair = :cerl.c_var({:pair, 1})
    bound = :cerl.c_var({:bound, 1})
    empty_bound = :cerl.c_var({:empty_bound, 0})
    matched = :cerl.c_var({:matched, 1})
    returned = :cerl.c_values([x, :cerl.c_atom(:second)])

    protected =
      :cerl.c_try(
        returned,
        [a, b],
        :cerl.c_values([b, a]),
        evars,
        :cerl.c_values([:cerl.c_atom(:caught), :cerl.c_atom(:caught)])
      )

    core =
      :cerl.c_module(:cerl.c_atom(:core_try), [empty, pair, bound, empty_bound, matched], [], [
        {empty,
         :cerl.c_fun(
           [],
           :cerl.c_try(
             :cerl.c_values([]),
             [],
             :cerl.c_atom(:empty),
             Enum.take(evars, 2),
             :cerl.c_atom(:caught)
           )
         )},
        {pair,
         :cerl.c_fun(
           [x],
           :cerl.c_try(returned, [a, b], :cerl.c_tuple([b, a]), evars, :cerl.c_atom(:caught))
         )},
        {bound, :cerl.c_fun([x], :cerl.c_let([a, b], protected, :cerl.c_tuple([a, b])))},
        {empty_bound, :cerl.c_fun([], :cerl.c_let([], :cerl.c_values([]), :cerl.c_atom(:empty)))},
        {matched,
         :cerl.c_fun(
           [x],
           :cerl.c_case(protected, [
             :cerl.c_clause([a, b], :cerl.c_tuple([a, b]))
           ])
         )}
      ])

    roots = [{:empty, 0}, {:pair, 1}, {:bound, 1}, {:empty_bound, 0}, {:matched, 1}]
    callback = fn _, _, _, _, _, _ -> flunk("unexpected remote call") end

    assert {:ok, functions, %{}, %{}, []} =
             core_translate(:core_try, :lynx_core_to_leanj.to_definitions(core), roots, callback)

    by_name =
      Map.new(functions, fn {{name, _}, function} ->
        {Atom.to_string(name), function.translation}
      end)

    assert %{
             "kind" => "try",
             "vars" => [],
             "computation" => %{"kind" => "return", "values" => []},
             "exception_vars" => [_, _]
           } = by_name["empty"]["body"]

    assert %{
             "kind" => "try",
             "vars" => [_, _],
             "computation" => %{"kind" => "return", "values" => [_, _]},
             "exception_vars" => [_, _, _]
           } = by_name["pair"]["body"]

    assert %{
             "kind" => "bind",
             "vars" => [],
             "computation" => %{"kind" => "return", "values" => []}
           } = by_name["empty_bound"]["body"]

    assert %{
             "kind" => "bind",
             "vars" => [_, _],
             "computation" => %{
               "kind" => "try",
               "computation" => %{"kind" => "return", "values" => [_, _]}
             }
           } = by_name["bound"]["body"]

    assert %{
             "kind" => "bind",
             "vars" => [left, right],
             "body" => %{"kind" => "match", "expressions" => [left, right]}
           } = by_name["matched"]["body"]
  end

  test "recursively translates reachable callees and keeps each function's calls separate" do
    body =
      :cerl.c_let(
        [:cerl.c_var(:Y)],
        call(:odd),
        :cerl.c_case(:cerl.c_var(:Y), [
          :cerl.c_clause([:cerl.c_nil()], call(:helper)),
          :cerl.c_clause([:cerl.c_var(:Other)], call(:even))
        ])
      )

    definitions =
      definitions([
        definition(:entry, body),
        definition(:odd, call(:even)),
        definition(:even, call(:odd)),
        definition(:helper, call(:helper)),
        definition(:unused, unsupported_call())
      ])

    assert {:ok, functions, []} = translate(definitions)

    assert Enum.sort(Map.keys(functions)) == [{:entry, 1}, {:even, 1}, {:helper, 1}, {:odd, 1}]
    assert Enum.sort(functions[{:entry, 1}].local_calls) == [{:even, 1}, {:helper, 1}, {:odd, 1}]

    assert %{
             {:odd, 1} => %{local_calls: [{:even, 1}]},
             {:even, 1} => %{local_calls: [{:odd, 1}]},
             {:helper, 1} => %{local_calls: []}
           } = functions

    for {{name, 1}, %{translation: translation}} <- functions do
      expected = Atom.to_string(name)
      assert %{"kind" => "def", "name" => ^expected} = translation
    end
  end

  test "lowers a case input computation to a bind followed by a match" do
    input = :cerl.c_call(:cerl.c_atom(:other), :cerl.c_atom(:entry), [:cerl.c_var(0)])

    body =
      :cerl.c_case(input, [
        :cerl.c_clause([:cerl.c_atom(true)], :cerl.c_var(0)),
        :cerl.c_clause([:cerl.c_var(:Other)], :cerl.c_atom(false))
      ])

    defs = definitions([definition(:entry, body)])

    assert {:ok, functions, [{:other, :entry, 1, []}]} =
             translate(defs, %{}, %{{:other, :entry, 1} => :sequential})

    assert %{purity: :sequential, local_calls: [], translation: translation} =
             functions[{:entry, 1}]

    assert %{
             "body" => %{
               "kind" => "bind",
               "vars" => [%{"kind" => "var", "name" => name}],
               "computation" => %{"kind" => "remote_call", "name" => "entry"},
               "body" => %{
                 "kind" => "match",
                 "expressions" => [%{"kind" => "var", "name" => name}],
                 "cases" => [_, _]
               }
             }
           } = translation

    assert name == %{"generated" => 0}
  end

  test "Elixir's strict and/or raise badbool" do
    body =
      :cerl.c_case(call(:left), [
        :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_atom(false)),
        :cerl.c_clause([:cerl.c_atom(true)], call(:right)),
        :cerl.c_clause(
          [:cerl.c_var(:X)],
          :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:error), [
            :cerl.c_tuple([:cerl.c_atom(:badbool), :cerl.c_atom(:and), :cerl.c_var(:X)])
          ])
        )
      ])

    defs =
      definitions([
        definition(:entry, body),
        definition(:left, :cerl.c_atom(true)),
        definition(:right, :cerl.c_atom(true))
      ])

    assert {:ok, %{{:entry, 1} => %{translation: %{"body" => translated}}}, _} = translate(defs)

    assert %{
             "kind" => "andalso",
             "badbool" => true,
             "left" => %{"kind" => "local_call"},
             "right" => %{"kind" => "local_call"}
           } = translated
  end

  test "Elixir's and/or nest to the left, collapsing only Boolean left operands" do
    erlang = fn name, args -> :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(name), args) end
    var = :cerl.c_var(:Left)

    # (is_integer(x) and Right) and x < 5, with a compiler-checked inner case
    outer = fn inner_right ->
      left =
        :cerl.c_case(erlang.(:is_integer, [:cerl.c_var(0)]), [
          :cerl.ann_c_clause([:compiler_generated], [:cerl.c_atom(false)], :cerl.c_atom(false)),
          :cerl.c_clause([:cerl.c_atom(true)], inner_right)
        ])

      case_on_left =
        :cerl.c_case(var, [
          :cerl.c_clause([:cerl.c_atom(false)], :cerl.c_atom(false)),
          :cerl.c_clause([:cerl.c_atom(true)], erlang.(:<, [:cerl.c_var(0), :cerl.c_int(5)])),
          :cerl.c_clause(
            [:cerl.c_var(:Other)],
            :cerl.c_primop(:cerl.c_atom(:match_fail), [
              :cerl.c_tuple([:cerl.c_atom(:case_clause), :cerl.c_var(:Other)])
            ])
          )
        ])

      result = :cerl.c_var(:Result)

      {:cerl.c_let([var], left, case_on_left),
       :cerl.c_let([var], left, :cerl.c_let([result], case_on_left, result))}
    end

    translate_body = fn body ->
      defs = definitions([definition(:entry, body), definition(:check, :cerl.c_atom(true))])
      {:ok, %{{:entry, 1} => %{translation: %{"body" => translated}}}, _} = translate(defs)
      translated
    end

    # A Boolean inner chain cannot reach case_clause, so it becomes the left operand.
    zero = :cerl.c_var(:Zero)

    {direct, bound} =
      outer.(:cerl.c_let([zero], :cerl.c_int(0), erlang.(:>=, [:cerl.c_var(0), zero])))

    assert %{
             "kind" => "andalso",
             "left" => %{
               "kind" => "andalso",
               "left" => %{"kind" => "remote_call", "name" => "is_integer"},
               "right" => %{
                 "kind" => "bind",
                 "body" => %{"kind" => "remote_call", "name" => ">="}
               }
             },
             "right" => %{"kind" => "remote_call", "name" => "<"}
           } = translated = translate_body.(direct)

    refute Map.has_key?(translated, "badbool")
    assert %{"kind" => "bind", "computation" => ^translated} = translate_body.(bound)

    # Otherwise the inner chain may return any value and the case stays.
    {direct, _} = outer.(call(:check))
    assert %{"kind" => "bind", "body" => %{"kind" => "match"}} = translate_body.(direct)
  end

  test "threads the remote callback context through local functions and reuses translations" do
    remote = fn module ->
      :cerl.c_call(:cerl.c_atom(module), :cerl.c_atom(:entry), [:cerl.c_var(0)])
    end

    definitions =
      definitions([
        definition(:entry, :cerl.c_let([:cerl.c_var(:Y)], call(:first), call(:second))),
        definition(:first, remote.(:one)),
        definition(:second, remote.(:two))
      ])

    assert {:ok, functions, calls} = translate(definitions)

    assert calls == [{:two, :entry, 1, []}, {:one, :entry, 1, []}]
    assert Enum.sort(functions[{:entry, 1}].local_calls) == [{:first, 1}, {:second, 1}]

    assert %{
             {:first, 1} => %{local_calls: []},
             {:second, 1} => %{local_calls: []}
           } = functions

    assert {:ok, ^functions, []} = translate(definitions, functions)
  end

  test "translates qualified calls to the current module as local calls" do
    qualified = :cerl.c_call(:cerl.c_atom(:example), :cerl.c_atom(:helper), [:cerl.c_var(0)])
    definitions = definitions([definition(:entry, qualified), definition(:helper, qualified)])

    assert {:ok, functions, []} = translate(definitions)

    assert Enum.sort(Map.keys(functions)) == [{:entry, 1}, {:helper, 1}]

    assert %{
             {:entry, 1} => %{local_calls: [{:helper, 1}]},
             {:helper, 1} => %{local_calls: []}
           } = functions

    for name <- [:entry, :helper] do
      assert %{"body" => %{"kind" => "local_call", "name" => "helper"}} =
               functions[{name, 1}].translation
    end
  end

  test "passes raw file and position annotations to remote calls" do
    body =
      :cerl.ann_c_call(
        [{:file, ~c"foo"}, {7, 3}],
        :cerl.c_atom(:other),
        :cerl.c_atom(:entry),
        [:cerl.c_var(0)]
      )

    assert {:ok, _, [{:other, :entry, 1, [{:file, ~c"foo"}, {7, 3}]}]} =
             translate(definitions([definition(:entry, body)]))
  end

  test "qualifies remote modules and preserves raw function names" do
    for {module, expected} <- [
          {:other, "Erlang.other"},
          {Foo.Bar, "Elixir.Foo.Bar"}
        ] do
      body = :cerl.c_call(:cerl.c_atom(module), :cerl.c_atom(:entry), [:cerl.c_var(0)])

      assert {:ok, functions, [{^module, :entry, 1, []}]} =
               translate(definitions([definition(:entry, body)]))

      assert %{"body" => %{"kind" => "remote_call", "module" => ^expected, "name" => "entry"}} =
               functions[{:entry, 1}].translation
    end
  end

  test "translates the send operator as erlang:send/2" do
    body =
      :cerl.ann_c_call([7], :cerl.c_atom(:erlang), :cerl.c_atom(:!), [
        :cerl.c_var(0),
        :cerl.c_atom(:ping)
      ])

    assert {:ok, functions, [{:erlang, :send, 2, [7]}]} =
             translate(definitions([definition(:entry, body)]))

    assert %{"body" => %{"kind" => "remote_call", "module" => "Erlang.erlang", "name" => "send"}} =
             functions[{:entry, 1}].translation
  end

  test "accumulates remote impurity without leaking it between functions" do
    remote = fn module ->
      :cerl.c_call(:cerl.c_atom(module), :cerl.c_atom(:entry), [:cerl.c_var(0)])
    end

    defs =
      definitions([
        definition(:entry, :cerl.c_let([:cerl.c_var(:Y)], remote.(:impure), call(:helper))),
        definition(:helper, remote.(:pure))
      ])

    assert {:ok, functions, calls} = translate(defs, %{}, %{{:impure, :entry, 1} => :sequential})

    assert %{
             {:entry, 1} => %{purity: :sequential},
             {:helper, 1} => %{purity: :pure}
           } = functions

    assert calls == [{:pure, :entry, 1, []}, {:impure, :entry, 1, []}]
  end

  test "records calls to function values apart from purity" do
    fun_call = :cerl.c_apply(:cerl.c_var(0), [:cerl.c_int(1)])

    remote = fn module ->
      :cerl.c_call(:cerl.c_atom(module), :cerl.c_atom(:entry), [:cerl.c_var(0)])
    end

    purities = %{{:impure, :entry, 1} => :sequential, {:applies, :entry, 1} => {:pure, true}}

    for {body, purity} <- [
          {fun_call, :pure},
          {:cerl.c_let([:cerl.c_var(:Y)], remote.(:impure), fun_call), :sequential}
        ] do
      assert {:ok, %{{:entry, 1} => %{purity: ^purity, dispatches: true}}, _} =
               translate(definitions([definition(:entry, body)]), %{}, purities)
    end

    # Calls to remote callees that call function values record it.
    assert {:ok, functions, _} =
             translate(definitions([definition(:entry, remote.(:applies))]), %{}, purities)

    assert %{
             purity: :pure,
             dispatches: true,
             translation: %{
               "body" => %{"kind" => "remote_call", "purity" => "pure", "dispatches" => true}
             }
           } = functions[{:entry, 1}]

    assert {:ok, functions, _} =
             translate(definitions([definition(:entry, remote.(:impure))]), %{}, purities)

    assert %{dispatches: false, translation: %{"body" => body}} = functions[{:entry, 1}]
    refute Map.has_key?(body, "dispatches")
  end

  describe "to_definition" do
    test "extracts ordinary functions and ignores unrelated attributes" do
      defs = [definition(:entry, :cerl.c_atom(true))]
      [{_, fun}] = defs
      core = core([attribute(:other, [:value], [2])], defs)
      assert %{{:entry, 1} => {:function, ^fun}} = :lynx_core_to_leanj.to_definitions(core)
    end

    test "ignores law and proof attributes" do
      defs = [definition(:expected, :cerl.c_atom(true))]
      [{_, fun}] = defs

      core =
        core(
          [
            attribute(:law, [%{name: {:entry, [:x]}, ensures: :expected}], [10]),
            attribute(:proof, ["rfl"], [11])
          ],
          defs
        )

      assert %{{:expected, 1} => {:function, fun}} == :lynx_core_to_leanj.to_definitions(core)
    end
  end

  describe "protocols" do
    test "protocol functions call the implementation impl_for!/1 selects" do
      assert %{{:size, 1} => %{translation: %{"params" => [param], "body" => body}}} =
               translate_protocol(Lynx.Support.Size, [{:size, 1}])

      assert %{
               "kind" => "bind",
               "vars" => [impl],
               "computation" => %{
                 "kind" => "local_call",
                 "name" => "impl_for!",
                 "args" => [^param]
               },
               "body" => %{
                 "kind" => "match",
                 "expressions" => [impl],
                 "cases" => [
                   integer,
                   list,
                   point,
                   map,
                   %{
                     "patterns" => [other],
                     "body" => %{
                       "kind" => "raise",
                       "reason" => %{
                         "kind" => "tuple",
                         "elements" => [%{"kind" => "atom", "value" => "case_clause"}, other]
                       }
                     }
                   }
                 ]
               }
             } = body

      for {clause, impl} <- [
            {integer, "Elixir.Lynx.Support.Size.Integer"},
            {list, "Elixir.Lynx.Support.Size.List"},
            {point, "Elixir.Lynx.Support.Size.Lynx.Support.Point"},
            {map, "Elixir.Lynx.Support.Size.Map"}
          ] do
        assert %{
                 "patterns" => [%{"kind" => "atom", "value" => ^impl}],
                 "body" => %{
                   "kind" => "remote_call",
                   "module" => ^impl,
                   "name" => "size",
                   "args" => [^param]
                 }
               } = clause
      end
    end

    test "impl_for/1 matches built-in constructors and structs among maps" do
      assert %{{:impl_for, 1} => %{translation: %{"params" => [param], "body" => body}}} =
               translate_protocol(Lynx.Support.Size, [{:impl_for, 1}])

      assert %{
               "kind" => "match",
               "expressions" => [^param],
               "cases" => [
                 %{"patterns" => [%{"kind" => "nil"}], "body" => empty},
                 %{"patterns" => [%{"kind" => "cons"}], "body" => list},
                 %{
                   "guard" => %{"kind" => "remote_call", "name" => "is_map", "args" => [^param]},
                   "body" => %{
                     "kind" => "match",
                     "expressions" => [^param],
                     "cases" => [
                       %{
                         "patterns" => [
                           %{
                             "kind" => "map",
                             "entries" => [
                               %{
                                 "key" => %{"kind" => "atom", "value" => "__struct__"},
                                 "value" => %{
                                   "kind" => "atom",
                                   "value" => "Elixir.Lynx.Support.Point"
                                 }
                               }
                             ]
                           }
                         ],
                         "body" => point
                       },
                       %{
                         "patterns" => [
                           %{
                             "kind" => "map",
                             "entries" => [
                               %{
                                 "key" => %{"kind" => "atom", "value" => "__struct__"},
                                 "value" => struct
                               }
                             ]
                           }
                         ],
                         "guard" => %{
                           "kind" => "remote_call",
                           "name" => "is_atom",
                           "args" => [struct]
                         },
                         "body" => other_struct
                       },
                       %{"patterns" => [%{"kind" => "var"}], "body" => map}
                     ]
                   }
                 },
                 %{
                   "guard" => %{
                     "kind" => "remote_call",
                     "name" => "is_integer",
                     "args" => [^param]
                   },
                   "body" => integer
                 },
                 %{"patterns" => [%{"kind" => "var"}], "body" => other}
               ]
             } = body

      for {body, impl} <- [
            {empty, "Elixir.Lynx.Support.Size.List"},
            {list, "Elixir.Lynx.Support.Size.List"},
            {point, "Elixir.Lynx.Support.Size.Lynx.Support.Point"},
            {other_struct, "nil"},
            {map, "Elixir.Lynx.Support.Size.Map"},
            {integer, "Elixir.Lynx.Support.Size.Integer"},
            {other, "nil"}
          ] do
        assert %{"kind" => "return", "values" => [%{"kind" => "atom", "value" => ^impl}]} = body
      end
    end

    test "impl_for!/1 raises Protocol.UndefinedError without an implementation" do
      assert %{{:impl_for!, 1} => %{translation: %{"params" => [param], "body" => body}}} =
               translate_protocol(Lynx.Support.Size, [{:impl_for!, 1}])

      assert %{
               "kind" => "bind",
               "vars" => [impl],
               "computation" => %{
                 "kind" => "local_call",
                 "name" => "impl_for",
                 "args" => [^param]
               },
               "body" => %{
                 "kind" => "match",
                 "expressions" => [impl],
                 "cases" => [
                   %{
                     "patterns" => [%{"kind" => "atom", "value" => "nil"}],
                     "body" => %{"kind" => "raise", "class" => "error", "reason" => error}
                   },
                   %{"patterns" => [found], "body" => %{"kind" => "return", "values" => [found]}}
                 ]
               }
             } = body

      assert %{
               "kind" => "map",
               "entries" => [
                 %{
                   "key" => %{"kind" => "atom", "value" => "__struct__"},
                   "value" => %{"kind" => "atom", "value" => "Elixir.Protocol.UndefinedError"}
                 },
                 %{
                   "key" => %{"kind" => "atom", "value" => "__exception__"},
                   "value" => %{"kind" => "atom", "value" => "true"}
                 },
                 %{
                   "key" => %{"kind" => "atom", "value" => "protocol"},
                   "value" => %{"kind" => "atom", "value" => "Elixir.Lynx.Support.Size"}
                 },
                 %{"key" => %{"kind" => "atom", "value" => "value"}, "value" => ^param},
                 %{
                   "key" => %{"kind" => "atom", "value" => "description"},
                   "value" => %{"kind" => "bitstring", "bytes" => [], "last_bits" => 0}
                 }
               ]
             } = error
    end

    test "falls back to the implementation for Any" do
      assert %{
               {:impl_for!, 1} => %{
                 translation: %{
                   "params" => [param],
                   "body" => %{"kind" => "local_call", "name" => "impl_for", "args" => [param]}
                 }
               },
               {:impl_for, 1} => %{
                 translation: %{"body" => %{"kind" => "match", "cases" => cases}}
               }
             } = translate_protocol(Lynx.Support.Describe, [{:impl_for!, 1}])

      assert [
               %{"guard" => %{"name" => "is_atom"}},
               %{
                 "guard" => %{"name" => "is_map"},
                 "body" => %{"cases" => [_tagged, %{"body" => other_struct}, %{"body" => map}]}
               },
               %{"patterns" => [%{"kind" => "var"}], "body" => other}
             ] = cases

      for body <- [other_struct, map, other] do
        assert %{
                 "kind" => "return",
                 "values" => [%{"kind" => "atom", "value" => "Elixir.Lynx.Support.Describe.Any"}]
               } = body
      end
    end

    test "keeps other protocol definitions" do
      definitions = protocol_definitions(:code.which(Lynx.Support.Size))

      assert %{{:__protocol__, 1} => {:function, _}, {:behaviour_info, 1} => {:function, _}} =
               definitions
    end

    test "rejects protocols that are not consolidated" do
      beam = Path.join(:code.lib_dir(:lynx), "ebin/Elixir.Lynx.Support.Size.beam")

      assert {:error, _anno,
              "cannot translate protocol Elixir.Lynx.Support.Size because it is not consolidated"} =
               protocol_definitions(String.to_charlist(beam))
    end

    test "implementations calling their protocol dispatch through local copies" do
      depth = beam_core(:code.which(Lynx.Support.Depth.List))

      assert :lynx_core_to_leanj.called_protocol(depth) ==
               {Lynx.Support.Depth, [{:depth, 1}]}

      assert :lynx_core_to_leanj.called_protocol(beam_core(:code.which(Lynx.Support.Size.List))) ==
               nil

      definitions = :lynx_core_to_leanj.to_definitions(depth)
      dispatch = {Lynx.Support.Depth, protocol_definitions(:code.which(Lynx.Support.Depth)), []}

      callback = fn calls, module, function, arity, _, funs ->
        if module == Lynx.Support.Depth.List,
          do: :local,
          else: {{:pure, false}, funs, [{module, function, arity} | calls]}
      end

      assert {:ok, functions, _, _, calls} =
               core_translate(
                 Lynx.Support.Depth.List,
                 definitions,
                 [{:depth, 1}],
                 callback,
                 %{},
                 [],
                 dispatch
               )

      assert Enum.sort(Map.keys(functions)) == [
               {:"Lynx.Support.Depth.depth", 1},
               {:"Lynx.Support.Depth.impl_for", 1},
               {:"Lynx.Support.Depth.impl_for!", 1},
               {:depth, 1}
             ]

      assert Enum.uniq(for {module, _, _} <- calls, do: module) -- [:erlang] ==
               [Lynx.Support.Depth.Integer]

      assert %{
               "body" => %{
                 "kind" => "bind",
                 "computation" => %{
                   "kind" => "local_call",
                   "name" => "Lynx.Support.Depth.impl_for!"
                 },
                 "body" => %{
                   "kind" => "match",
                   "cases" => [
                     %{
                       "patterns" => [%{"value" => "Elixir.Lynx.Support.Depth.Integer"}],
                       "body" => %{
                         "kind" => "remote_call",
                         "module" => "Elixir.Lynx.Support.Depth.Integer",
                         "name" => "depth"
                       }
                     },
                     %{
                       "patterns" => [%{"value" => "Elixir.Lynx.Support.Depth.List"}],
                       "body" => %{"kind" => "local_call", "name" => "depth"}
                     },
                     %{"body" => %{"kind" => "raise"}}
                   ]
                 }
               }
             } = functions[{:"Lynx.Support.Depth.depth", 1}].translation
    end

    test "implementations call cut off functions of their protocol" do
      depth = beam_core(:code.which(Lynx.Support.Depth.List))
      definitions = :lynx_core_to_leanj.to_definitions(depth)

      dispatch =
        {Lynx.Support.Depth, protocol_definitions(:code.which(Lynx.Support.Depth)),
         [{:impl_for!, 1}]}

      callback = fn calls, module, function, arity, _, funs ->
        if module == Lynx.Support.Depth.List,
          do: :local,
          else: {{:pure, false}, funs, [{module, function, arity} | calls]}
      end

      assert {:ok, functions, _, _, calls} =
               core_translate(
                 Lynx.Support.Depth.List,
                 definitions,
                 [{:depth, 1}],
                 callback,
                 %{},
                 [],
                 dispatch
               )

      # Only the cut off impl_for!/1 calls impl_for/1, so it is not reached.
      assert Enum.sort(Map.keys(functions)) == [{:"Lynx.Support.Depth.depth", 1}, {:depth, 1}]
      assert {Lynx.Support.Depth, :impl_for!, 1} in calls
    end
  end

  test "function clause failures raise function_clause alone" do
    # The compiler folds the arguments into a literal when it knows them,
    # as in (fun(a) -> ok end)(b).
    for reason <- [
          :cerl.abstract({:function_clause}),
          :cerl.abstract({:function_clause, :b}),
          :cerl.c_tuple([:cerl.c_atom(:function_clause), :cerl.c_var(0)])
        ] do
      body = :cerl.c_primop(:cerl.c_atom(:match_fail), [reason])

      assert {:ok,
              %{
                {:entry, 1} => %{
                  translation: %{
                    "body" => %{
                      "kind" => "raise",
                      "class" => "error",
                      "reason" => %{"kind" => "atom", "value" => "function_clause"}
                    }
                  }
                }
              }, []} = translate(definitions([definition(:entry, body)]))
    end
  end

  test "returns annotated binary reasons for unsupported Core during translation" do
    anno = [{:file, ~c"example.erl"}, {7, 3}]
    body = :cerl.ann_c_primop(anno, :cerl.c_atom(:unsupported), [])
    assert {:error, ^anno, reason} = translate(definitions([definition(:entry, body)]))
    assert reason =~ "unsupported Core expression:"
    assert reason =~ "unsupported"
  end

  test "calls to a module's own cut off functions name them by module" do
    {:c_fun, _, vars, _} = entry = :cerl.c_fun([:cerl.c_var(0)], call(:helper))

    definitions = %{
      {:entry, 1} => {:function, entry},
      {:helper, 1} => {:cutoff, :cerl.c_fun(vars, :cerl.c_var(0))}
    }

    callback = fn calls, _, _, _, _, funs -> {{:pure, false}, funs, calls} end

    assert {:ok, %{{:entry, 1} => entry, {:helper, 1} => helper}, _, _, _} =
             core_translate(:example, definitions, [{:entry, 1}], callback)

    assert %{
             local_calls: [],
             translation: %{
               "body" => %{
                 "kind" => "remote_call",
                 "module" => "Erlang.example",
                 "name" => "helper",
                 "purity" => "pure"
               }
             }
           } = entry

    assert %{translation: %{"body" => %{"kind" => "cutoff"}}} = helper
  end

  test "dynamic targets join the function table" do
    body =
      :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:apply), [
        :cerl.c_var(:M),
        :cerl.c_atom(:f),
        :cerl.c_nil()
      ])

    callback = fn _, _, _, _, _, funs -> {{:pure, true}, funs, []} end

    assert {:ok, _, _, funs, _} =
             core_translate(
               :example,
               definitions([definition(:entry, body)]),
               [{:entry, 1}],
               callback,
               %{},
               [{:other, :target, 2}]
             )

    assert %{
             {:other, :target, 2} => %{
               module: :example,
               name: {:"other:target", 2},
               captures: []
             }
           } = funs
  end

  test "decides whether literal modules are loaded and export functions" do
    literal = fn name, args ->
      :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(name), Enum.map(args, &:cerl.abstract/1))
    end

    for {name, args, answer} <- [
          {:function_exported, [:lists, :reverse, 1], "true"},
          {:function_exported, [:lists, :reverse, 300], "false"},
          {:function_exported, [:lists, :reverse, Bitwise.bsl(1, 32) + 1], "true"},
          {:function_exported, [:lynx_missing_module, :f, 0], "false"},
          {:module_loaded, [:lists], "true"},
          {:module_loaded, [:lynx_missing_module], "false"}
        ] do
      assert {:ok, %{{:entry, 1} => %{translation: %{"body" => translated}}}, []} =
               translate(definitions([definition(:entry, literal.(name, args))]))

      assert %{"kind" => "return", "values" => [%{"kind" => "atom", "value" => ^answer}]} =
               translated
    end
  end

  test "leaves literal calls the built-ins reject to the runtime" do
    for {name, args} <- [
          {:function_exported, [:lists, :reverse, Bitwise.bsl(1, 60)]},
          {:function_exported, [:lists, 1, 1]},
          {:module_loaded, [1]}
        ] do
      body =
        :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(name), Enum.map(args, &:cerl.abstract/1))

      assert {:ok, %{{:entry, 1} => %{translation: %{"body" => translated}}}, [_]} =
               translate(definitions([definition(:entry, body)]))

      name = Atom.to_string(name)
      assert %{"kind" => "remote_call", "module" => "Erlang.erlang", "name" => ^name} = translated
    end
  end

  test "asks the program which functions computed modules export" do
    body =
      :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:function_exported), [
        :cerl.c_var(0),
        :cerl.c_atom(:f),
        :cerl.c_int(1)
      ])

    assert {:ok, %{{:entry, 1} => %{translation: %{"body" => translated}}}, calls} =
             translate(definitions([definition(:entry, body)]))

    assert %{"kind" => "remote_call", "module" => "Erlang.erlang", "name" => "function_exported"} =
             translated

    assert [{:erlang, :function_exported, 3, _}] = calls
  end

  test "function tables list the exports they are given" do
    assert [
             %{"module" => "lists", "name" => "reverse", "arity" => 1, "exported" => true},
             %{"module" => "lists", "name" => "reverse", "arity" => 2, "exported" => true}
           ] =
             :lynx_core_to_leanj.fun_table(%{}, %{}, [
               {:lists, :reverse, 2},
               {:lists, :reverse, 1}
             ])
  end

  defp core(attrs, defs), do: :cerl.c_module(:cerl.c_atom(:example), [], attrs, defs)
  defp attribute(name, value, anno), do: {:cerl.c_atom(name), :cerl.ann_abstract(anno, value)}

  defp translate(definitions, translated \\ %{}, purity \\ %{}) do
    callback = remote_callback(definitions, purity)

    case core_translate(:example, definitions, [{:entry, 1}], callback, translated) do
      {:ok, functions, _literals, _funs, calls} -> {:ok, functions, calls}
      {:error, _, _} = error -> error
    end
  end

  # Remote calls to `example` are local when it defines them, and other
  # modules' functions have the given purity, or are pure.
  defp remote_callback(definitions, purity) do
    fn calls, module, function, arity, span_anno, funs ->
      case function do
        {:exported, name} when module == :example ->
          {Map.has_key?(definitions, {name, arity}), funs, calls}

        {:exported, _name} ->
          {Map.get(purity, {module, function, arity}, false), funs, calls}

        {:cut, _name} ->
          {Map.get(purity, {module, function, arity}, false), funs, calls}

        _ ->
          cond do
            module == :example and Map.has_key?(definitions, {function, arity}) ->
              :local

            module == :example ->
              {:undefined, funs, calls}

            true ->
              callee =
                case Map.get(purity, {module, function, arity}, :pure) do
                  {_purity, _dispatches} = callee -> callee
                  purity -> {purity, false}
                end

              {callee, funs, [{module, function, arity, span_anno} | calls]}
          end
      end
    end
  end

  # Translates roots starting from an empty literal pool and function registry.
  defp core_translate(
         module,
         definitions,
         roots,
         callback,
         translated \\ %{},
         dynamic \\ [],
         dispatch \\ :none
       ) do
    :lynx_core_to_leanj.translate(
      module,
      definitions,
      roots,
      translated,
      %{},
      %{},
      [],
      dynamic,
      {[], callback},
      dispatch
    )
  end

  defp beam_core(beam) do
    {:ok, {module, [debug_info: {:debug_info_v1, backend, data}]}} =
      :beam_lib.chunks(beam, [:debug_info])

    {:ok, core} = backend.debug_info(:core_v1, module, data, [])
    core
  end

  defp protocol_definitions(beam), do: :lynx_core_to_leanj.to_definitions(beam_core(beam))

  # Translates protocol functions, treating calls to other modules as pure.
  defp translate_protocol(protocol, roots) do
    definitions = protocol_definitions(:code.which(protocol))
    callback = fn calls, _, _, _, _, funs -> {{:pure, false}, funs, calls} end

    assert {:ok, functions, _, _, _} =
             core_translate(protocol, definitions, roots, callback)

    functions
  end

  defp definitions(defs) do
    defs
    |> then(&:cerl.c_module(:cerl.c_atom(:example), [], &1))
    |> :lynx_core_to_leanj.to_definitions()
  end

  # The calls and matches along a chain of binds, in the order they run.
  defp computations(%{"kind" => "bind", "computation" => computation, "body" => body}),
    do: computations(computation) ++ computations(body)

  defp computations(%{"kind" => kind, "name" => name}) when kind in ["remote_call", "local_call"],
    do: [name]

  defp computations(%{"kind" => "match"}), do: ["match"]
  defp computations(_), do: []

  defp start_link(args),
    do: :cerl.c_call(:cerl.c_atom(GenServer), :cerl.c_atom(:start_link), args)

  defp gen_statem_start_link(args),
    do: :cerl.c_call(:cerl.c_atom(:gen_statem), :cerl.c_atom(:start_link), args)

  defp definition(name, body), do: {:cerl.c_fname(name, 1), :cerl.c_fun([:cerl.c_var(0)], body)}
  defp call(name), do: :cerl.c_apply(:cerl.c_fname(name, 1), [:cerl.c_var(0)])

  defp unsupported_call,
    do: :cerl.c_call(:cerl.c_atom(:erlang), :cerl.c_atom(:abs), [:cerl.c_int(-1)])
end
