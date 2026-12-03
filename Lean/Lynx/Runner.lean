module

import Lynx.Runner.Command
-- Linked, so that checks run the models of Erlang and Elixir modules compiled.
-- Imported here rather than by the command, so that changing a model only
-- relinks the runner instead of recompiling the command.
import Lynx.Modules

public def main (args : List String) : IO UInt32 :=
  Lynx.Runner.serve args
