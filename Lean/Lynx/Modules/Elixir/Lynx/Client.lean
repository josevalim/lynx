module

public import Lynx.Servers.Client

@[expose] public section

/-! The functions of `Lynx.Client` that clients call from their callbacks. -/

namespace Elixir.Lynx.Client

/-- Continue with any value of a list or range, as `Lynx.Client.choose/1` does in a
law over servers (`Lynx.Servers.Client.choose`): every value is explored. -/
def «choose/1» (_dispatcher : _root_.Lynx.Dispatcher) (enumerable : _root_.Lynx.Term) :
    _root_.Lynx.Result :=
  _root_.Lynx.Servers.Client.choose enumerable

/-- Continue with the index of any available clause of `Lynx.Client.choices/1`,
as `Lynx.Client.__choices__/1` does in a law over servers
(`Lynx.Servers.Client.choices`): every clause is explored. -/
def «__choices__/1» (_dispatcher : _root_.Lynx.Dispatcher) (available : _root_.Lynx.Term) :
    _root_.Lynx.Result :=
  _root_.Lynx.Servers.Client.choices available

/-- Record the client's state in the middle of a turn, returning it, as
`Lynx.Client.update/1` does in a law over servers (`Lynx.Servers.Client.update`). -/
def «update/1» (_dispatcher : _root_.Lynx.Dispatcher) (state : _root_.Lynx.Term) : _root_.Lynx.Result :=
  _root_.Lynx.Servers.Client.update state

end Elixir.Lynx.Client

end
