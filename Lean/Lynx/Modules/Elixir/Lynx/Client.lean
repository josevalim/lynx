module

public import Lynx.Servers.Client

public section

/-! The functions of `Lynx.Client` that clients call from their callbacks. -/

namespace Elixir.Lynx.Client

/-- Publish the client's state in the middle of a step, and return it, as
`Lynx.Client.update/1` does in a law over servers (`Lynx.Servers.Client.update`). -/
@[expose] def «update/1» (_dispatcher : _root_.Lynx.Dispatcher) (state : _root_.Lynx.Term) :
    _root_.Lynx.Result :=
  _root_.Lynx.Servers.Client.update state

/-- Continue with any value of a list or range, as `Lynx.Client.choose/1` does in a
law over servers (`Lynx.Servers.Client.choose`): every value is explored. -/
@[expose] def «choose/1» (_dispatcher : _root_.Lynx.Dispatcher) (enumerable : _root_.Lynx.Term) :
    _root_.Lynx.Result :=
  _root_.Lynx.Servers.Client.choose enumerable

/-- Continue with the index of any available clause of `Lynx.Client.choices/1`,
as `Lynx.Client.__choices__/1` does in a law over servers
(`Lynx.Servers.Client.choices`): every clause is explored. -/
@[expose] def «__choices__/1» (_dispatcher : _root_.Lynx.Dispatcher) (available : _root_.Lynx.Term) :
    _root_.Lynx.Result :=
  _root_.Lynx.Servers.Client.choices available

end Elixir.Lynx.Client
