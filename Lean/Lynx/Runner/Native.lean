module

public import Lean.Environment

/-! State the runner shares with `lynx_native` (`Lynx.Runner.Elab`). -/

namespace Lynx.Concurrent

/-- For each law the runner elaborates, by module and law, the environment
before the laws elaborated with it, where `lynx_native` compiles and evaluates
its checks. -/
public initialize nativeEnvironments : IO.Ref (Std.HashMap (Lean.Name × Lean.Name) Lean.Environment) ←
  IO.mkRef {}

end Lynx.Concurrent
