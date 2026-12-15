module

public import Lean.Environment

/-! State the runner shares with the tactics checking laws (`Lynx.Runner.Elab`). -/

namespace Lynx.Concurrent.Kernel

/-- For each law the runner elaborates, by module and law, the environment
before the laws elaborated with it, where `lynx_concurrent_native` compiles and evaluates
its checks. -/
public initialize nativeEnvironments : IO.Ref (Std.HashMap (Lean.Name × Lean.Name) Lean.Environment) ←
  IO.mkRef {}

/-- The laws the runner elaborates that trust compiled evaluation (`trust:
:native`), by module and law, which `lynx_check` checks in compiled code. -/
public initialize nativeTrusted : IO.Ref (Std.HashSet (Lean.Name × Lean.Name)) ←
  IO.mkRef {}

end Lynx.Concurrent.Kernel
