module

public import Lynx.Concurrent.Publishes
public import Lynx.Servers

public section

/-! Laws over any number of clients, each taking any number of steps: the
servers of a law's root record and publish only states their invariants hold
of, when their callbacks keep them (`Lynx.Servers.root_records`). -/

/-! ### Servers -/

namespace Lynx.Servers.GenServer

open Lynx Lynx.Concurrent Erlang.erlang

variable {ok : PID → Term → Prop} {self : PID}

/-- A return of `handle_cast/2`, `handle_info/2` or `handle_continue/2` that
keeps `invariant` of any state it continues or stops with. -/
@[expose] def InfoReturn (invariant : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "noreply", state]⟩ => invariant state
  | .tuple ⟨[.atom "noreply", state, _]⟩ => invariant state
  | .tuple ⟨[.atom "stop", _, state]⟩ => invariant state
  | _ => True

/-- The returns only `handle_call/3` has, keeping `invariant`. -/
@[expose] def CallOnly (invariant : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "reply", _, state]⟩ => invariant state
  | .tuple ⟨[.atom "reply", _, state, _]⟩ => invariant state
  | .tuple ⟨[.atom "stop", _, _, state]⟩ => invariant state
  | _ => True

/-- A return of `handle_call/3` that keeps `invariant` of any state it
continues or stops with. -/
@[expose] def CallReturn (invariant : Term → Prop) (returned : Term) : Prop :=
  InfoReturn invariant returned ∧ CallOnly invariant returned

/-- Callbacks that keep `invariant` of a server's state, which `ok` allows as
recorded, for a server without a law's invariant or `always` property: every
callback publishes only what `ok` allows, and returns, or throws, a state
that keeps it, from a state that does. -/
structure Keeps (ok : PID → Term → Prop) (self : PID) (callbacks : Callbacks) (invariant : Term → Prop) :
    Prop where
  allowed : ∀ state, invariant state → ok self state
  noInvariant : callbacks.invariant = none
  noAlways : callbacks.always = none
  call : ∀ handleCall, callbacks.«handle_call/3» = some handleCall → ∀ request caller state, invariant state →
    Result.Yields ok self (CallReturn invariant) (CallReturn invariant) (handleCall request caller state)
  cast : ∀ handleCast, callbacks.«handle_cast/2» = some handleCast → ∀ request state, invariant state →
    Result.Yields ok self (InfoReturn invariant) (InfoReturn invariant) (handleCast request state)
  info : ∀ handleInfo, callbacks.«handle_info/2» = some handleInfo → ∀ message state, invariant state →
    Result.Yields ok self (InfoReturn invariant) (InfoReturn invariant) (handleInfo message state)
  continued : ∀ handleContinue, callbacks.«handle_continue/2» = some handleContinue → ∀ continuation state,
    invariant state →
    Result.Yields ok self (InfoReturn invariant) (InfoReturn invariant) (handleContinue continuation state)
  terminate : ∀ terminate, callbacks.«terminate/2» = some terminate → ∀ reason state,
    Result.Publishes ok self none (terminate reason state)

private theorem send_publishes (dispatcher : Dispatcher) (destination message : Term) :
    Result.Publishes ok self none («send/2» dispatcher destination message) := by
  unfold «send/2»
  split
  · exact .send .ok
  · exact .request (fun _ states => by cases states) fun _ => .ok
  · exact .error

private theorem respond_publishes (dispatcher : Dispatcher) (caller reply : Term) :
    Result.Publishes ok self none (respond dispatcher caller reply) := by
  unfold respond
  split
  · dsimp only
    split
    · exact (send_publishes _ _ _).bind fun _ => .ok
    · refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
        (returns' := fun _ => True) (throwing' := fun _ => True)
        (Result.Yields.of_publishes (send_publishes _ _ _)) (fun _ _ => .ok trivial)
        fun _ _ => .ok trivial).publishes
  · exact .error

private theorem terminate_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) (state : Term) (exception : Exception) (stacktrace : Bool) :
    Result.Publishes ok self none (terminate dispatcher server state exception stacktrace) := by
  unfold terminate
  dsimp only
  split
  · refine Result.Publishes.bind' ?_ fun _ => ?_
    · unfold «process_info/2»
      split
      · exact .request (fun _ states => by cases states) fun _ => .ok
      · exact .error
      · exact .error
    · split
      · exact .error
      · rename_i terminate found
        rw [same] at found
        refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
          (returns' := fun _ => True) (throwing' := fun _ => True)
          (Result.Yields.of_publishes (Keeps.terminate keeps _ found _ _)) (fun _ _ => .error fun _ _ => trivial)
          fun exception _ => ?_).publishes
        split <;> exact .error fun _ _ => trivial
  · split
    · exact .error
    · rename_i terminate found
      rw [same] at found
      refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
        (returns' := fun _ => True) (throwing' := fun _ => True)
        (Result.Yields.of_publishes (Keeps.terminate keeps _ found _ _)) (fun _ _ => .error fun _ _ => trivial)
        fun exception _ => ?_).publishes
      split <;> exact .error fun _ _ => trivial

private theorem holds_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) {state : Term} (holding : invariant state) {next : Result}
    (rest : Result.Publishes ok self none next) : Result.Publishes ok self none (holds callbacks state next) := by
  unfold holds
  rw [Keeps.noInvariant keeps]
  dsimp only
  unfold observed
  rw [Keeps.noAlways keeps]
  dsimp only
  split
  · exact .request (fun _ found => by cases found; exact Keeps.allowed keeps _ holding) fun _ => rest
  · exact rest

private theorem replied_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) {next : Server → Action → Result}
    (rest : ∀ state action, invariant state → Result.Publishes ok self none (next { server with state } action))
    {returned : Term} (holding : InfoReturn invariant returned) :
    Result.Publishes ok self none (replied dispatcher server next returned) := by
  subst same
  unfold replied
  split
  · exact holds_publishes keeps holding (rest _ _ holding)
  · split
    · exact holds_publishes keeps holding (rest _ _ holding)
    · exact .error
    · exact terminate_publishes keeps dispatcher rfl _ _ _
  · exact holds_publishes keeps holding (terminate_publishes keeps dispatcher rfl _ _ _)
  · exact terminate_publishes keeps dispatcher rfl _ _ _

private theorem called_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) {next : Server → Action → Result}
    (rest : ∀ state action, invariant state → Result.Publishes ok self none (next { server with state } action))
    (caller : Term) {returned : Term} (holding : CallReturn invariant returned) :
    Result.Publishes ok self none (called dispatcher server next caller returned) := by
  obtain ⟨info, call⟩ := holding
  unfold called
  split
  · rw [same] at *
    exact holds_publishes keeps call ((respond_publishes _ _ _).bind' fun _ => rest _ _ call)
  · split
    · subst same
      exact holds_publishes keeps call ((respond_publishes _ _ _).bind' fun _ => rest _ _ call)
    · exact .error
    · exact terminate_publishes keeps dispatcher same _ _ _
  · subst same
    refine holds_publishes keeps call ?_
    exact (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
      (returns' := fun _ => True) (throwing' := fun _ => True)
      (Result.Yields.of_publishes (terminate_publishes keeps dispatcher rfl _ _ _))
      (fun _ _ => Result.Yields.of_publishes ((respond_publishes _ _ _).bind' fun _ => .ok))
      fun _ _ => Result.Yields.of_publishes ((respond_publishes _ _ _).bind' fun _ => .error)).publishes
  · exact replied_publishes keeps dispatcher same rest info

private theorem run_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) {returns : Term → Prop} {call : Result}
    (yields : Result.Yields ok self returns returns call) {next : Term → Result}
    (rest : ∀ value, returns value → Result.Publishes ok self none (next value)) :
    Result.Publishes ok self none (run dispatcher server call next) := by
  unfold run
  refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) yields
    (fun value returned => Result.Yields.of_publishes (rest value returned)) fun exception thrown => ?_).publishes
  split
  · exact Result.Yields.of_publishes (rest _ (thrown _ rfl))
  · exact Result.Yields.of_publishes (terminate_publishes keeps dispatcher same _ _ _)

private theorem callback_yields {α : Type 1} {returns : Term → Prop} {function : Option α} {apply : α → Result}
    (applied : ∀ found, function = some found → Result.Yields ok self returns returns (apply found)) :
    Result.Yields ok self returns returns (callback function apply) := by
  unfold callback
  split
  · exact applied _ rfl
  · exact .error fun _ found => by cases found

private theorem handle_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) (holding : invariant server.state) {next : Server → Action → Result}
    (rest : ∀ (server' : Server) action, server'.callbacks = callbacks → invariant server'.state →
      Result.Publishes ok self none (next server' action))
    (message : Term) : Result.Publishes ok self none (handle dispatcher server next message) := by
  have restWith : ∀ state action, invariant state → Result.Publishes ok self none (next { server with state } action) :=
    fun state action holds => rest _ action same holds
  have info : Result.Publishes ok self none (match server.callbacks.«handle_info/2» with
      | none => next server .infinity
      | some handleInfo =>
        run dispatcher server (handleInfo message server.state) (replied dispatcher server next)) := by
    split
    · exact rest _ _ same holding
    · rename_i handleInfo found
      rw [same] at found
      exact run_publishes keeps dispatcher same (Keeps.info keeps _ found _ _ holding)
        fun _ returned => replied_publishes keeps dispatcher same restWith returned
  unfold handle
  dsimp only
  split
  · exact (respond_publishes _ _ _).bind' fun _ => terminate_publishes keeps dispatcher same _ _ _
  · exact .error
  · split
    · exact terminate_publishes keeps dispatcher same _ _ _
    · exact info
  · refine run_publishes keeps dispatcher same (callback_yields fun handleCall found => ?_)
      fun _ returned => called_publishes keeps dispatcher same restWith _ returned
    rw [same] at found
    exact Keeps.call keeps _ found _ _ _ holding
  · refine run_publishes keeps dispatcher same (callback_yields fun handleCast found => ?_)
      fun _ returned => replied_publishes keeps dispatcher same restWith returned
    rw [same] at found
    exact Keeps.cast keeps _ found _ _ holding
  · exact info

/-- The server loop publishes only what `ok` allows, from a state that keeps
the invariant its callbacks keep. -/
theorem serve_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) (server : Server)
    (same : server.callbacks = callbacks) (holding : invariant server.state) (action : Action) :
    Result.Publishes ok self none (serve dispatcher server action) := by
  match dispatcher with
  | ⟨_, _, _, none⟩ => unfold serve; exact .error
  | ⟨pure, call, resolve, some inner⟩ =>
    unfold serve
    have rest : ∀ (server' : Server) action, server'.callbacks = callbacks → invariant server'.state →
        Result.Publishes ok self none (serve inner server' action) :=
      fun server' action same' holding' => serve_publishes keeps inner server' same' holding' action
    split
    · exact .receive fun reply => by
        split
        · exact handle_publishes keeps _ same holding rest _
        · exact .error
    · unfold Result.receiveWith
      refine Result.Publishes.bind' ?_ fun _ => .receive fun reply => ?_
      · unfold ReceiveTimeout.ofTerm
        repeat (first | exact .ok | exact .error | split)
      · split
        · exact handle_publishes keeps _ same holding rest _
        · exact handle_publishes keeps _ same holding rest _
    · exact handle_publishes keeps _ same holding rest _
    · refine run_publishes keeps _ same (callback_yields fun handleContinue found => ?_)
        fun _ returned => replied_publishes keeps _ same
          (fun state action holds => rest _ action same holds) returned
      rw [same] at found
      exact Keeps.continued keeps _ found _ _ holding
termination_by dispatcher
decreasing_by all_goals (simp only [Dispatcher.mk.sizeOf_spec, Option.some.sizeOf_spec]; omega)


private theorem result_bind_eq {β γ : Type} (code : Result β) (next : β → Result γ) :
    Result.bind code next = code >>= next := rfl

private theorem processInfo_childless (dispatcher : Dispatcher) (target item : Term) :
    Result.Childless ok self («process_info/2» dispatcher target item) := by
  unfold «process_info/2»
  split
  · exact .request (fun _ states => by cases states) fun _ => .ok
  · exact .error
  · exact .error

private theorem demonitor_childless (dispatcher : Dispatcher) (reference options : Term) :
    Result.Childless ok self («demonitor/2» dispatcher reference options) := by
  unfold «demonitor/2»
  split
  · exact .request (fun _ states => by cases states) fun _ => .ok
  · exact .error

private theorem flushExit_childless (dispatcher : Dispatcher) (child : PID) :
    Result.Childless ok self (flushExit dispatcher child) := by
  unfold flushExit
  refine Result.Childless.bind ?_ fun _ => .receive fun _ => .ok
  unfold «unlink/1»
  exact .request (fun _ states => by cases states) fun _ => .ok

private theorem awaitDown_childless (monitor : List Nat) (child : PID) :
    Result.Childless ok self (awaitDown monitor child) := by
  unfold awaitDown
  refine .receive fun reply => ?_
  split
  · exact .ok
  · exact .error

/-- Starting a server spawns it as the next child of the starter, whose code
publishes only what `ok` allows. -/
private theorem start_publishes (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
    {count : Nat}
    (server : ∀ tag parent ancestors, Result.Publishes ok (self ++ [count + 1]) none
      (GenServer.server dispatcher module callbacks argument self tag parent ancestors))
    {next : Term → Result} (rest : ∀ value, Result.Publishes ok self (some (count + 1)) (next value)) :
    Result.Publishes ok self (some count) (start dispatcher module callbacks argument >>= next) := by
  unfold start
  refine .get fun env pid recorded => ?_
  refine .set recorded ?_
  simp only [result_bind_eq, bind_assoc]
  refine (processInfo_childless _ _ _).andThen fun name => ?_
  refine .schedule (fun index found => ?_) fun child => .receive fun reply => ?_
  · cases found _ rfl
    rw [pid]
    exact server _ _ _
  · simp only [Option.map_some, result_bind_eq]
    rcases reply with _ | (value | value | reason)
    · exact .error
    · simp only [bind_assoc]
      exact (demonitor_childless _ _ _).andThen fun _ => rest _
    · simp only [bind_assoc]
      exact (flushExit_childless _ _).andThen fun _ => (awaitDown_childless _ _).andThen fun _ => rest _
    · simp only [bind_assoc]
      exact (flushExit_childless _ _).andThen fun _ => rest _

/-- A return of `init/1` that keeps `invariant` of any state it starts with. -/
@[expose] def InitReturn (invariant : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "ok", state]⟩ => invariant state
  | .tuple ⟨[.atom "ok", state, _]⟩ => invariant state
  | _ => True

private theorem initialized_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) (module : Term) (starter self' : PID)
    (tag : Term) {returned : Term} (holding : InitReturn invariant returned) :
    Result.Publishes ok self none (initialized dispatcher module callbacks starter self' tag returned) := by
  have replies : ∀ (starter : PID) (tag : Term) (kind : String) (value : Term),
      Result.Publishes ok self none (reply dispatcher starter tag kind value) :=
    fun _ _ _ _ => by unfold reply; exact send_publishes _ _ _
  unfold initialized
  split
  · have holding : invariant _ := holding
    exact holds_publishes keeps holding ((replies _ _ _ _).bind' fun _ =>
      serve_publishes keeps dispatcher _ rfl holding _)
  · have holding : invariant _ := holding
    split
    · exact holds_publishes keeps holding ((replies _ _ _ _).bind' fun _ =>
        serve_publishes keeps dispatcher _ rfl holding _)
    · exact .error
    · exact .error
  all_goals first
    | exact .error
    | exact (replies _ _ _ _).bind' fun _ => .error

/-- A server process publishes only what `ok` allows, when its callbacks keep
an invariant that `init/1` establishes. -/
theorem server_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Keeps ok self callbacks invariant) (dispatcher : Dispatcher) (module argument : Term)
    (init : Result.Yields ok self (InitReturn invariant) (InitReturn invariant)
      (callback callbacks.«init/1» (· argument)))
    (starter : PID) (tag parent ancestors : Term) :
    Result.Publishes ok self none (server dispatcher module callbacks argument starter tag parent ancestors) := by
  unfold server
  refine .get fun env pid recorded => .set recorded ?_
  refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) init
    (fun _ returned => Result.Yields.of_publishes (initialized_publishes keeps _ _ _ _ _ returned))
    fun exception thrown => ?_).publishes
  split
  · exact Result.Yields.of_publishes (initialized_publishes keeps _ _ _ _ _ (thrown _ rfl))
  · exact .error fun _ _ => trivial
  · exact .error fun _ _ => trivial

end Lynx.Servers.GenServer

namespace Lynx.Servers

open Lynx Lynx.Concurrent Erlang.erlang

variable {ok : PID → Term → Prop} {self : PID}

private theorem startServers_publishes (dispatcher : Dispatcher) :
    ∀ (servers : List Server) (offset : Nat),
    (∀ index server, servers[index]? = some server → ∀ tag parent ancestors,
      Result.Publishes ok (self ++ [offset + index + 1]) none
        (GenServer.server dispatcher server.module server.callbacks server.argument self tag parent ancestors)) →
    ∀ {next : List (Term × Term) → Result},
    (∀ value, Result.Publishes ok self (some (offset + servers.length)) (next value)) →
    Result.Publishes ok self (some offset) (startServers dispatcher servers >>= next)
  | [], offset, _, _, rest => by have := rest []; simp only [List.length_nil, Nat.add_zero] at this; exact this
  | server :: servers, offset, spawned, next, rest => by
    unfold startServers
    simp only [bind_assoc]
    refine GenServer.start_publishes _ _ _ _ (fun tag parent ancestors => by
      simpa using spawned 0 server rfl tag parent ancestors) fun returned => ?_
    split
    · simp only [bind_assoc]
      refine startServers_publishes dispatcher servers (offset + 1) (fun index server found tag parent ancestors => ?_)
        fun value => ?_
      · have := spawned (index + 1) server (by simpa using found) tag parent ancestors
        rwa [show offset + (index + 1) + 1 = offset + 1 + index + 1 by omega] at this
      · have := rest ((server.name, ‹Term›) :: value)
        rw [List.length_cons, show offset + (servers.length + 1) = offset + 1 + servers.length by omega] at this
        exact this
    · exact .error

/-- Spawning clients, whose code publishes only what `ok` allows. -/
private theorem spawnRole_publishes (role : Role) (servers : Term) (moves : Nat) (publishing : Client.Publishing)
    {base : Nat} (clients : ∀ index, base < index → Result.Publishes ok (self ++ [index]) none
      (Client.run role.callbacks servers role.argument moves publishing)) :
    ∀ (count offset : Nat) {next : List PID → Result}, base ≤ offset →
    (∀ value, Result.Publishes ok self (some (offset + count)) (next value)) →
    Result.Publishes ok self (some offset) (spawnRole role servers moves publishing count >>= next)
  | 0, offset, _, _, rest => by have := rest []; simp only [Nat.add_zero] at this; exact this
  | count + 1, offset, next, above, rest => by
    unfold spawnRole
    refine .schedule (fun index found => clients index (by have := found _ rfl; omega)) fun pid => ?_
    show Result.Publishes ok self (some (offset + 1))
      ((spawnRole role servers moves publishing count >>= fun pids => .ok (pid :: pids)) >>= next)
    simp only [bind_assoc]
    refine spawnRole_publishes role servers moves publishing clients count (offset + 1) (by omega) fun value => ?_
    rw [show offset + 1 + count = offset + (count + 1) by omega]
    exact rest _

private theorem spawnRoles_publishes (servers : Term) (moves instances : Nat) (publishing : Client.Publishing)
    {base : Nat} (clients : ∀ (role : Role) index, base < index → Result.Publishes ok (self ++ [index]) none
      (Client.run role.callbacks servers role.argument moves publishing)) :
    ∀ (roles : List Role) (offset : Nat) {next : List (Term × List PID) → Result}, base ≤ offset →
    (∀ value, Result.Publishes ok self (some (offset + roles.length * instances)) (next value)) →
    Result.Publishes ok self (some offset) (spawnRoles servers moves instances publishing roles >>= next)
  | [], offset, _, _, rest => by have := rest []; simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at this; exact this
  | role :: roles, offset, next, above, rest => by
    unfold spawnRoles
    simp only [bind_assoc]
    refine spawnRole_publishes role servers moves publishing (clients role) instances offset above fun pids => ?_
    refine spawnRoles_publishes servers moves instances publishing clients roles (offset + instances)
      (by omega) fun spawned => ?_
    have := rest ((role.name, pids) :: spawned)
    rw [List.length_cons, show offset + (roles.length + 1) * instances =
      offset + instances + roles.length * instances by rw [Nat.succ_mul]; omega] at this
    exact this

/-- What the servers of a law may record and publish: each server, the root's
child in the order of the configuration, only states its invariant holds of.
Other processes, as the clients and what the servers spawn, may record anything. -/
@[expose] def serversOk (invariants : List (Term → Prop)) (pid : PID) (state : Term) : Prop :=
  ∀ index invariant, invariants[index]? = some invariant → pid = [index + 1] → invariant state

/-- The callbacks a law's root starts a server with, without an `always` property. -/
@[expose] def lawCallbacks (server : Server) (publishes : Bool) : GenServer.Callbacks :=
  { server.callbacks with always := none, publishes }

private theorem root_publishes (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) (publishes : Bool) (invariants : List (Term → Prop))
    (length : invariants.length = servers.length)
    (keeps : ∀ index server invariant, servers[index]? = some server → invariants[index]? = some invariant →
      GenServer.Keeps (serversOk invariants) [index + 1] (lawCallbacks server publishes) invariant ∧
      Result.Yields (serversOk invariants) [index + 1] (GenServer.InitReturn invariant)
        (GenServer.InitReturn invariant) (GenServer.callback server.callbacks.«init/1» (· server.argument))) :
    Result.Publishes (serversOk invariants) [] (some 0)
      (root dispatcher servers roles moves instances publishes) := by
  unfold root
  simp only [Option.isSome_none, Bool.or_false, Option.map_none]
  refine startServers_publishes dispatcher _ 0 (fun index server found tag parent ancestors => ?_) fun started => ?_
  · simp only [Concurrent.Kernel.map_eq, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨original, found, rfl⟩ := found
    have bound : index < invariants.length := by
      rw [length]; exact (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨invariant, foundInvariant⟩ : ∃ invariant, invariants[index]? = some invariant :=
      ⟨_, List.getElem?_eq_getElem bound⟩
    obtain ⟨kept, init⟩ := keeps index original invariant found foundInvariant
    simp only [List.nil_append, Nat.zero_add]
    exact GenServer.server_publishes kept dispatcher _ _ init _ _ _ _
  · simp only [Concurrent.Kernel.map_eq, List.length_map, Nat.zero_add]
    refine spawnRoles_publishes (base := servers.length) _ _ _ _ (fun role index above => ?_) roles _ (Nat.le_refl _)
      fun spawned => ?_
    · refine Result.Publishes.of_any (fun suffix state => ?_) _ _
      intro index' invariant found same
      have bound : index' < invariants.length := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
      omega
    · split
      · exact .error
      · exact .receive fun _ => .ok

private theorem spawnRoles_starts (servers : Term) (moves instances : Nat) (publishing : Client.Publishing) :
    ∀ roles {next : List (Term × List PID) → Result},
    (∀ value, (∀ continuation, next value ≠ .get continuation) ∧
      ∀ env continuation, next value ≠ .set env continuation) →
    StartsAs [] (spawnRoles servers moves instances publishing roles >>= next)
  | [], _, direct => .run (direct []).1 (direct []).2
  | role :: roles, next, direct => by
    unfold spawnRoles
    simp only [bind_assoc]
    cases instances with
    | zero =>
      exact spawnRoles_starts servers moves 0 publishing roles
        (next := fun spawned => .ok ((role.name, []) :: spawned) >>= next) fun value => direct _
    | succ count => exact .run (fun _ found => by cases found) (fun _ _ found => by cases found)

private theorem root_starts (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) (publishes : Bool) :
    StartsAs [] (root dispatcher servers roles moves instances publishes) := by
  unfold root
  simp only [Option.isSome_none, Bool.or_false, Option.map_none]
  cases servers with
  | nil =>
    refine spawnRoles_starts _ _ _ _ roles fun value => ?_
    constructor
    · intro continuation found; split at found <;> cases found
    · intro env continuation found; split at found <;> cases found
  | cons server servers =>
    simp only [Concurrent.Kernel.map_eq, List.map_cons]
    unfold startServers GenServer.start
    refine .get fun env pid => .set (by simpa using pid) (.run (fun _ found => by cases found)
      (fun _ _ found => by cases found))

/-- In every run of a law's root whose servers record their states, without
an `always` property, every server records and publishes only states its
invariant holds of, for any number of clients, moves and call depth, when its
callbacks keep the invariant and `init/1` establishes it. Servers with a law's
invariant of their state (`GenServer.Callbacks.invariant`) are not covered
yet (`GenServer.Keeps`). -/
theorem root_records (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) (invariants : List (Term → Prop))
    (length : invariants.length = servers.length)
    (keeps : ∀ index server invariant, servers[index]? = some server → invariants[index]? = some invariant →
      GenServer.Keeps (serversOk invariants) [index + 1] (lawCallbacks server true) invariant ∧
      Result.Yields (serversOk invariants) [index + 1] (GenServer.InitReturn invariant)
        (GenServer.InitReturn invariant) (GenServer.callback server.callbacks.«init/1» (· server.argument)))
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State} {tasks : List (PID × Concurrent.Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher servers roles moves instances true) elapsed) events
      (.running state tasks finished exhausted)) :
    state.Publishes (serversOk invariants) :=
  Run.publishes (root_publishes dispatcher servers roles moves instances true invariants length keeps)
    (root_starts dispatcher servers roles moves instances true) (fun _ found => by cases found) run

end Lynx.Servers
