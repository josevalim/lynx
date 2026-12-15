module

public import Lynx.Servers
public import Lynx.Equivariant.Builtins
public import Lynx.Equivariant.GenServer
public import Lynx.Equivariant.GenStatem

public section

/-! The library a law's root runs, related to itself by every renaming
(`Lynx.Concurrent.Equivariant.Rel`) when the callbacks it is given are: the
closure search needs it of the root (`Lynx.Servers.safely_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

namespace Client

/-- Callbacks of a client related to themselves by a renaming. -/
@[expose] def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ init, callbacks.«init/2» = some init → ∀ owner servers argument,
    Rel ρ owner (init servers argument) (init (servers.rename ρ) (argument.rename ρ))) ∧
  (∀ callback, callbacks.«turn/1» = some callback → ∀ owner state, Rel ρ owner (callback state) (callback (state.rename ρ)))

theorem domainOf.elements.equivariant (ρ : Renaming) (list : Term) :
    XRel ρ (domainOf.elements list) (domainOf.elements (list.rename ρ)) := by
  lynx_injected_equivariant

theorem domainOf.integers.equivariant (ρ : Renaming) (first : Int) :
    ∀ count, domainOf.integers first count = Term.renameList ρ (domainOf.integers first count)
  | 0 => rfl
  | count + 1 => by
    simp only [domainOf.integers, Term.renameList_cons, Term.rename_integer]
    rw [← domainOf.integers.equivariant ρ (first + 1) count]

theorem domainOf.equivariant (ρ : Renaming) (enumerable : Term) :
    XRel ρ (domainOf enumerable) (domainOf (enumerable.rename ρ)) := by
  lynx_injected_equivariant

theorem choose.equivariant (ρ : Renaming) (owner : PID) (enumerable : Term) :
    Rel ρ owner (choose enumerable) (choose (enumerable.rename ρ)) := by
  lynx_injected_equivariant

theorem choices.available.equivariant (ρ : Renaming) (clauses : Term) :
    XRel ρ (choices.available clauses) (choices.available (clauses.rename ρ)) := by
  lynx_injected_equivariant

theorem choices.equivariant (ρ : Renaming) (owner : PID) (clauses : Term) :
    Rel ρ owner (choices clauses) (choices (clauses.rename ρ)) := by
  lynx_injected_equivariant

theorem update.equivariant (ρ : Renaming) (owner : PID) (state : Term) :
    Rel ρ owner (update state) (update (state.rename ρ)) := by
  lynx_injected_equivariant

theorem exit.equivariant (ρ : Renaming) (owner : PID) (state reason : Term) :
    Rel ρ owner (exit state reason) (exit (state.rename ρ) (reason.rename ρ)) := by
  lynx_injected_equivariant

theorem takeTurn.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) :
    Rel ρ owner (takeTurn callbacks state) (takeTurn callbacks (state.rename ρ)) := by
  unfold takeTurn
  cases found : callbacks.«turn/1» with
  | none => exact rel_error rfl
  | some callback => exact equivariant.2 callback found owner state

theorem init.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) :
    Rel ρ owner (init callbacks servers argument) (init callbacks (servers.rename ρ) (argument.rename ρ)) := by
  unfold init
  cases found : callbacks.«init/2» with
  | none => exact rel_error rfl
  | some init => exact equivariant.1 init found owner servers argument

theorem turn.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) :
    ∀ bound argument, Rel ρ owner (turn callbacks bound argument)
      (turn callbacks bound (argument.rename ρ))
  | bound, argument => by
    lynx_injected_equivariant

theorem loop.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) (turns : Nat) :
    Rel ρ owner (loop callbacks state turns) (loop callbacks (state.rename ρ) turns) := by
  lynx_injected_equivariant

theorem loopForever.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) (fuel : Nat) :
    Rel ρ owner (loopForever callbacks state fuel)
      (loopForever callbacks (state.rename ρ) fuel) := by
  lynx_injected_equivariant

theorem run.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) (turns : Nat) (unlimited : Bool) :
    Rel ρ owner (run callbacks servers argument turns unlimited)
      (run callbacks (servers.rename ρ) (argument.rename ρ) turns unlimited) := by
  lynx_injected_equivariant

end Client

/-! ### The law's root -/

/-- The pids of the root's children, which renamings that keep them keep. -/
@[expose] def RootChildren (roles : List (Term × List PID)) : Prop :=
  ∀ role ∈ roles, ∀ pid ∈ role.2, ∃ index, pid = [index]

/-- A server of a law that renaming keeps: its name, module and argument, and
its callbacks equivariant. -/
@[expose] def Server.Fixed (ρ : Renaming) (server : Server) : Prop :=
  server.name.rename ρ = server.name ∧ server.module.rename ρ = server.module ∧
    server.argument.rename ρ = server.argument ∧ server.callbacks.Equivariant ρ

theorem startServers.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) :
    ∀ servers : List Server, (∀ server ∈ servers, server.Fixed ρ) →
      ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
        (startServers dispatcher servers) (startServers dispatcher servers)
  | [], _ => .ok rfl
  | server :: rest, fixed => by
    obtain ⟨named, moduled, argued, equivariant⟩ := fixed server List.mem_cons_self
    have ih := startServers.equivariant owner dispatcher dispatching rest
      fun server inside => fixed server (List.mem_cons_of_mem _ inside)
    unfold startServers
    have starts := GenServer.start.equivariant owner dispatcher dispatching server.module server.callbacks equivariant
      server.argument
    rw [moduled, argued] at starts
    refine ResultRenamed.bind starts fun returned returned' same => ?_
    subst same
    simp only [rename_term]
    have bad : ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
        (.error (.error (.tuple #[.atom "badmatch", returned])))
        (.error (.error (.tuple #[.atom "badmatch", returned.rename ρ]))) :=
      ResultRenamed.error (ρ := ρ) (owner := owner) (.error (.tuple #[.atom "badmatch", returned]))
    cases returned with
    | tuple elements =>
      obtain ⟨list⟩ := elements
      match list with
      | [first, pid] =>
        cases first with
        | atom name =>
          by_cases ok : name = "ok"
          · subst ok
            simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
            refine ResultRenamed.bind ih fun started started' same => .ok ?_
            simp [same, Term.renameEntries_cons, named]
          · simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at bad ⊢
            split
            · simp_all
            · split
              · simp_all
              · exact bad
        | _ =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at bad ⊢
          first
            | exact bad
            | (split
               · rename_i same; simp_all [Term.rename, Term.mapNames]
               · exact bad)
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at bad ⊢
        first
          | exact bad
          | (split
             · rename_i same; simp_all
             · exact bad)
    | _ =>
      first
        | exact bad
        | (split
           · rename_i same; simp_all [Term.rename, Term.mapNames]
           · exact bad)

/-- A role of a law that renaming keeps: its name and argument, and its
callbacks equivariant. -/
@[expose] def Role.Fixed (ρ : Renaming) (role : Role) : Prop :=
  role.name.rename ρ = role.name ∧ role.argument.rename ρ = role.argument ∧ role.callbacks.Equivariant ρ

/-- A server member of a law that renaming keeps: its name, module and
argument, and its callbacks equivariant. -/
@[expose] def Member.Fixed (ρ : Renaming) : Member → Prop
  | .genServer server => server.Fixed ρ
  | .genStatem server =>
    server.name.rename ρ = server.name ∧ server.module.rename ρ = server.module ∧
      server.argument.rename ρ = server.argument ∧ server.callbacks.Equivariant ρ

theorem startMembers.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) :
    ∀ members : List Member, (∀ member ∈ members, member.Fixed ρ) →
      ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
        (startMembers dispatcher members) (startMembers dispatcher members)
  | [], _ => .ok rfl
  | member :: rest, fixed => by
    have ih := startMembers.equivariant owner dispatcher dispatching rest
      fun member inside => fixed member (List.mem_cons_of_mem _ inside)
    have hMember := fixed member List.mem_cons_self
    have step : ∀ {m : Result}, Rel ρ owner m m → member.name.rename ρ = member.name →
        ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
          (do
            match ← m with
            | .tuple ⟨[.atom "ok", pid]⟩ => do
              let started ← startMembers dispatcher rest
              .ok ((member.name, pid) :: started)
            | returned => .error (.error (.tuple #[.atom "badmatch", returned])))
          (do
            match ← m with
            | .tuple ⟨[.atom "ok", pid]⟩ => do
              let started ← startMembers dispatcher rest
              .ok ((member.name, pid) :: started)
            | returned => .error (.error (.tuple #[.atom "badmatch", returned]))) := by
      intro m starts named
      refine ResultRenamed.bind starts fun returned returned' same => ?_
      subst same
      simp only [rename_term]
      have bad : ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
          (.error (.error (.tuple #[.atom "badmatch", returned])))
          (.error (.error (.tuple #[.atom "badmatch", returned.rename ρ]))) :=
        ResultRenamed.error (ρ := ρ) (owner := owner) (.error (.tuple #[.atom "badmatch", returned]))
      cases returned with
      | tuple elements =>
        obtain ⟨list⟩ := elements
        match list with
        | [first, pid] =>
          cases first with
          | atom name =>
            by_cases ok : name = "ok"
            · subst ok
              simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
              refine ResultRenamed.bind ih fun started started' same => .ok ?_
              simp [same, Term.renameEntries_cons, named]
            · simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at bad ⊢
              split
              · simp_all
              · split
                · simp_all
                · exact bad
          | _ =>
            simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at bad ⊢
            first
              | exact bad
              | (split
                 · rename_i same; simp_all [Term.rename, Term.mapNames]
                 · exact bad)
        | [] | [_] | _ :: _ :: _ :: _ =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at bad ⊢
          first
            | exact bad
            | (split
               · rename_i same; simp_all
               · exact bad)
      | _ =>
        first
          | exact bad
          | (split
             · rename_i same; simp_all [Term.rename, Term.mapNames]
             · exact bad)
    unfold startMembers
    dsimp only
    cases member with
    | genServer server =>
      obtain ⟨named, moduled, argued, equivariant⟩ := hMember
      have starts := GenServer.start.equivariant owner dispatcher dispatching server.module server.callbacks
        equivariant server.argument
      rw [moduled, argued] at starts
      exact step starts named
    | genStatem server =>
      obtain ⟨named, moduled, argued, equivariant⟩ := hMember
      have starts := GenStatem.start.equivariant owner dispatcher dispatching server.module server.callbacks
        equivariant server.argument
      rw [moduled, argued] at starts
      exact step starts named

theorem spawnRole.equivariant {ρ : Renaming} (owner : PID) (role : Role) (fixed : role.Fixed ρ) (servers : Term)
    (turns : Nat) (unlimited : Bool) :
    ∀ count, ResultRenamed ρ owner (fun pids pids' => pids' = pids.map ρ.name)
      (spawnRole role servers turns unlimited count)
      (spawnRole role (servers.rename ρ) turns unlimited count)
  | 0 => .ok rfl
  | count + 1 => by
    obtain ⟨named, argued, equivariant⟩ := fixed
    unfold spawnRole
    refine .schedule {} (fun child => ?_) fun pid => ?_
    · have := Client.run.equivariant equivariant child servers role.argument turns unlimited
      rw [argued] at this
      exact this
    · exact ResultRenamed.bind (spawnRole.equivariant owner role ⟨named, argued, equivariant⟩ servers turns
        unlimited count) fun pids pids' same => .ok (by simp [same])

theorem spawnRoles.equivariant {ρ : Renaming} (owner : PID) (servers : Term) (turns instances : Nat)
    (unlimited : Bool) :
    ∀ roles : List Role, (∀ role ∈ roles, role.Fixed ρ) →
      ResultRenamed ρ owner (fun spawned spawned' => spawned' = spawned.map fun entry => (entry.1, entry.2.map ρ.name))
        (spawnRoles servers turns instances unlimited roles)
        (spawnRoles (servers.rename ρ) turns instances unlimited roles)
  | [], _ => .ok rfl
  | role :: rest, fixed => by
    unfold spawnRoles
    have named := (fixed role List.mem_cons_self).1
    refine ResultRenamed.bind (spawnRole.equivariant owner role (fixed role List.mem_cons_self) servers turns
      unlimited instances) fun pids pids' same => ?_
    refine ResultRenamed.bind (spawnRoles.equivariant owner servers turns instances unlimited rest
      fun role inside => fixed role (List.mem_cons_of_mem _ inside)) fun spawned spawned' same' => .ok ?_
    simp [same, same']

theorem serverPids_rooted (names : List Term) : RootChildren (serverPids names) := by
  intro role inside pid member
  simp only [serverPids, List.mem_map] at inside
  obtain ⟨⟨name, index⟩, -, rfl⟩ := inside
  simp only [List.mem_singleton] at member
  exact ⟨index, member⟩

theorem clientPids_rooted (count : Nat) (roles : List Term) (instances : Nat) :
    RootChildren (clientPids count roles instances) := by
  intro role inside pid member
  simp only [clientPids, List.mem_map] at inside
  obtain ⟨⟨name, index⟩, -, rfl⟩ := inside
  simp only [List.mem_map] at member
  obtain ⟨copy, -, rfl⟩ := member
  exact ⟨_, rfl⟩

theorem pidList_rename (ρ : Renaming) (pids : List (Term × List PID)) :
    (pidList pids).rename ρ = pidList (pids.map fun entry => (entry.1, entry.2.map ρ.name)) := by
  simp only [pidList, Concurrent.Kernel.flatMap_eq, Concurrent.Kernel.map_eq, ← GenServer.list_rename,
    Term.renameList_eq, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, Term.rename_pid]

theorem pidList_fixed {ρ : Renaming} (children : ∀ n, ρ.number [] n = n) {pids : List (Term × List PID)}
    (rooted : RootChildren pids) : (pidList pids).rename ρ = pidList pids := by
  rw [pidList_rename]
  congr 1
  conv => rhs; rw [← List.map_id pids]
  refine List.map_congr_left fun entry inside => ?_
  refine Prod.ext rfl ?_
  show List.map ρ.name entry.2 = entry.2
  conv => rhs; rw [← List.map_id entry.2]
  refine List.map_congr_left fun pid member => ?_
  obtain ⟨index, rfl⟩ := rooted entry inside pid member
  show [ρ.number [] index] = [index]
  rw [children]

theorem idle.equivariant (ρ : Renaming) (owner : PID) : Rel ρ owner idle idle := by
  lynx_injected_equivariant

/-- A law's root is related to itself by every renaming that keeps the root's
children, when its servers and roles, and its collector, if any, are kept by
it, and by every renaming when it does not publish, as it then checks no pid
it spawned. -/
theorem root.equivariant {ρ : Renaming} {publishes : Bool} (rootFixed : publishes = false ∨ ∀ n, ρ.number [] n = n)
    (owner : PID)
    (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ) (servers : List Server) (roles : List Role)
    (serversFixed : ∀ server ∈ servers, server.Fixed ρ) (rolesFixed : ∀ role ∈ roles, role.Fixed ρ)
    (turns instances : Nat) (unlimited : Bool) (histories : Bool := false)
    (collector : Option GenServer.Collector := none)
    (collected : ∀ found, collector = some found → GenServer.Collector.Equivariant ρ found := by
      intro _ found; cases found) :
    Rel ρ owner (root dispatcher servers roles turns instances publishes unlimited histories collector)
      (root dispatcher servers roles turns instances publishes unlimited histories collector) := by
  unfold root
  simp only [Concurrent.Kernel.map_eq]
  -- The servers that record their states keep what the law's servers keep.
  have checked : ∀ server ∈ servers.map (fun server : Server => { server with callbacks := { server.callbacks with
      publishes, histories, collector } }), server.Fixed ρ := by
    intro server inside
    simp only [List.mem_map] at inside
    obtain ⟨original, member, rfl⟩ := inside
    obtain ⟨name, module, argument, equivariant⟩ := serversFixed original member
    exact ⟨name, module, argument, equivariant.collected publishes histories collected⟩
  refine ResultRenamed.bind (startServers.equivariant owner dispatcher dispatching _ checked)
    fun started started' same => ?_
  subst same
  have spawns := spawnRoles.equivariant owner (.map started) turns instances unlimited roles rolesFixed
  rw [Term.rename_map] at spawns
  refine ResultRenamed.bind spawns fun spawned spawned' same => ?_
  subst same
  have actualRenamed : Term.tuple #[GenServer.list ((Term.renameEntries ρ started).map (·.2)),
      pidList (spawned.map fun entry => (entry.1, entry.2.map ρ.name))] =
      (Term.tuple #[GenServer.list (started.map (·.2)), pidList spawned]).rename ρ := by
    rw [Term.rename_tuple]
    simp only [Term.renameList_eq, List.map_cons, List.map_nil, ← GenServer.list_rename,
      pidList_rename, Term.renameEntries_eq, List.map_map, Function.comp_def]
  rw [actualRenamed]
  generalize Term.tuple #[GenServer.list (started.map (·.2)), pidList spawned] = actual
  -- Without publishing, the root checks no pids, so any renaming relates it.
  rcases rootFixed with off | children
  · subst off
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact idle.equivariant ρ owner
  have expectedFixed : (Term.tuple #[pidList (serverPids (servers.map fun server : Server => server.name)),
      pidList (clientPids servers.length (roles.map fun role : Role => role.name) instances)]).rename ρ =
      Term.tuple #[pidList (serverPids (servers.map fun server : Server => server.name)),
        pidList (clientPids servers.length (roles.map fun role : Role => role.name) instances)] := by
    simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
      pidList_fixed children (serverPids_rooted _), pidList_fixed children (clientPids_rooted _ _ _)]
  generalize Term.tuple #[pidList (serverPids (servers.map fun server : Server => server.name)),
      pidList (clientPids servers.length (roles.map fun role : Role => role.name) instances)] = expected
    at expectedFixed ⊢
  have condition : Term.equalExact (Term.fuel (actual.rename ρ) expected) (actual.rename ρ) expected =
      Term.equalExact (Term.fuel actual expected) actual expected := by
    conv => lhs; rw [← expectedFixed]
    rw [Term.fuel_rename, Term.equalExact_rename]
  rw [condition]
  split
  · exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])
  · exact idle.equivariant ρ owner

/-- `root.equivariant` generalized to `Member` lists (`GenServer` and/or
`gen_statem`). -/
theorem rootOf.equivariant {ρ : Renaming} {publishes : Bool} (rootFixed : publishes = false ∨ ∀ n, ρ.number [] n = n)
    (owner : PID)
    (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ) (members : List Member) (roles : List Role)
    (membersFixed : ∀ member ∈ members, member.Fixed ρ) (rolesFixed : ∀ role ∈ roles, role.Fixed ρ)
    (turns instances : Nat) (unlimited : Bool) (histories : Bool := false)
    (collector : Option GenServer.Collector := none)
    (collected : ∀ found, collector = some found → GenServer.Collector.Equivariant ρ found := by
      intro _ found; cases found) :
    Rel ρ owner (rootOf dispatcher members roles turns instances publishes unlimited histories collector)
      (rootOf dispatcher members roles turns instances publishes unlimited histories collector) := by
  unfold rootOf
  simp only [Concurrent.Kernel.map_eq]
  have checked : ∀ member ∈ members.map (Member.configure publishes histories collector), member.Fixed ρ := by
    intro member inside
    simp only [List.mem_map] at inside
    obtain ⟨original, member, rfl⟩ := inside
    cases original with
    | genServer server =>
      obtain ⟨name, module, argument, equivariant⟩ := membersFixed (.genServer server) member
      exact ⟨name, module, argument, equivariant.collected publishes histories collected⟩
    | genStatem server =>
      obtain ⟨name, module, argument, equivariant⟩ := membersFixed (.genStatem server) member
      exact ⟨name, module, argument, equivariant.collected publishes histories collected⟩
  refine ResultRenamed.bind (startMembers.equivariant owner dispatcher dispatching _ checked)
    fun started started' same => ?_
  subst same
  have spawns := spawnRoles.equivariant owner (.map started) turns instances unlimited roles rolesFixed
  rw [Term.rename_map] at spawns
  refine ResultRenamed.bind spawns fun spawned spawned' same => ?_
  subst same
  have actualRenamed : Term.tuple #[GenServer.list ((Term.renameEntries ρ started).map (·.2)),
      pidList (spawned.map fun entry => (entry.1, entry.2.map ρ.name))] =
      (Term.tuple #[GenServer.list (started.map (·.2)), pidList spawned]).rename ρ := by
    rw [Term.rename_tuple]
    simp only [Term.renameList_eq, List.map_cons, List.map_nil, ← GenServer.list_rename,
      pidList_rename, Term.renameEntries_eq, List.map_map, Function.comp_def]
  rw [actualRenamed]
  generalize Term.tuple #[GenServer.list (started.map (·.2)), pidList spawned] = actual
  rcases rootFixed with off | children
  · subst off
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact idle.equivariant ρ owner
  have expectedFixed : (Term.tuple #[pidList (serverPids (members.map Member.name)),
      pidList (clientPids members.length (roles.map fun role : Role => role.name) instances)]).rename ρ =
      Term.tuple #[pidList (serverPids (members.map Member.name)),
        pidList (clientPids members.length (roles.map fun role : Role => role.name) instances)] := by
    simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
      pidList_fixed children (serverPids_rooted _), pidList_fixed children (clientPids_rooted _ _ _)]
  generalize Term.tuple #[pidList (serverPids (members.map Member.name)),
      pidList (clientPids members.length (roles.map fun role : Role => role.name) instances)] = expected
    at expectedFixed ⊢
  have condition : Term.equalExact (Term.fuel (actual.rename ρ) expected) (actual.rename ρ) expected =
      Term.equalExact (Term.fuel actual expected) actual expected := by
    conv => lhs; rw [← expectedFixed]
    rw [Term.fuel_rename, Term.equalExact_rename]
  rw [condition]
  split
  · exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])
  · exact idle.equivariant ρ owner

/-- A definition applied to an argument, as a law's root is to the law's
arguments, runs as the definition given the argument. -/
theorem apply_argument {β : Type 1} (definition : Dispatcher → Term → β) (table : Term.FunTable) (depth : Nat)
    (argument : Term) :
    Lynx.apply definition table depth argument = Lynx.apply (fun dispatcher => definition dispatcher argument) table depth :=
  rfl

theorem applyRecording_argument {β : Type 1} (definition : Dispatcher → Term → β) (table : Term.FunTable)
    (depth : Nat) (argument : Term) :
    Lynx.applyRecording definition table depth argument =
      Lynx.applyRecording (fun dispatcher => definition dispatcher argument) table depth :=
  rfl

/-- A definition related to itself under every equivariant dispatcher, run
with a program whose function table's entries are related to their renamings. -/
theorem apply_equivariant {ρ : Renaming} (definition : Dispatcher → Result) (table : Term.FunTable)
    (entries : table.Equivariant ρ)
    (relates : ∀ dispatcher : Dispatcher, dispatcher.Equivariant ρ → Rel ρ [] (definition dispatcher) (definition dispatcher))
    (depth : Nat) : Rel ρ [] (Lynx.apply definition table depth) (Lynx.apply definition table depth) :=
  relates _ (Dispatcher.ofTable_equivariant entries depth)

/-- `apply_equivariant` for a law whose servers keep their histories. -/
theorem applyRecording_equivariant {ρ : Renaming} (definition : Dispatcher → Result) (table : Term.FunTable)
    (entries : table.Equivariant ρ)
    (relates : ∀ dispatcher : Dispatcher, dispatcher.Equivariant ρ → Rel ρ [] (definition dispatcher) (definition dispatcher))
    (depth : Nat) :
    Rel ρ [] (Lynx.applyRecording definition table depth) (Lynx.applyRecording definition table depth) :=
  relates _ (Dispatcher.ofTable_equivariant entries depth)

end Lynx.Servers

/-! ### What translated code calls -/

namespace Lynx.Equivariance.Library

/-! The servers' functions translated code calls, proven from their
definitions. After this, every function translated code calls has a lemma,
and the kernel can evaluate them but where
`Lynx.Equivariance.Builtins.unexposed` says. -/

lynx_internal_equivariant_remaining unexposed Lynx.Equivariance.Builtins.unexposed

end Lynx.Equivariance.Library

/-- How `lynx_injected_root_equivariant` proves a law's root equivariant (`Lynx.Servers.safely_of_closed`). -/
macro_rules
  | `(tactic| lynx_injected_root_equivariant) => `(tactic| (
  intro ρ children
  -- A law's arguments, which its proof gave values, go into its root.
  try simp only [Lynx.Servers.apply_argument, Lynx.Servers.applyRecording_argument]
  first
    | refine Lynx.Servers.apply_equivariant _ _ ?entries (fun dispatcher dispatching => ?_) _
    | refine Lynx.Servers.applyRecording_equivariant _ _ ?entries (fun dispatcher dispatching => ?_) _
    | fail "lynx_injected_root_equivariant expects the law's computation to be `Lynx.apply f table depth` \
        or `Lynx.applyRecording f table depth`"
  case entries =>
    -- Each entry of the program's function table, related to its renamings.
    repeat' first | exact True.intro | refine ⟨?_, ?_⟩
    all_goals (dsimp only [Lynx.Term.FunEntry.Equivariant]; lynx_injected_equivariant)
  first
    | refine Lynx.Servers.root.equivariant ?rootFixed [] dispatcher dispatching _ _ ?_ ?_ _ _ _ _ _ ?collected
    | refine Lynx.Servers.rootOf.equivariant ?rootFixed [] dispatcher dispatching _ _ ?_ ?_ _ _ _ _ _ ?collected
  case collected =>
    -- The law's collector, if any: its argument is data, and its callbacks
    -- are walked as the servers' are.
    intro found same
    first
      | (cases same; done)
      | (simp only [Option.some.injEq] at same
         subst same
         dsimp only [Lynx.Servers.GenServer.Collector.Equivariant]
         refine ⟨by
             first
               | rfl
               | (simp; done)
               | fail "lynx_injected_root_equivariant: the collector's argument must be data every \
                   renaming keeps: take the law's arguments case by case", ?_, ?_⟩ <;>
           (intro callback found
            first
              | (cases found; done)
              | (simp only [Option.some.injEq] at found
                 subst found
                 intros
                 lynx_injected_equivariant)))
  case rootFixed =>
    -- A root that publishes checks the pids it spawned, so only renamings that
    -- keep every child relate it.
    first
      | exact Or.inr children
      | (refine Or.inr fun n => children n ?_; simp [Lynx.Servers.roleGroups]; done)
      | exact Or.inl rfl
      | fail "lynx_injected_root_equivariant: a root that publishes checks the pids it spawned against those \
          it predicted, so renamings that permute the instances of a role do not relate it"
  all_goals try
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Lynx.Servers.Server.Fixed, Lynx.Servers.Member.Fixed, Lynx.Servers.Role.Fixed]
  repeat' apply And.intro
  all_goals first
    | rfl
    | (simp; done)
    | (intro callback found
       first
         | (cases found; done)
         | (simp only [Option.some.injEq] at found
            subst found
            intros
            lynx_injected_equivariant))
    -- The callbacks a record gives as a list, each walked apart.
    | (simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
       repeat' apply And.intro
       all_goals (intros; lynx_injected_equivariant))))

end

