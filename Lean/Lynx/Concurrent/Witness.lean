module

public import Lynx.Concurrent.Memo

/-! Searching for a run that ends in an accepted configuration. The search
follows the runs `check` follows, one of those that differ only in the order
of steps that commute, taking alone a step every run can take first
(`checkSleep`), and skips a configuration from which it found no such run
before with fewer steps asleep, as `checkMemo` does. The runs `check` follows
end in every configuration without steps that some run ends in
(`checkSleep_sound`), so given visits enough the search finds a run when there
is one. It is not trusted: `Config.reaches` follows the schedule it finds
(`reachable_of_schedule`). -/

public section

attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

namespace Lynx.Concurrent.Kernel

/-- The keys of a configuration's steps, in the order of its successors. -/
private def Config.successorKeys : Config α → List Key
  | .start .. => []
  | .running _ _ _ true => []
  | .running state tasks _ false =>
      (splits tasks).flatMap (fun (_, (processId, task), _) =>
        (task.own state processId).map (fun _ => Key.own processId) ++
          (task.handle state processId).map (fun _ => Key.handle processId) ++
          (task.choices state processId).zipIdx.map fun (_, index) => Key.choose processId index) ++
      state.processes.flatMap (fun (processId, _) =>
        (state.exitLinks processId).filterMap (fun target =>
          (state.linkPhase processId target).map fun _ => Key.link processId target) ++
          (match state.phase processId with
            | some _ => [Key.phase processId]
            | none => []) ++
          (state.releases processId).filterMap fun reference =>
            (state.releasePhase processId reference).map fun _ => Key.release processId reference) ++
      tasks.filterMap (fun (processId, _) => (state.process processId).parked.map fun _ => Key.unpark processId) ++
      state.firing.map (fun timer => Key.fire timer.reference) ++
      state.persistent.staged.toList.map fun _ => Key.commit

/-- What the search keeps: the configurations from which it found no run, with
the steps asleep then, and the visits left. -/
private structure Search (α : Type) [DecidableEq α] [Hashable α] where
  failed : Std.HashMap (MemoKey α) (List Key) := {}
  left : Nat

variable [DecidableEq α] [Hashable α]

/-- The search, which fails when it takes a step it cannot name by its
position among the successors. -/
private abbrev Searching (α : Type) [DecidableEq α] [Hashable α] := StateT (Search α) (Except String)

/-- Takes a visit, unless none is left. -/
private def Search.visit : Searching α Bool :=
  modifyGet fun search =>
    if search.left = 0 then (false, search) else (true, { search with left := search.left - 1 })

/-- The first schedule a visit of each item finds. -/
private def firstSchedule (visit : β → Searching α (Option (List Nat))) :
    List β → Searching α (Option (List Nat))
  | [] => pure none
  | item :: rest => do
    match ← visit item with
    | some schedule => return some schedule
    | none => firstSchedule visit rest

/-- A schedule from a running configuration, taking at most `depth` steps,
following the steps not asleep as `checkSleep` does. -/
private partial def witnessCore (accept : Config α → Bool) :
    Nat → List Key → Config α → Hist → Searching α (Option (List Nat))
  | 0, _, _, _ => pure none
  | _ + 1, _, .start .., _ => pure none
  | depth + 1, sleep, config@(.running state tasks finished exhausted), hist => do
    -- A configuration a run reaches always names each process's steps by one key.
    if !config.distinctTasks then return none
    let key := MemoKey.of state tasks hist finished exhausted
    if let some asleep := (← get).failed[key]? then
      if Kernel.all asleep (Kernel.contains sleep ·) then return none
    unless ← Search.visit do return none
    let take (step : Key) (event : Event) (next : Config α) (asleep : List Key) :
        Searching α (Option (List Nat)) := do
      let some schedule ← witnessCore accept depth asleep next (hist.step state tasks step event)
        | return none
      match config.successorKeys.findIdx? (· == step) with
      | some index => return some (index :: schedule)
      | none => throw "the search took a step that is not among the successors"
    let found ← match config.forcedOrSteps with
      | .inl (step, event, next, _) => take step event next sleep
      | .inr [] => pure (if config.successors.isEmpty && accept config then some [] else none)
      | .inr tagged =>
        match Kernel.find? (·.1.chooser.isSome) tagged with
        | some (chosen, _) =>
          firstSchedule (fun (step, event, next, _) => take step event next sleep)
            (tagged.filter (·.1.chooser == chosen.chooser))
        | none =>
          let steps := tagged.map fun (step, event, next, _) => (step, event, next)
          let stays := config.staysAfterDistinct steps
          let rec explore (done : List Key) : List (Key × Event × Config α) → Searching α (Option (List Nat))
            | [] => pure none
            | (step, event, next) :: rest => do
              if Kernel.contains sleep step then explore done rest
              else match ← take step event next (Kernel.filter (stays step next) (Kernel.append sleep done)) with
                | some schedule => return some schedule
                | none => explore (Kernel.append done [step]) rest
          explore [] steps
    if found.isNone then modify fun search => { search with failed := search.failed.insert key sleep }
    return found

/-- A schedule from the start of a run, forgetting the configurations it found
no run from for each running configuration it starts from, as their histories
start there. -/
private def witnessFrom (accept : Config α → Bool) : Nat → Config α → Searching α (Option (List Nat))
  | 0, _ => pure none
  | depth + 1, config@(.start ..) => do
    unless ← Search.visit do return none
    match config.successors with
    | [] => return if accept config then some [] else none
    | successors =>
      firstSchedule (fun ((_, next), index) => return (← witnessFrom accept depth next).map (index :: ·))
        successors.zipIdx
  | depth + 1, config@(.running _ tasks _ _) => do
    modify fun search => { search with failed := {} }
    witnessCore accept (depth + 1) [] config (Hist.initial tasks)

/-- A schedule of a run that ends in an accepted configuration, searching runs
until it has made `budget` visits to configurations, with the visits left, or
why the search failed. A run takes at least one visit a step, so `budget` also
bounds its steps. The search is not trusted: `Config.reaches` checks what it
finds (`reachable_of_schedule`). -/
def witness (accept : Config α → Bool) (budget : Nat) (config : Config α) :
    Except String (Option (List Nat) × Nat) := do
  let (found, search) ← (witnessFrom accept budget config).run { left := budget }
  if let some schedule := found then
    unless config.reaches accept schedule do
      throw "the search found a schedule that does not reach an accepted configuration"
  return (found, search.left)

/-- `witness` for programs returning terms, compiled with Lynx, so that a
search that calls it runs compiled code rather than a copy specialized where it
is called. -/
def witnessTerm (accept : Config Term → Bool) (budget : Nat) (config : Config Term) :
    Except String (Option (List Nat) × Nat) :=
  witness accept budget config

end Lynx.Concurrent.Kernel
