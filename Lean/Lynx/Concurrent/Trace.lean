module

public import Lynx.Concurrent.Reduction

/-! Readable reports of the runs `Lynx.Concurrent.Kernel.counterexample` finds.

Terms are shown in Erlang syntax. PIDs and references have no Erlang spelling
in the model, so a PID shows its path in the process tree, starting at `<0>`
for the run's first process, and a reference shows the PID that allocated it
followed by its allocation count. -/

public section

namespace Lynx.Concurrent.Kernel

open Lynx

private def path (numbers : List Nat) : String :=
  ".".intercalate ("0" :: numbers.map toString)

private def showPid (pid : PID) : String := s!"<{path pid}>"

private def showReference (reference : List Nat) : String := s!"#Ref<{path reference}>"

private def isAtomStart (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

private def isAtomRest (c : Char) : Bool := c.isAlphanum || c == '_' || c == '@'

private def reserved : List String :=
  ["after", "and", "andalso", "band", "begin", "bnot", "bor", "bsl", "bsr", "bxor",
   "case", "catch", "cond", "div", "else", "end", "fun", "if", "let", "maybe", "not",
   "of", "or", "orelse", "receive", "rem", "try", "when", "xor"]

private def showAtom (name : String) : String :=
  match name.toList with
  | first :: rest =>
      if isAtomStart first && rest.all isAtomRest && !reserved.contains name then name
      else "'" ++ String.join (name.toList.map fun c =>
        if c == '\'' || c == '\\' then s!"\\{c}" else c.toString) ++ "'"
  | [] => "''"

private def showFloat (value : Term.FiniteFloat) : String :=
  toString (Float.ofBits (UInt64.ofNat
    ((if value.negative then 2 ^ 63 else 0) +
      value.exponent.val * 2 ^ 52 + value.fraction.val)))

/-- A bitstring as a quoted string when its bytes are printable ASCII. -/
private def showBitstring (bytes : ByteArray) (lastBits : Fin 8) : String :=
  let values := bytes.toList.map (·.toNat)
  let printable := values.all fun byte => 32 ≤ byte && byte < 127 && byte != 34 && byte != 92
  if lastBits.val == 0 && printable && !values.isEmpty then
    "<<\"" ++ String.ofList (values.map Char.ofNat) ++ "\">>"
  else
    let segments := if lastBits.val == 0 then values.map toString else
      (values.dropLast.map toString) ++
        [s!"{values.getLast! / 2 ^ (8 - lastBits.val)}:{lastBits.val}"]
    "<<" ++ ", ".intercalate segments ++ ">>"

/-- A term in Erlang syntax. -/
private partial def showTerm : Term → String
  | .integer value => toString value
  | .float value => showFloat value
  | .atom name => showAtom name
  | .reference reference _ => showReference reference
  | .function true module name arity _ => s!"fun {showAtom module}:{showAtom name}/{arity}"
  | .function false module name arity _ => s!"#Fun<{module}.{name}.{arity}>"
  | .pid pid => showPid pid
  | .tuple elements => "{" ++ ", ".intercalate (elements.toList.map showTerm) ++ "}"
  | .map pairs =>
      -- An update puts its entry first, ahead of the one it replaces.
      let pairs := pairs.foldl (fun (kept : List (Term × Term)) (key, value) =>
        if kept.any fun (other, _) => Term.equalExact (Term.fuel key other) key other then kept
        else kept ++ [(key, value)]) []
      "#{" ++ ", ".intercalate (pairs.map fun (key, value) => s!"{showTerm key} => {showTerm value}") ++ "}"
  | .nil => "[]"
  | .cons head tail =>
      let rec elements : Term → List String × Option String
        | .nil => ([], none)
        | .cons head tail =>
            let (rest, improper) := elements tail
            (showTerm head :: rest, improper)
        | other => ([], some (showTerm other))
      let (rest, improper) := elements tail
      let shown := ", ".intercalate (showTerm head :: rest)
      match improper with
      | none => s!"[{shown}]"
      | some tail => s!"[{shown} | {tail}]"
  | .bitstring bytes lastBits _ => showBitstring bytes lastBits

private def showReply (reply : Option Term) : String :=
  match reply with
  | some reply => showTerm reply
  | none => "nothing yet"

private def showRequest (processId : PID) (reply : Option Term) : Request → String
  | .monitor target alias =>
      let kind := if alias then "monitors with an alias" else "monitors"
      s!"{showPid processId} {kind} {showPid target}, getting {showReply reply}"
  | .demonitor reference flush _ =>
      let how := if flush then "demonitors and flushes" else "demonitors"
      match reply with
      | some (.atom "true") => s!"{showPid processId} {how} {showReference reference}, which was active"
      | _ => s!"{showPid processId} {how} {showReference reference}, which was inactive"
  | .link target => s!"{showPid processId} links to {showPid target}, getting {showReply reply}"
  | .unlink target => s!"{showPid processId} unlinks from {showPid target}"
  | .exit target reason _ =>
      s!"{showPid processId} sends exit signal {showTerm reason} to {showPid target}"
  | .trapExit enabled => s!"{showPid processId} sets trap_exit to {enabled}"
  | .alive target =>
      match reply with
      | some reply => s!"{showPid processId} checks whether {showPid target} is alive: {showTerm reply}"
      | none => s!"{showPid processId} asks whether {showPid target} is alive"
  | .processInfo target =>
      match reply with
      | some reply => s!"{showPid processId} reads whether {showPid target} is alive: {showTerm reply}"
      | none => s!"{showPid processId} reads whether {showPid target} is alive"
  | .record recorded => s!"{showPid processId} records its state {showTerm recorded}"
  | .choose _ => s!"{showPid processId} chooses {showReply reply}"
  | .iterate _ argument => s!"{showPid processId} starts a turn of its loop with {showTerm argument}"
  | .sendAlias alias message =>
      s!"{showPid processId} sends {showTerm message} to alias {showReference alias}"
  | .startTimer destination message _ =>
      s!"{showPid processId} starts timer {showReply reply} sending {showTerm message} to {showPid destination}"
  | .cancelTimer reference =>
      s!"{showPid processId} cancels timer {showReference reference}, getting {showReply reply}"
  | .dropTimer reference =>
      s!"{showPid processId} cancels timer {showReference reference} without asking what was left"
  | .persistentGet key =>
      match reply with
      | some (.cons value .nil) => s!"{showPid processId} reads persistent term {showTerm key}: {showTerm value}"
      | _ => s!"{showPid processId} finds no persistent term {showTerm key}"
  | .persistentPut key value _ =>
      match reply with
      | some (.atom "badarg") =>
          s!"{showPid processId} finds persistent term {showTerm key} stored with another value"
      | some _ => s!"{showPid processId} finds persistent term {showTerm key} already {showTerm value}"
      | none => s!"{showPid processId} stages persistent term {showTerm key} as {showTerm value}"
  | .persistentErase key =>
      match reply with
      | some _ => s!"{showPid processId} finds no persistent term {showTerm key} to erase"
      | none => s!"{showPid processId} stages erasing persistent term {showTerm key}"
  | .persistentAwait => s!"{showPid processId} resumes after its persistent term update"
  | .atomicsNew signed size =>
      s!"{showPid processId} creates {if signed then "signed" else "unsigned"} atomics of size {size}: {showReply reply}"
  | .atomics reference op =>
      let array := showReference reference
      let shown := match op with
        | .get index => s!"reads atomic {index} of {array}"
        | .put index value => s!"puts {value} in atomic {index} of {array}"
        | .add index increment _ => s!"adds {increment} to atomic {index} of {array}"
        | .exchange index value => s!"exchanges atomic {index} of {array} for {value}"
        | .compareExchange index expected desired =>
            s!"compares atomic {index} of {array} with {expected} to exchange for {desired}"
        | .info => s!"reads the information of atomics {array}"
      match reply with
      | some (.cons value .nil) => s!"{showPid processId} {shown}, getting {showTerm value}"
      | _ => s!"{showPid processId} {shown}, raising badarg"
  | .etsNew name type access heir =>
      let type := match type with
        | .set => "set"
        | .bag => "bag"
        | .duplicateBag => "duplicate_bag"
      let access := match access with
        | .«public» => "public"
        | .«protected» => "protected"
        | .«private» => "private"
      let heir := match heir with
        | some (pid, _) => s!" with heir {showPid pid}"
        | none => ""
      s!"{showPid processId} creates ETS {access} {type} {name}{heir}: {showReply reply}"
  | .ets reference op =>
      let table := showReference reference
      let shown := match op with
        | .insert objects => s!"inserts {objects.length} objects in {table}"
        | .lookup key => s!"looks up {showTerm key} in {table}"
        | .lookupElement key position => s!"looks up element {position} of {showTerm key} in {table}"
        | .insertNew objects => s!"inserts {objects.length} new objects in {table}"
        | .updateElement key _ => s!"updates elements of {showTerm key} in {table}"
        | .updateCounter key _ _ => s!"updates counters of {showTerm key} in {table}"
        | .delete key => s!"deletes {showTerm key} from {table}"
        | .replaceRow expected proposal => s!"replaces {showTerm expected} with {showTerm proposal} in {table}"
        | .deleteObject object => s!"deletes {showTerm object} from {table}"
        | .protect access heir =>
            let access := match access with
              | some .«public» => [s!"makes {table} public"]
              | some .«protected» => [s!"makes {table} protected"]
              | some .«private» => [s!"makes {table} private"]
              | none => []
            let heir := match heir with
              | some (some (pid, _)) => [s!"names {showPid pid} heir of {table}"]
              | some none => [s!"leaves {table} without an heir"]
              | none => []
            match access ++ heir with
            | [] => s!"sets the options of {table}"
            | shown => " and ".intercalate shown
        | .drop => s!"deletes table {table}"
      match reply with
      | some (.cons value .nil) => s!"{showPid processId} {shown}, getting {showTerm value}"
      | _ => s!"{showPid processId} {shown}, raising badarg"
  | .etsGiveAway reference target gift =>
      let shown := s!"gives table {showReference reference} to {showPid target} with {showTerm gift}"
      match reply with
      | some (.cons _ .nil) => s!"{showPid processId} {shown}"
      | _ => s!"{showPid processId} {shown}, raising badarg"

/-- A process handling a signal from its queue. -/
private def showHandle (receiver : PID) (entry : Entry) : String :=
  let receiver := showPid receiver
  let source := if entry.source == clock then "the timer service" else showPid entry.source
  match entry.signal with
  | .message message => s!"{receiver} takes {showTerm message} from {source} into its mailbox"
  | .aliasMessage alias message =>
      s!"{receiver} handles {showTerm message} from {source} through alias {showReference alias}"
  | .exit reason true _ => s!"{receiver} handles exit signal {showTerm reason} from linked {source}"
  | .exit reason false _ => s!"{receiver} handles exit signal {showTerm reason} from {source}"
  | .link => s!"{receiver} is linked by {source}"
  | .unlink _ => s!"{receiver} is unlinked by {source}"
  | .unlinkAck _ => s!"{receiver} gets the unlink acknowledgement from {source}"
  | .monitor reference => s!"{receiver} is monitored by {source} with {showReference reference}"
  | .down reference reason =>
      s!"{receiver} handles DOWN for {showReference reference} from {source} with {showTerm reason}"
  | .isAlive => s!"{receiver} answers {source} that it is alive"
  | .reply value => s!"{receiver} gets the answer {showTerm value} from {source}"
  | .flush => s!"{receiver} has handled the signals queued before"

/-- One step of a run, or `none` for environment accesses, recorded states,
and a process starting to choose, which other processes cannot observe. -/
private def showStep : Event → Option String
  | .internal _ | .request _ (.record _) _ | .request _ (.choose _) none | .request _ (.iterate ..) _ => none
  | .monitorSend .. => none
  | .spawn parent child => some s!"{showPid parent} spawns {showPid child}"
  | .send sender receiver message =>
      some s!"{showPid sender} sends {showTerm message} to {showPid receiver}"
  | .receive receiver _ message => some s!"{showPid receiver} receives {showTerm message}"
  | .timeout processId => some s!"{showPid processId} times out waiting for a message"
  | .exit processId reason => some s!"{showPid processId} exits with {showTerm reason}"
  | .request processId query reply => some (showRequest processId reply query)
  | .handle receiver entry => some (showHandle receiver entry)
  | .phase processId => some s!"{showPid processId}, which ended, signals its links, watchers or requesters, or gives a table to its heir or deletes it"
  | .unpark processId => some s!"{showPid processId}'s monitor signal is sent"
  | .fire reference => some s!"timer {showReference reference} fires"
  | .commit owner => some s!"the persistent term update of {showPid owner} becomes visible"

/-- The lines of one step of a run: those of `showStep`, and for a monitor
taken with the send after it, a line for each. -/
private def showEvent : Event → List String
  | .monitorSend sender receiver alias reference message =>
      [showRequest sender (some reference) (.monitor receiver alias),
        s!"{showPid sender} sends {showTerm message} to {showPid receiver}"]
  | event => (showStep event).toList

private def showException : Exception → String
  | .error reason => s!"raises error {showTerm reason}"
  | .throw value => s!"throws {showTerm value}"
  | .exit reason => s!"exits with {showTerm reason}"
  | .exhausted => "does not return"

private def showOutcome : Outcome Term → String
  | .ok value => s!"returns {showTerm value}"
  | .error exception => showException exception
  | .deadlock => "deadlocks"

/-- Describe how a configuration without steps ends: the outcome once every
process ended, and otherwise the root's result, if it ended, and the processes
left, with those whose loop ran out of turns (`Task.idle`), and the states
processes published last, if any. -/
private def showFinal (config : Config Term) : String :=
  match config, config.outcome with
  | .running state tasks finished false, .deadlock =>
      let left := ", ".intercalate (tasks.map fun (processId, _) => showPid processId)
      let ending := match finished with
        | some (.ok value) => s!"returns {showTerm value} but leaves {left} blocked"
        | some (.error exception) => s!"{showException exception} but leaves {left} blocked"
        | none => s!"leaves {left} blocked"
      let idle := tasks.filterMap fun (processId, task) => if task.idle then some (showPid processId) else none
      let ending := match idle with
        | [] => ending
        | [one] => s!"{ending}, {one} waiting forever as its loop ran out of turns (a server's loop has as \
            many as the call depth)"
        | _ => s!"{ending}, {", ".intercalate idle} waiting forever as their loops ran out of turns (a \
            server's loop has as many as the call depth)"
      -- What a server's invariant rejected is shown on its own (`showRejected`).
      let read := state.published.filter fun
        | (_, .tuple ⟨[.atom "lynx_rejected", _, _, _]⟩) => false
        | _ => true
      if read.isEmpty then ending else
      let published := ", ".intercalate (read.map fun (processId, published) =>
        s!"{showPid processId} => {showTerm published}")
      s!"{ending}, with these states published last, which the law's checks read: {published}"
  | _, outcome => showOutcome outcome

/-- Whether a failing run ends because something did not return: its outcome,
or a process that exited from it. -/
private def stopped (events : List Event) : Failure Term → Bool
  | .rejected last =>
    (match last.outcome with | .error .exhausted => true | _ => false) ||
      events.any fun | .exit _ (.atom "exhausted") => true | _ => false
  | .unfinished => false

/-- What the invariants of a law's servers rejected in a failing run: for each
server that keeps its history and ended with `{lynx_invariant, Value}`, the
state, history and events it published as it ended
(`Lynx.Servers.GenServer.rejectedRecord`). -/
private def showRejected (events : List Event) : Failure Term → List String
  | .rejected (.running state ..) =>
    events.filterMap fun
      | .exit processId (.tuple ⟨[.atom "lynx_invariant", value]⟩) =>
        match find? (fun (published : PID × Term) => published.1 == processId) state.published with
        | some (_, .tuple ⟨[.atom "lynx_rejected", rejected, history, collected]⟩) =>
          let after := match collected with
            | .nil => "as it started"
            | _ => s!"after the events {showTerm collected}"
          some s!"The invariant of {showPid processId} returned {showTerm value} {after}, with state \
            {showTerm rejected} and history {showTerm history}"
        | _ => none
      | _ => none
  | _ => []

/-- Describe a failing run, with one line per observable step, what the
invariants of its servers rejected, and, when it did not return, why the runs
the search explored did not, if it knows. -/
private def describe (depth : Nat) (found : Option (List Event × Failure Term))
    (reasons : Array String) : Option String :=
  found.map fun (events, failure) =>
    let header := match failure with
      | .rejected last => s!"Found a schedule where the program {showFinal last}:"
      | .unfinished => s!"Found a schedule that takes more than {depth} steps; increase the depth:"
    let steps := events.flatMap showEvent
    let numbered := (List.range steps.length).zip steps |>.map fun (index, step) =>
      s!"  {index + 1}. {step}"
    let because := if reasons.isEmpty || !stopped events failure then [] else
      "Runs explored did not return because:" :: reasons.toList.map (s!"  - {·}")
    "\n".intercalate (header :: numbered ++ showRejected events failure ++ because)

/-- Describe the first run that `check` rejects, if any, with one line
per observable step. -/
def report (accept : Config Term → Bool) (depth : Nat) (config : Config Term) : Option String :=
  describe depth (counterexample accept depth config) #[]

/-- `report`, also saying why the runs the search explored did not return, as
compiled code records with `Exception.exhaustedBy`. -/
unsafe def reportWithReasons (accept : Config Term → Bool) (depth : Nat) (config : Config Term) :
    Option String :=
  unsafeBaseIO do
    let depth ← Exception.forgetReasons depth
    let found := counterexample accept depth config
    let reasons ← Exception.reasonsAfter found
    pure (describe depth found reasons)

end Lynx.Concurrent.Kernel
