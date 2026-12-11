/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Eval
public import Quiver.Match
public import Quiver.Render
public import Quiver.Rewrite

/-!
# The recognition of Quiver

This module gives the deterministic step of Algorithm "The deterministic
step", the closure of Algorithm "The closure of a state", the deterministic
recognition of Section "Recognition semantics", and the non-deterministic step,
closure and recognition of the section "Non-deterministic recognition" of the
language reference.

The budget of a run is the fuel of the reference implementation: every
transition the run *follows* consumes one unit of it, and a lookup that finds
no transition consumes none.  The repetitions of a `repeat` strategy are
bounded by the iteration limit of the strategy, and not by the fuel.
-/

namespace Quiver

@[expose] public section

/--
The outcome of a step: the state the run reaches, the automaton after the
step, and the trace of the step.

The state is nothing when the step finds no transition to follow.
-/
structure RunStep where
  /-- The state the run reaches, when there is a transition to follow. -/
  nextState : Option String
  /-- The automaton after the step. -/
  automaton : Automaton
  /-- The trace of the step, in order. -/
  trace : Trace

/--
The deterministic step of Algorithm "The deterministic step": the run looks
for a transition that leaves the given state on the given label, fires the
rules of the strategy against it, and moves to the target the transition
leads to.

The target is resolved again after the rules have run: the rules may have
removed the transition or changed where it leads, and the run follows the
transition as it is after the rewrite.  When the transition is gone, the
run falls back to the target it had before the rewrite.

The budget is the budget of the run: the rules of the strategy spend its
fuel of rewriting, and the evaluation of their terms spends its fuel of
evaluation.
-/
def step (state : String) (label : Label) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : RunStep :=
  match lookup m state label with
  | none => ⟨none, m, [traceStepNull state label]⟩
  | some t =>
      let kind := match s with | some st => st.kind | none => .first
      let limit := match s with | some st => st.maxIterations | none => defaultMaxIterations
      let rules := match s with | some st => st.rules | none => []
      let res := rewriteStep kind limit rules (subject t) state m b
      let lines := if res.reresolve then res.trace else res.trace ++ [traceNoRule]
      let next := if res.reresolve then
          match lookup res.automaton state label with
          | some t2 => some t2.target
          | none => some t.target
        else
          some t.target
      ⟨next, res.automaton, [traceStep state label t] ++ lines⟩

/--
The closure of Algorithm "The closure of a state": the run follows the
internal transitions that leave the state, until there is none left.

The internal moves are compulsory: a state that has an internal transition
does not come to rest before the chain of internal transitions ends.  Each
internal transition is a step of its own, so the rules are consulted on it
and may rewrite it, and each one consumes a unit of the budget.

The result is nothing when the budget is exhausted inside the closure, that
is, when the internal transitions do not come to an end.
-/
def closeInternally : Nat → String → Automaton → Option Strategy →
    optParam Budget defaultBudget → Option (Nat × String × Automaton × Trace)
  | 0, _, _, _, _ => none
  | fuel+1, state, m, s, b =>
      match lookup m state .internal with
      | none => some (fuel+1, state, m, [])
      | some _ =>
          let st := step state .internal m s b
          match st.nextState with
          | none => some (fuel+1, state, st.automaton, st.trace)
          | some next =>
              match closeInternally fuel next st.automaton s b with
              | none => none
              | some (fuel', state', m', tr') =>
                  some (fuel', state', m', st.trace ++ tr')

/-- The loop of the recognition: one symbol at a time. -/
def recognizeLoop : Nat → List String → String → Automaton → Option Strategy →
    optParam Budget defaultBudget → Option (Bool × Trace)
  | 0, _, _, _, _, _ => none
  | _+1, [], state, m, _, _ => some (memString state m.accepting, [])
  | fuel+1, symbol :: input, state, m, s, b =>
      let st := step state (.symbol symbol) m s b
      match st.nextState with
      | none => some (false, st.trace)
      | some next =>
          match closeInternally fuel next st.automaton s b with
          | none => none
          | some (fuel', state', m', tr') =>
              match recognizeLoop fuel' input state' m' s b with
              | none => none
              | some (accepted, tr) => some (accepted, st.trace ++ tr' ++ tr)

/--
The recognition of Section "Recognition semantics": the run reads the input one
symbol at a time, taking the internal transitions before the first symbol
and after every symbol, and the input is accepted when the run comes to
rest in an accepting state.

The result is nothing when the budget of the run is exhausted.
-/
def recognizeAux : Nat → List String → String → Automaton → Option Strategy →
    optParam Budget defaultBudget → Option (Bool × Trace)
  | 0, _, _, _, _, _ => none
  | fuel+1, input, state, m, s, b =>
      match closeInternally (fuel+1) state m s b with
      | none => none
      | some (fuel', state', m', tr') =>
          match recognizeLoop fuel' input state' m' s b with
          | none => none
          | some (accepted, tr) => some (accepted, tr' ++ tr)

/--
The deterministic recognition of a program: the result and the trace of the
run.

The budget is the budget of the run: the number of transitions the run may
follow is its number of steps, the rules spend its fuel of rewriting, and
the evaluation of their terms spends its fuel of evaluation.
-/
def recognize (input : List String) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : Option (Bool × Trace) :=
  recognizeAux b.maxSteps input m.start m s b

/-! ## The non-deterministic recognition -/

/--
One element of a non-deterministic frontier: the current state together with
that path's own automaton clone, so that the insert and remove actions of
one path never leak into another path.
-/
structure FrontierState where
  /-- The state the path is at. -/
  state : String
  /-- The automaton of the path. -/
  automaton : Automaton

/--
Processes one transition of one path: clones the automaton, fires the
applicable rewrite rules on the clone, and returns the next state together
with the mutated automaton and the trace of the step.
-/
def processTransitionNondet (t : Transition) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : FrontierState × Trace :=
  let path := m.clone
  let kind := match s with | some st => st.kind | none => .first
  let limit := match s with | some st => st.maxIterations | none => defaultMaxIterations
  let rules := match s with | some st => st.rules | none => []
  let res := rewriteStep kind limit rules (subject t) t.source path b
  let next := if res.reresolve then
      match lookup res.automaton t.source t.label with
      | some t2 => t2.target
      | none => t.target
    else
      t.target
  let lines := if res.reresolve then res.trace else res.trace ++ [traceNoRule]
  (⟨next, res.automaton⟩, [traceStep t.source t.label t] ++ lines)

/--
The non-deterministic step of Algorithm "The non-deterministic step": for
every state of the frontier, every transition that leaves it on the label is
followed, on a clone of the automaton of the path.

The paths that have no transition to follow die.
-/
def stepNondetAux : List FrontierState → Label → Option Strategy →
    optParam Budget defaultBudget → List FrontierState × Trace
  | [], _, _, _ => ([], [])
  | fs :: rest, label, s, b =>
      let (frontier', tr) := stepNondetAux rest label s b
      let ts := fs.automaton.transitions.filter fun t => t.source == fs.state && t.label == label
      match ts with
      | [] => (frontier', [traceStepNull fs.state label] ++ tr)
      | _ =>
          let rs := ts.map fun t => processTransitionNondet t fs.automaton s b
          (rs.map Prod.fst ++ frontier', rs.flatMap Prod.snd ++ tr)

/-- The non-deterministic step, with its trace. -/
def stepNondet (frontier : List FrontierState) (label : Label) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : List FrontierState × Trace :=
  stepNondetAux frontier label s b

/--
The internal transitions that leave the state of a path, in the order the
automaton keeps them.
-/
def internalPaths (fs : FrontierState) : List Transition :=
  fs.automaton.transitions.filter fun t => t.source == fs.state && t.label == .internal

/--
Expands a path into the paths that follow its internal transitions: the
path itself when it has no internal transition, and one path per internal
transition otherwise.
-/
def expandInternally (fs : FrontierState) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : List FrontierState × Trace :=
  let ts := internalPaths fs
  match ts with
  | [] => ([fs], [])
  | _ =>
      let results := ts.map fun t => processTransitionNondet t fs.automaton s b
      (results.map Prod.fst, results.flatMap Prod.snd)

/-- The paths the frontier expands into: every path follows every internal
transition that leaves its state. -/
def expandFrontier (frontier : List FrontierState) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : List FrontierState :=
  frontier.flatMap fun fs => (expandInternally fs s b).1

/-- The trace of the expansion of the frontier. -/
def traceFrontier (frontier : List FrontierState) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : Trace :=
  frontier.flatMap fun fs => (expandInternally fs s b).2

/-- True when a path has an internal transition that leaves its state. -/
def pathHasInternal (fs : FrontierState) : Bool :=
  fs.automaton.transitions.any fun t => t.source == fs.state && t.label == .internal

/-- True when some path of the frontier has an internal transition. -/
def frontierHasInternal (frontier : List FrontierState) : Bool :=
  frontier.any pathHasInternal

/--
The closure of a frontier: the internal transitions of the paths are
followed, until no path has one left.
-/
def closeFrontierInternally : Nat → List FrontierState → Option Strategy →
    optParam Budget defaultBudget → Option (Nat × List FrontierState × Trace)
  | 0, _, _, _ => none
  | fuel+1, frontier, s, b =>
      let moved := frontierHasInternal frontier
      let expanded := expandFrontier frontier s b
      let tr := traceFrontier frontier s b
      let frontier' := expanded
      if moved then
        match closeFrontierInternally fuel frontier' s b with
        | none => none
        | some (fuel', frontier'', tr') => some (fuel', frontier'', tr ++ tr')
      else some (fuel+1, frontier', tr)

/-- The loop of the non-deterministic recognition: one symbol at a time. -/
def recognizeNondetLoop : Nat → List String → List FrontierState → Option Strategy →
    optParam Budget defaultBudget → Option (Bool × Trace)
  | 0, _, _, _, _ => none
  | _+1, [], frontier, _, _ =>
      some (frontier.any fun fs => memString fs.state fs.automaton.accepting, [])
  | fuel+1, symbol :: input, frontier, s, b =>
      let (next, tr) := stepNondet frontier (.symbol symbol) s b
      match next with
      | [] => some (false, tr)
      | next =>
          match closeFrontierInternally fuel next s b with
          | none => none
          | some (fuel', frontier', tr') =>
              match recognizeNondetLoop fuel' input frontier' s b with
              | none => none
              | some (accepted, tr'') => some (accepted, tr ++ tr' ++ tr'')

/--
The non-deterministic recognition: the frontier advances symbol by symbol,
and the input is accepted when at least one surviving path ends in an
accepting state.
-/
def recognizeNondetAux : Nat → List String → List FrontierState → Option Strategy →
    optParam Budget defaultBudget → Option (Bool × Trace)
  | 0, _, _, _, _ => none
  | fuel+1, input, frontier, s, b =>
      match closeFrontierInternally (fuel+1) frontier s b with
      | none => none
      | some (fuel', frontier', tr') =>
          match recognizeNondetLoop fuel' input frontier' s b with
          | none => none
          | some (accepted, tr) => some (accepted, tr' ++ tr)

/--
The non-deterministic recognition of a program.
-/
def recognizeNondet (input : List String) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : Option (Bool × Trace) :=
  recognizeNondetAux b.maxSteps input [{state := m.start, automaton := m.clone}] s b

end

end Quiver
