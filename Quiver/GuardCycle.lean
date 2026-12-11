/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.GuardClauses

/-!
# The soundness of the cycle guard

This module proves the theorem the cycle guard of `Quiver/Guard.lean` rests on:

> When the guard of a program refuses it, because the internal transitions of
> its automaton contain a cycle that the rules cannot break, the program never
> accepts.

The proof has three parts.

* The **successor**.  The state the closure of a state moves to is the target
  of the first internal transition that leaves it, and that is what the lookup
  of the automaton returns.  The successor depends on the internal transitions
  of the automaton alone, and so it is the same before and after the rules
  have run, as long as the rules do not touch the internal transitions.

* The **search**.  The search for the cycle follows the internal transitions
  from the start state, and so it visits a path of states every one of which
  has an internal successor among the states of the path.  This is the
  property that makes the closure of the start state never end.

* The **closure**.  The closure of a state moves to the successor of the
  state, and the rules do not change the internal transitions, and so the
  closure follows the path for ever: it never comes to rest, and the
  recognition of the program never ends.
-/

namespace Quiver

@[expose] public section

/-! ## The successor of a state -/

/--
The first internal transition that leaves a state is the transition the lookup
of the automaton finds.

The statement is the one that relates the search of the cycle, which looks at
the internal transitions of the automaton, to the closure, which looks at the
transitions of the automaton.
-/
theorem findInternal_eq_lookup_aux : ∀ (ts : List Transition) (source : String),
    (ts.filter isInternalTransition).find? (fun t => t.source == source) =
      ts.find? (fun t => match t with | .mk s l _ _ => s == source && l == .internal) := by
  intro ts source
  induction ts generalizing source with
  | nil => rfl
  | cons t ts ih =>
      cases t with
      | mk src lbl dst val =>
          cases hb : isInternalTransition (.mk src lbl dst val) with
          | false =>
              have hlabel : (lbl == .internal) = false := by
                simpa [isInternalTransition] using hb
              show (List.find? (fun t => t.source == source)
                    ((Transition.mk src lbl dst val :: ts).filter isInternalTransition)) =
                (List.find? (fun t => match t with | .mk s l _ _ => s == source && l == .internal)
                  (Transition.mk src lbl dst val :: ts))
              rw [List.filter_cons]
              split
              · next h => exact absurd h (by simp [hb])
              · simp only [List.find?_cons]
                rw [hlabel]
                simp only [Bool.and_false]
                exact ih source
          | true =>
              have hlabel : (lbl == .internal) = true := by
                simpa [isInternalTransition] using hb
              show (List.find? (fun t => t.source == source)
                    ((Transition.mk src lbl dst val :: ts).filter isInternalTransition)) =
                (List.find? (fun t => match t with | .mk s l _ _ => s == source && l == .internal)
                  (Transition.mk src lbl dst val :: ts))
              rw [List.filter_cons]
              split
              · next h =>
                  simp only [List.find?_cons, Transition.source_mk]
                  rw [hlabel]
                  simp only [Bool.and_true]
                  by_cases hs : (src == source) = true
                  · simp only [hs]
                  · simp only [hs]
                    exact ih source
              · next h => exact absurd h (by simp [hb])

/-- The first internal transition that leaves a state is the transition the
lookup of the automaton finds. -/
theorem findInternal_eq_lookup (m : Automaton) (state : String) :
    (internalTransitions m).find? fun t => t.source == state = lookup m state .internal := by
  simp only [internalTransitions, internalOf]
  rw [findInternal_eq_lookup_aux]
  rfl

/-- The state the closure of a state moves to is the target of the transition
the lookup of the automaton finds. -/
theorem internalTarget_eq_lookup (m : Automaton) (state : String) :
    internalTarget m state = (lookup m state .internal).map Transition.target := by
  unfold internalTarget
  rw [findInternal_eq_lookup]
  cases h : lookup m state .internal <;> rfl

/-- The successor of a state is the same in two automata that have the same
internal transitions. -/
theorem internalTarget_congr {m₁ m₂ : Automaton}
    (h : internalTransitions m₁ = internalTransitions m₂) (state : String) :
    internalTarget m₁ state = internalTarget m₂ state := by
  unfold internalTarget
  rw [h]

/-! ## The rules of a strategy -/

/-- The kind of the strategy, when there is one. -/
def kindOfStrategy : Option Strategy → StrategyKind
  | some st => st.kind
  | none => .first

/-- The iteration limit of the strategy, when there is one. -/
def limitOfStrategy : Option Strategy → Nat
  | some st => st.maxIterations
  | none => defaultMaxIterations

/-- The rules a strategy applies, when there is one. -/
def rulesOfStrategy : Option Strategy → List Rule
  | some st => st.rules
  | none => []

/-! ## The step -/

/--
The step of an internal transition moves to the target of the transition, and
it keeps the internal transitions of the automaton.

The target is the one of the transition the lookup finds, and the lookup of
the automaton after the rewrite finds the same transition, because the rules
do not touch the internal transitions.
-/
theorem step_internal_next (m : Automaton) (state : String) (s : Option Strategy)
    (t : Transition)
    (hsound : RulesSound (rulesOfStrategy s))
    (hlook : lookup m state .internal = some t)
    (b : optParam Budget defaultBudget) :
    (step state .internal m s b).nextState = some t.target ∧
      internalTransitions (step state .internal m s b).automaton = internalTransitions m := by
  unfold step
  rw [hlook]
  dsimp only
  show (if (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
        (subject t) state m b).reresolve = true then
      match lookup (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
          (subject t) state m b).automaton state .internal with
      | some t2 => some t2.target
      | none => some t.target
    else some t.target) = some t.target ∧
    internalTransitions (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
      (subject t) state m b).automaton = internalTransitions m
  have hinv : internalTransitions
      (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s) (subject t) state m b).automaton
      = internalTransitions m :=
    rewriteStep_preserves _ _ _ _ _ _ _ hsound b rfl
  constructor
  · by_cases hr : (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
        (subject t) state m b).reresolve = true
    · rw [ite_eq_left hr]
      cases hl : lookup (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
          (subject t) state m b).automaton state .internal with
      | none =>
          rfl
      | some t2 =>
          have h2 : internalTarget m state = some t.target := by
            rw [internalTarget_eq_lookup, hlook]
            rfl
          have h3 : internalTarget (rewriteStep (kindOfStrategy s) (limitOfStrategy s)
              (rulesOfStrategy s) (subject t) state m b).automaton state = internalTarget m state :=
            internalTarget_congr hinv state
          rw [← h3] at h2
          have h4 := internalTarget_eq_lookup (rewriteStep (kindOfStrategy s) (limitOfStrategy s)
            (rulesOfStrategy s) (subject t) state m b).automaton state
          rw [h2, hl] at h4
          simp only [Option.map_some] at h4
          exact h4.symm
    · rw [ite_eq_right hr]
  · exact hinv

/-! ## The chain of the visited states -/

/--
The states that were visited are a chain of internal transitions: every state
of the list but the first has an internal successor, which is the state that
precedes it in the list.

The list is kept in the reverse order of the visit, so that the state the
search stands at is the first of the list.
-/
inductive RevChain (m : Automaton) : List String → Prop where
  | nil : RevChain m []
  | one (x : String) : RevChain m [x]
  | more (x y : String) {rest : List String} (h : internalTarget m y = some x)
      (hrest : RevChain m (y :: rest)) : RevChain m (x :: y :: rest)

/--
Every state of the chain but the first has an internal successor among the
states of the chain.
-/
theorem RevChain.succ_in (m : Automaton) : ∀ (path : List String), RevChain m path →
    ∀ x ∈ path.tail, ∃ y ∈ path, internalTarget m x = some y := by
  intro path hc
  induction hc with
  | nil => intro x hx; simp at hx
  | one x => intro x hx; simp at hx
  | more x y hy hrest ih =>
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst hz
        exact ⟨x, List.mem_cons_self, hy⟩
      · obtain ⟨w, hw, hsucc⟩ := ih z (by simpa using hz)
        exact ⟨w, List.mem_cons_of_mem x hw, hsucc⟩

/-- The name the search finds is among the states of the path. -/
theorem indexOfName_mem : ∀ (path : List String) (name : String) (idx : Nat),
    indexOfName path name = some idx → name ∈ path := by
  intro path
  induction path with
  | nil => intro name idx h; simp [indexOfName] at h
  | cons x xs ih =>
      intro name idx h
      by_cases hb : (x == name) = true
      · have hx : x = name := eq_of_beq hb
        have hidx : 0 = idx := by simpa [indexOfName, hb] using h
        subst hidx
        subst hx
        simp
      · have hrec : (indexOfName xs name).map Nat.succ = some idx := by
          simpa [indexOfName, hb] using h
        cases hm : indexOfName xs name with
        | none => simp [hm] at hrec
        | some k =>
            have hk : k + 1 = idx := by simpa [hm] using hrec
            have hmem := ih name k hm
            simp [hmem]

/-! ## The closure -/

/--
The closure of a state never ends, when the closure of its successor never
ends.

The closure follows the *first* internal transition that leaves the state,
which is the transition the lookup of the automaton returns, and so it moves
to the target of that transition, and it ends when the closure of the target
ends.
-/
theorem closeInternally_none_of_successor (m : Automaton) (state : String) (s : Option Strategy)
    (fuel : Nat) (t : Transition)
    (hsound : RulesSound (rulesOfStrategy s))
    (hlook : lookup m state .internal = some t)
    (b : optParam Budget defaultBudget)
    (hnext : closeInternally fuel t.target (step state .internal m s b).automaton s b = none) :
    closeInternally (fuel + 1) state m s b = none := by
  have hstep := (step_internal_next m state s t hsound hlook b).1
  show (match lookup m state .internal with
      | none => some (fuel + 1, state, m, [])
      | some _ =>
          let st := step state .internal m s b
          match st.nextState with
          | none => some (fuel + 1, state, st.automaton, st.trace)
          | some next =>
              match closeInternally fuel next st.automaton s b with
              | none => none
              | some (fuel', state', m', tr') =>
                  some (fuel', state', m', st.trace ++ tr'))
      = none
  rw [hlook]
  dsimp only
  simp only [hstep, hnext]

/--
The closure of a state never ends, when every state of the path has an
internal successor among the states of the path.

The closure moves to the successor of the state, and the successor is again a
state of the path, and so the closure never comes to rest.
-/
theorem closeInternally_none_of_closed (m : Automaton) (s : Option Strategy)
    (hsound : RulesSound (rulesOfStrategy s))
    (path : List String)
    (hclosed : ∀ x ∈ path, ∃ y ∈ path, internalTarget m x = some y)
    (b : optParam Budget defaultBudget) :
    ∀ fuel : Nat, ∀ (m' : Automaton), internalTransitions m' = internalTransitions m →
      ∀ x ∈ path, closeInternally fuel x m' s b = none := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih m' hinv x hx
  cases fuel with
  | zero => rfl
  | succ n =>
      obtain ⟨y, hy, hsucc⟩ := hclosed x hx
      have hsucc' : internalTarget m' x = some y := by
        rw [internalTarget_congr hinv]
        exact hsucc
      rw [internalTarget_eq_lookup] at hsucc'
      cases hl : lookup m' x .internal with
      | none => simp [hl] at hsucc'
      | some t =>
          have htarget : t.target = y := by
            simpa [hl, Option.map_some] using hsucc'
          have hstep := step_internal_next m' x s t hsound hl b
          have hinv' : internalTransitions (step x .internal m' s b).automaton = internalTransitions m :=
            hstep.2.trans hinv
          exact closeInternally_none_of_successor m' x s n t hsound hl b
            (ih n (by omega) _ hinv' t.target (htarget ▸ hy))

/-! ## The search -/

/--
When the search for the cycle finds one, the closure of the state it starts
at never ends.

The search follows the internal transitions, and so the states it visits are a
chain of internal transitions: every one of them has an internal successor
among the states that were visited.  When the search finds a cycle, the
successor of the state it stands at is among them as well, and so the closure
follows the chain for ever.
-/
theorem findCycleFrom_spec : ∀ fuel : Nat, ∀ (m : Automaton) (state : String)
    (path : List String) (s : Option Strategy) (b : optParam Budget defaultBudget),
    RevChain m (state :: path) →
    RulesSound (rulesOfStrategy s) →
    ∀ cycle, findCycleFrom fuel m state path = some cycle →
      ∀ (fuel' : Nat) (m' : Automaton), internalTransitions m' = internalTransitions m →
        closeInternally fuel' state m' s b = none := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih m state path s b hchain hsound cycle h
  cases fuel with
  | zero =>
      simp only [findCycleFrom] at h
      simp at h
  | succ n =>
      simp only [findCycleFrom] at h
      cases hnext : internalTarget m state with
      | none =>
          simp only [hnext] at h
          exact absurd h (by simp)
      | some next =>
          simp only [hnext] at h
          cases hidx : indexOfName (state :: path) next with
          | none =>
              simp only [hidx] at h
              have hrev : RevChain m (next :: (state :: path)) :=
                RevChain.more next state hnext hchain
              have hrec := ih n (by omega) m next (state :: path) s b hrev hsound cycle h
              intro fuel' m' hinv
              cases fuel' with
              | zero => rfl
              | succ k =>
                  have htg : internalTarget m' state = some next := by
                    rw [internalTarget_congr hinv]
                    exact hnext
                  rw [internalTarget_eq_lookup] at htg
                  cases hl : lookup m' state .internal with
                  | none => simp [hl] at htg
                  | some t =>
                      have htarget : t.target = next := by
                        simpa [hl, Option.map_some] using htg
                      have hstep := step_internal_next m' state s t hsound hl b
                      have hinv' : internalTransitions
                          (step state .internal m' s b).automaton = internalTransitions m :=
                        hstep.2.trans hinv
                      exact closeInternally_none_of_successor m' state s k t hsound hl b
                        (htarget ▸ hrec k _ hinv')
          | some idx =>
              simp only [hidx] at h
              have hclosed : ∀ x ∈ (state :: path), ∃ y ∈ (state :: path),
                  internalTarget m x = some y := by
                intro x hx
                rcases List.mem_cons.mp hx with hx | hx
                · refine ⟨next, indexOfName_mem (state :: path) next idx hidx, hx ▸ hnext⟩
                · obtain ⟨y, hy, hsucc⟩ :=
                    RevChain.succ_in m (state :: path) hchain x (by simpa using hx)
                  exact ⟨y, hy, hsucc⟩
              intro fuel' m' hinv
              exact closeInternally_none_of_closed m s hsound (state :: path) hclosed b fuel' m' hinv state
                List.mem_cons_self

/-! ## The theorem -/

/--
The guard refuses a program, and then the program never accepts.

The guard refuses the program when the rules of the active strategy may not
rewrite an internal transition, and when the internal transitions of the
automaton have a cycle the closure of the start state follows.  The rules
keep the internal transitions of the automaton, and so the closure of the
start state never ends, and the recognition of the program never ends.

The budget is the budget of the run: the theorem holds for every budget.
-/
theorem recognize_none_of_cycle (input : List String) (m : Automaton) (s : Option Strategy)
    (cycle : List String)
    (hcheck : checkEpsilonCycles m (rulesOfStrategy s) = some cycle)
    (b : optParam Budget defaultBudget) :
    recognize input m s b = none := by
  by_cases hrule : mayRewriteInternalTransition (rulesOfStrategy s) = true
  · unfold checkEpsilonCycles at hcheck
    rw [ite_eq_left hrule] at hcheck
    exact absurd hcheck (by simp)
  · have hnot : ¬ (mayRewriteInternalTransition (rulesOfStrategy s) = true) := hrule
    have hrule' : mayRewriteInternalTransition (rulesOfStrategy s) = false := by
      cases h : mayRewriteInternalTransition (rulesOfStrategy s) with
      | false => rfl
      | true => simp [h] at hnot
    unfold checkEpsilonCycles at hcheck
    rw [ite_eq_right hnot] at hcheck
    have hcycle : findEpsilonCycle m = some cycle := hcheck
    have hsound : RulesSound (rulesOfStrategy s) :=
      rulesSound_of_analysis (rulesOfStrategy s) hrule'
    have hclosure : ∀ (fuel' : Nat) (m' : Automaton),
        internalTransitions m' = internalTransitions m →
          closeInternally fuel' m.start m' s b = none := by
      have hspec := findCycleFrom_spec (cycleSearchFuel m) m m.start [] s b
        (RevChain.one m.start) hsound cycle hcycle
      exact hspec
    cases hb : b.maxSteps with
    | zero =>
        simp [recognize, recognizeAux.eq_def, hb]
    | succ f =>
        have hclose : closeInternally (f + 1) m.start m s b = none :=
          hclosure (f + 1) m rfl
        simp [recognize, recognizeAux.eq_def, hb, hclose]

end

end Quiver
