/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Guard
public import Quiver.GuardCycle
public import Quiver.Recognize

/-!
# The soundness of the cycle guard in the non-deterministic mode

The module `Quiver/GuardCycle.lean` proves that the program the cycle guard
refuses never accepts, in the deterministic mode.  The non-deterministic mode
follows *every* internal transition that leaves a state, and not only the
first one, and so the argument of that module does not apply to it: the
closure of a state there is a frontier of paths, and not a single state.

The argument of this module is the same, with the frontier in place of the
state.  A cycle among the internal transitions that the rules cannot break
gives a chain of states, every one of which has an internal successor among
the states of the chain.  The frontier of the non-deterministic closure
always has a path at one of those states, and that path always has an
internal transition, and so the closure never comes to rest: it expands the
frontier for ever, the budget of the run runs out, and the recognition
returns nothing.

The three parts of the argument are the ones of `Quiver/GuardCycle.lean`:

* the **successor**, which is the target of the first internal transition
  that leaves a state, and which the rewriting does not change, for the rules
  keep the internal transitions of the automaton;

* the **search**, which walks the chain of the states from the start state,
  and which ends in a chain that is closed: every state of it has an
  internal successor among the states of the chain;

* the **closure**, which expands the frontier, and which keeps a path of the
  chain in the frontier it expands into.
-/

namespace Quiver

@[expose] public section

/-! ## The clone of the automaton -/

/--
The clone of an automaton has the same internal transitions: the clone
copies the list of the transitions.
-/
theorem internalTransitions_clone (m : Automaton) :
    internalTransitions (m.clone) = internalTransitions m := by
  cases m with
  | mk s st ac tr c => rfl

/-! ## The chain of the visited states -/

/--
When the search for the cycle finds one, the states it visited form a chain
that is closed: every state of the chain has an internal successor among the
states of the chain.

The chain is the one the search walked, and it holds every state the search
visited, the state the search started at among them.  The chain is not
returned by the search, which returns the cycle alone, and this lemma gives
it.
-/
theorem findCycleFrom_closed : ∀ fuel : Nat, ∀ (m : Automaton) (state : String)
    (path : List String),
    RevChain m (state :: path) →
    ∀ cycle, findCycleFrom fuel m state path = some cycle →
      ∃ chain : List String,
        (∀ x ∈ chain, ∃ y ∈ chain, internalTarget m x = some y) ∧
        (∀ x ∈ (state :: path), x ∈ chain) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih m state path hchain cycle h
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
              obtain ⟨chain, hclosed, hmem⟩ :=
                ih n (by omega) m next (state :: path) hrev cycle h
              refine ⟨chain, hclosed, ?_⟩
              intro z hz
              rcases List.mem_cons.mp hz with hz | hz
              · rw [hz]
                exact hmem state (List.mem_cons_of_mem next (List.mem_cons_self))
              · exact hmem z (List.mem_cons_of_mem next (List.mem_cons_of_mem state hz))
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
              refine ⟨state :: path, hclosed, ?_⟩
              intro x hx
              exact hx

/-! ## The first internal transition -/

/--
The lookup of a transition is the search for the transition that leaves the
state on the label, and the search uses the accessors of the transition.
-/
theorem lookup_eq_find (m : Automaton) (source : String) (label : Label) :
    lookup m source label =
      m.transitions.find? (fun t => t.source == source && t.label == label) := by
  unfold lookup
  congr 1
  funext t
  cases t with
  | mk s l d v => rfl

/--
The head of the filtered list is the element the search finds: the search
finds the first element the predicate holds of, and the filter keeps the
elements the predicate holds of, in the same order.
-/
theorem head_filter_of_find? {α : Type} (p : α → Bool) :
    ∀ (ts : List α) (a : α), ts.find? p = some a → ∃ rest, ts.filter p = a :: rest := by
  intro ts
  induction ts with
  | nil => intro a h; simp [List.find?] at h
  | cons b bs ih =>
      intro a h
      rw [List.find?_cons] at h
      cases hpb : p b with
      | false =>
          have h' : bs.find? p = some a := by
            rw [hpb] at h
            exact h
          obtain ⟨rest, hrest⟩ := ih a h'
          refine ⟨rest, ?_⟩
          rw [List.filter_cons_of_neg (by rw [hpb]; simp)]
          exact hrest
      | true =>
          have ha : a = b := by
            rw [hpb] at h
            exact Option.some.inj h |>.symm
          refine ⟨bs.filter p, ?_⟩
          rw [ha]
          rw [List.filter_cons_of_pos (by simp [hpb])]

/--
The first internal transition that leaves the state of a path is the head of
the internal paths of the path, and it is the transition the lookup of the
automaton finds.
-/
theorem internalPaths_head (fs : FrontierState) (x : String) (t : Transition)
    (hstate : fs.state = x)
    (hlook : lookup fs.automaton x .internal = some t) :
    ∃ rest, internalPaths fs = t :: rest := by
  have hfind : fs.automaton.transitions.find?
      (fun u => u.source == fs.state && u.label == .internal) = some t := by
    rw [← lookup_eq_find fs.automaton fs.state .internal]
    rw [hstate]
    exact hlook
  obtain ⟨rest, hrest⟩ := head_filter_of_find? _ _ _ hfind
  refine ⟨rest, ?_⟩
  unfold internalPaths
  exact hrest

/--
The internal successor of a state: the transition the closure of the state
follows.

The transition leaves the state, it carries the internal marker, it is among
the transitions of the automaton, and its target is the successor of the
state.
-/
theorem internalSucc_exists (m : Automaton) (x y : String)
    (h : internalTarget m x = some y) :
    ∃ t : Transition,
      lookup m x .internal = some t ∧ t.source = x ∧ t.label = .internal ∧
      t.target = y ∧ t ∈ m.transitions := by
  rw [internalTarget_eq_lookup] at h
  obtain ⟨t, ht, htarget⟩ := Option.map_eq_some_iff.mp h
  have hfind : m.transitions.find? (fun u => u.source == x && u.label == .internal) = some t := by
    rw [← lookup_eq_find m x .internal]
    exact ht
  have hp : (t.source == x && t.label == .internal) = true := by
    have hp' := List.find?_some
      (p := fun u => u.source == x && u.label == .internal) (l := m.transitions) (a := t) hfind
    exact hp'
  have hsplit : (t.source == x) = true ∧ (t.label == .internal) = true :=
    Bool.and_eq_true_iff.mp hp
  refine ⟨t, ht, eq_of_beq hsplit.1, eq_of_beq hsplit.2, ?_, ?_⟩
  · exact htarget
  · exact List.mem_of_find?_eq_some hfind

/--
The lookup of an internal transition is the same in two automata that have
the same internal transitions: the lookup finds the first internal transition
that leaves the state, and the internal transitions are the same.
-/
theorem lookup_internal_congr {m₁ m₂ : Automaton}
    (h : internalTransitions m₁ = internalTransitions m₂)
    (x : String) (t : Transition) (hlook : lookup m₁ x .internal = some t) :
    lookup m₂ x .internal = some t := by
  have h1 := findInternal_eq_lookup m₁ x
  have h2 := findInternal_eq_lookup m₂ x
  rw [h] at h1
  exact h2.symm.trans (h1.trans hlook)

/-! ## The step of a path -/

/--
The state a path reaches when it follows a transition, given the result of
the rewrite step: the target of the transition, resolved again in the
automaton the rules leave behind.
-/
def nondetNextOf (res : StepResult) (t : Transition) : String :=
  if res.reresolve = true then
    match lookup res.automaton t.source t.label with
    | some t2 => t2.target
    | none => t.target
  else t.target

/-- The state of the path that followed a transition is the one of
`nondetNextOf`. -/
theorem processTransitionNondet_state_eq (t : Transition) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) :
    (processTransitionNondet t m s b).1.state =
      nondetNextOf (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
        (subject t) t.source m.clone b) t := by
  unfold processTransitionNondet nondetNextOf
  dsimp only
  rfl

/-- The automaton of the path that followed a transition is the one the rules
leave behind. -/
theorem processTransitionNondet_automaton_eq (t : Transition) (m : Automaton)
    (s : Option Strategy) (b : optParam Budget defaultBudget) :
    (processTransitionNondet t m s b).1.automaton =
      (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
        (subject t) t.source m.clone b).automaton := by
  unfold processTransitionNondet
  dsimp only
  rfl

/--
The automaton a path has after it followed a transition keeps the internal
transitions of the automaton the path came from.
-/
theorem processTransitionNondet_preserves (m : Automaton) (s : Option Strategy)
    (t : Transition) (fs : FrontierState)
    (hsound : RulesSound (rulesOfStrategy s))
    (hinv : internalTransitions fs.automaton = internalTransitions m)
    (b : optParam Budget defaultBudget) :
    internalTransitions (processTransitionNondet t fs.automaton s b).1.automaton =
      internalTransitions m := by
  rw [processTransitionNondet_automaton_eq t fs.automaton s b]
  have hpres : internalTransitions
      (rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
        (subject t) t.source (fs.automaton.clone) b).automaton
      = internalTransitions (fs.automaton.clone) :=
    rewriteStep_preserves _ _ _ _ _ _ _ hsound b rfl
  exact hpres.trans ((internalTransitions_clone fs.automaton).trans hinv)

/-! ## The expansion of a path -/

/--
The expansion of a path keeps the internal transitions of the automaton the
path came from.
-/
theorem expandInternally_preserves (m : Automaton) (s : Option Strategy) (fs : FrontierState)
    (hsound : RulesSound (rulesOfStrategy s))
    (hinv : internalTransitions fs.automaton = internalTransitions m)
    (b : optParam Budget defaultBudget) :
    ∀ fs' ∈ (expandInternally fs s b).1, internalTransitions fs'.automaton = internalTransitions m := by
  intro fs' hmem
  have hexp : (expandInternally fs s b).1 =
      match internalPaths fs with
      | [] => [fs]
      | ts => (ts.map fun u => processTransitionNondet u fs.automaton s b).map Prod.fst := by
    unfold expandInternally
    dsimp only
    cases hts : internalPaths fs <;> rfl
  rw [hexp] at hmem
  cases hts : internalPaths fs with
  | nil =>
      rw [hts] at hmem
      have hfst : fs' = fs := by simpa using hmem
      rw [hfst]
      exact hinv
  | cons u us =>
      rw [hts] at hmem
      obtain ⟨a, ha, hfst⟩ := List.mem_map.mp hmem
      obtain ⟨u0, hu0, hproc⟩ := List.mem_map.mp ha
      have hfst' : fs' = (processTransitionNondet u0 fs.automaton s b).1 := by
        rw [← hproc] at hfst
        exact hfst.symm
      rw [hfst']
      exact processTransitionNondet_preserves m s u0 fs hsound hinv b

/--
The expansion of a path at a state of the chain has a path at the successor
of the state, and every path of it keeps the internal transitions of the
automaton the path came from.

The path follows the first internal transition that leaves the state, and the
rules do not change the internal transitions, and so the path reaches the
target of that transition.
-/
theorem expandInternally_successor (m : Automaton) (s : Option Strategy) (fs : FrontierState)
    (x y : String)
    (hsound : RulesSound (rulesOfStrategy s))
    (hinv : internalTransitions fs.automaton = internalTransitions m)
    (hstate : fs.state = x)
    (htargetsucc : internalTarget m x = some y)
    (b : optParam Budget defaultBudget) :
    ∃ fs' ∈ (expandInternally fs s b).1, fs'.state = y ∧
      internalTransitions fs'.automaton = internalTransitions m := by
  have hsucc : internalTarget fs.automaton x = some y := by
    rw [internalTarget_congr hinv]
    exact htargetsucc
  obtain ⟨t, hlook, hsrc, hlbl, htg, hmem⟩ := internalSucc_exists fs.automaton x y hsucc
  obtain ⟨rest, hrest⟩ := internalPaths_head fs x t hstate hlook
  have hnext : (processTransitionNondet t fs.automaton s b).1.state = y := by
    obtain ⟨res, hres⟩ : ∃ res, rewriteStep (kindOfStrategy s) (limitOfStrategy s)
        (rulesOfStrategy s) (subject t) t.source (fs.automaton.clone) b = res := ⟨_, rfl⟩
    have hinvres : internalTransitions res.automaton = internalTransitions m := by
      have hpres : internalTransitions res.automaton = internalTransitions (fs.automaton.clone) :=
        rewriteStep_preserves _ _ _ _ _ _ _ hsound b hres
      exact hpres.trans ((internalTransitions_clone fs.automaton).trans hinv)
    have hlookres : lookup res.automaton x .internal = some t :=
      lookup_internal_congr (hinv.trans hinvres.symm) x t hlook
    have hstate' : (processTransitionNondet t fs.automaton s b).1.state = nondetNextOf res t := by
      rw [processTransitionNondet_state_eq t fs.automaton s b]
      rw [hres]
    rw [hstate']
    unfold nondetNextOf
    by_cases hr : res.reresolve = true
    · rw [ite_eq_left hr]
      rw [hsrc, hlbl, hlookres]
      exact htg
    · rw [ite_eq_right hr]
      exact htg
  have hexp : (expandInternally fs s b).1 =
      match internalPaths fs with
      | [] => [fs]
      | ts => (ts.map fun u => processTransitionNondet u fs.automaton s b).map Prod.fst := by
    unfold expandInternally
    dsimp only
    cases hts : internalPaths fs <;> rfl
  rw [hexp]
  cases hts : internalPaths fs with
  | nil =>
      rw [hts] at hrest
      simp at hrest
  | cons u us =>
      rw [hts] at hrest
      cases hrest
      have hmemexp : (processTransitionNondet t fs.automaton s b).1 ∈
          ((t :: rest).map fun v => processTransitionNondet v fs.automaton s b).map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨processTransitionNondet t fs.automaton s b, ?_, rfl⟩
        apply List.mem_map.mpr
        exact ⟨t, List.mem_cons_self, rfl⟩
      refine ⟨(processTransitionNondet t fs.automaton s b).1, hmemexp, hnext, ?_⟩
      exact processTransitionNondet_preserves m s t fs hsound hinv b

/-! ## The closure -/

/--
The closure of a frontier never ends, when the frontier has a path at a
state of a closed chain and every path of it keeps the internal transitions
of the automaton.

The path at the state of the chain has an internal transition, and so the
closure moves the frontier; and the expansion of that path has a path at the
successor of the state, which is a state of the chain as well, and so the
frontier keeps a path of the chain.
-/
theorem closeFrontierInternally_none_of_closed (m : Automaton) (s : Option Strategy)
    (hsound : RulesSound (rulesOfStrategy s))
    (chain : List String)
    (hclosed : ∀ x ∈ chain, ∃ y ∈ chain, internalTarget m x = some y)
    (b : optParam Budget defaultBudget) :
    ∀ fuel : Nat, ∀ frontier : List FrontierState,
      (∀ fs ∈ frontier, internalTransitions fs.automaton = internalTransitions m) →
      (∃ fs ∈ frontier, fs.state ∈ chain) →
      closeFrontierInternally fuel frontier s b = none := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih frontier hinv hchain
  cases fuel with
  | zero => rfl
  | succ n =>
      obtain ⟨fs, hfs, hstate⟩ := hchain
      obtain ⟨y, hy, hsucc⟩ := hclosed fs.state hstate
      obtain ⟨t, hlook, hsrc, hlbl, htg, hmem⟩ :=
        internalSucc_exists fs.automaton fs.state y (by
          rw [internalTarget_congr (hinv fs hfs)]
          exact hsucc)
      have hmemintm : t ∈ internalTransitions m := by
        have hmemfilter : t ∈ internalTransitions fs.automaton := by
          have hisint : isInternalTransition t = true := by
            unfold isInternalTransition
            rw [hlbl]
            simp
          exact List.mem_filter.mpr ⟨hmem, hisint⟩
        rw [hinv fs hfs] at hmemfilter
        exact hmemfilter
      have hmemint : t ∈ internalTransitions fs.automaton := by
        rw [hinv fs hfs]
        exact hmemintm
      have hmem' : t ∈ fs.automaton.transitions := (List.mem_filter.mp hmemint).1
      have hp : (t.source == fs.state && t.label == .internal) = true := by
        rw [hsrc, hlbl]
        simp
      have hpath : pathHasInternal fs = true := by
        apply List.any_eq_true.mpr
        exact ⟨t, hmem', hp⟩
      have hfrontier : frontierHasInternal frontier = true := by
        apply List.any_eq_true.mpr
        exact ⟨fs, hfs, hpath⟩
      obtain ⟨fs', hfs', hstate', hinv'⟩ :=
        expandInternally_successor m s fs fs.state y hsound (hinv fs hfs) (by rfl) hsucc b
      have hmemfront : fs' ∈ expandFrontier frontier s b := by
        apply List.mem_flatMap.mpr
        exact ⟨fs, hfs, hfs'⟩
      have hinvfront : ∀ fs'' ∈ expandFrontier frontier s b,
          internalTransitions fs''.automaton = internalTransitions m := by
        intro fs'' hmem''
        obtain ⟨fs0, hfs0, hmem0⟩ := List.mem_flatMap.mp hmem''
        exact expandInternally_preserves m s fs0 hsound (hinv fs0 hfs0) b fs'' hmem0
      have hrec : closeFrontierInternally n (expandFrontier frontier s b) s b = none :=
        ih n (by omega) (expandFrontier frontier s b) hinvfront ⟨fs', hmemfront, hstate' ▸ hy⟩
      unfold closeFrontierInternally
      dsimp only
      rw [ite_eq_left hfrontier]
      rw [hrec]

/-! ## The theorem -/

/--
The non-deterministic recognition never ends when the closure of the frontier
never ends.
-/
theorem recognizeNondetAux_none_of_closure : ∀ (fuel : Nat) (input : List String)
    (frontier : List FrontierState) (s : Option Strategy) (b : optParam Budget defaultBudget),
    (∀ fuel', closeFrontierInternally fuel' frontier s b = none) →
    recognizeNondetAux fuel input frontier s b = none := by
  intro fuel input frontier s b h
  cases fuel with
  | zero => rfl
  | succ n =>
      simp only [recognizeNondetAux]
      rw [h (n + 1)]

/--
The guard refuses a program, and then the program never accepts, in the
non-deterministic mode.

The guard refuses the program when the rules of the active strategy may not
rewrite an internal transition, and when the internal transitions of the
automaton have a cycle the closure of the start state follows.  The rules
keep the internal transitions of the automaton, and so the closure of the
start state never ends, and the recognition of the program never ends.
-/
theorem recognizeNondet_none_of_cycle (input : List String) (m : Automaton) (s : Option Strategy)
    (cycle : List String)
    (hcheck : checkEpsilonCycles m (rulesOfStrategy s) = some cycle)
    (b : optParam Budget defaultBudget) :
    recognizeNondet input m s b = none := by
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
    have hfind : findCycleFrom (cycleSearchFuel m) m m.start [] = some cycle := by
      simpa [findEpsilonCycle] using hcycle
    obtain ⟨chain, hclosed, hmem⟩ :=
      findCycleFrom_closed (cycleSearchFuel m) m m.start [] (RevChain.one m.start) cycle hfind
    have hstart : m.start ∈ chain := hmem m.start (by simp)
    have hclosure : ∀ (fuel' : Nat) (frontier : List FrontierState),
        (∀ fs ∈ frontier, internalTransitions fs.automaton = internalTransitions m) →
        (∃ fs ∈ frontier, fs.state ∈ chain) →
        closeFrontierInternally fuel' frontier s b = none :=
      closeFrontierInternally_none_of_closed m s hsound chain hclosed b
    have hclose : ∀ (fuel' : Nat),
        closeFrontierInternally fuel' [{state := m.start, automaton := m.clone}] s b = none := by
      intro fuel'
      exact hclosure fuel' _ (by
        intro fs hfs
        simp only [List.mem_singleton] at hfs
        rw [hfs]
        exact internalTransitions_clone m) ⟨{state := m.start, automaton := m.clone},
          List.mem_singleton_self _, hstart⟩
    unfold recognizeNondet
    exact recognizeNondetAux_none_of_closure b.maxSteps input
      [{state := m.start, automaton := m.clone}] s b hclose

/--
The guard refuses a program, and then the program never accepts, in either
mode.
-/
theorem guard_refusal_never_accepts (input : List String) (m : Automaton) (s : Option Strategy)
    (cycle : List String)
    (hcheck : checkEpsilonCycles m (rulesOfStrategy s) = some cycle)
    (b : optParam Budget defaultBudget) :
    recognize input m s b = none ∧ recognizeNondet input m s b = none := by
  constructor
  · exact recognize_none_of_cycle input m s cycle hcheck b
  · exact recognizeNondet_none_of_cycle input m s cycle hcheck b

end

end Quiver
