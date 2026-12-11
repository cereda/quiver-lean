/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.GuardNondet

/-!
# The agreement of the two modes of recognition

The reference implementation has two modes of recognition: the deterministic
one, which follows the first transition that leaves the current state, and the
non-deterministic one, which follows every transition that leaves it, each on
its own copy of the automaton.

The two modes agree when the automaton of the run is *functional*, that is,
when at most one of its transitions leaves the state the run is at on any
given label: the frontier of the non-deterministic run is then a single path,
and that path follows the transition the deterministic run follows.

The agreement is not a theorem about the mode alone: it is a theorem about the
program, and it needs the rules of the program to keep the automaton
functional along the run.  The module states this as an *invariant* of the
run: a predicate `P` on the state and the automaton of the path, with the two
properties the invariant must have:

* the automaton of the path is functional at the state the path is at;
* the step of the path keeps the invariant.

The theorem of the module is `recognizeNondet_eq_recognize`: the
non-deterministic recognition of a program whose invariant holds is the
deterministic recognition of the program, trace included.

The module `Quiver/NondetAdequate.lean` applies the theorem to the encoded
program of a counter machine.
-/

namespace Quiver

@[expose] public section

/-! ## The clone of the automaton -/

/-- The clone of an automaton is the automaton itself. -/
theorem Automaton.clone_eq (m : Automaton) : m.clone = m := by
  cases m with
  | mk s st ac tr c => rfl

/-! ## The result of the rewrite step of a transition -/

/--
The result of the rewrite step that the non-deterministic mode performs on a
transition: the mode rewrites the transition on a clone of the automaton of
the path, and the clone is the automaton itself.
-/
def stepRes (s : Option Strategy) (t : Transition) (m : Automaton)
    (b : optParam Budget defaultBudget) : StepResult :=
  rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
    (subject t) t.source m.clone b

/-- The result of the rewrite step that the deterministic mode performs on a
transition. -/
def detStepRes (s : Option Strategy) (t : Transition) (state : String) (m : Automaton)
    (b : optParam Budget defaultBudget) : StepResult :=
  rewriteStep (kindOfStrategy s) (limitOfStrategy s) (rulesOfStrategy s)
    (subject t) state m b

/-- The lines the trace of a step holds, given the result of the rewrite. -/
def stepLines (res : StepResult) : Trace :=
  if res.reresolve = true then res.trace else res.trace ++ [traceNoRule]

/-- The state the deterministic mode reaches, given the result of the rewrite. -/
def detNext (res : StepResult) (state : String) (label : Label) (t : Transition) : Option String :=
  if res.reresolve = true then
    match lookup res.automaton state label with
    | some t2 => some t2.target
    | none => some t.target
  else some t.target

/-- The two modes perform the same rewrite on a transition. -/
theorem stepRes_eq (s : Option Strategy) (t : Transition) (m : Automaton)
    (b : optParam Budget defaultBudget) (state : String)
    (hstate : t.source = state) (hclone : m.clone = m) :
    detStepRes s t state m b = stepRes s t m b := by
  unfold detStepRes stepRes
  rw [hclone, hstate]

/-- The non-deterministic mode processes a transition as the definition says. -/
theorem processTransitionNondet_eq (t : Transition) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) :
    processTransitionNondet t m s b =
      (⟨nondetNextOf (stepRes s t m b) t, (stepRes s t m b).automaton⟩,
        [traceStep t.source t.label t] ++ stepLines (stepRes s t m b)) := by
  unfold processTransitionNondet stepRes stepLines nondetNextOf
  rfl

/-- The deterministic mode performs a step as the definition says. -/
theorem step_eq (state : String) (label : Label) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (t : Transition)
    (hlook : lookup m state label = some t) :
    step state label m s b =
      ⟨detNext (detStepRes s t state m b) state label t,
        (detStepRes s t state m b).automaton,
        [traceStep state label t] ++ stepLines (detStepRes s t state m b)⟩ := by
  unfold step detStepRes detNext stepLines
  rw [hlook]
  rfl

/-- The state the two modes reach is the same, when the transition leaves the
state the run is at. -/
theorem detNext_eq (res : StepResult) (state : String) (label : Label) (t : Transition)
    (hstate : t.source = state) (hlabel : t.label = label) :
    detNext res state label t = some (nondetNextOf res t) := by
  unfold detNext nondetNextOf
  cases hr : res.reresolve with
  | false => simp
  | true =>
      rw [hstate, hlabel]
      cases hl : lookup res.automaton state label with
      | none => simp
      | some t2 => simp

/-- The transition the lookup finds leaves the state on the label. -/
theorem lookup_source_label_eq (m : Automaton) (source : String) (label : Label) (t : Transition)
    (hlook : lookup m source label = some t) : t.source = source ∧ t.label = label := by
  have hfind : m.transitions.find? (fun u => u.source == source && u.label == label) = some t := by
    rw [← lookup_eq_find]
    exact hlook
  have hp : (t.source == source && t.label == label) = true :=
    List.find?_some (p := fun u => u.source == source && u.label == label) (a := t)
      (l := m.transitions) hfind
  have hsplit := Bool.and_eq_true_iff.mp hp
  exact ⟨eq_of_beq hsplit.1, eq_of_beq hsplit.2⟩

/--
The two modes agree on the step of a transition: the non-deterministic mode
follows the transition, and the deterministic mode follows it too, reaching
the same state, with the same automaton and the same trace.
-/
theorem processTransitionNondet_eq_step (t : Transition) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (state : String) (label : Label)
    (hlook : lookup m state label = some t) :
    ∃ (next : String) (m' : Automaton) (tr : Trace),
      processTransitionNondet t m s b = (⟨next, m'⟩, tr) ∧
      step state label m s b = ⟨some next, m', tr⟩ := by
  obtain ⟨hsrc, hlbl⟩ := lookup_source_label_eq m state label t hlook
  have hclone : m.clone = m := Automaton.clone_eq m
  have hres : detStepRes s t state m b = stepRes s t m b :=
    stepRes_eq s t m b state hsrc hclone
  refine ⟨nondetNextOf (stepRes s t m b) t, (stepRes s t m b).automaton,
    [traceStep t.source t.label t] ++ stepLines (stepRes s t m b), ?_⟩
  constructor
  · exact processTransitionNondet_eq t m s b
  · rw [step_eq state label m s b t hlook, hres, ← hsrc, ← hlbl]
    rw [detNext_eq (stepRes s t m b) t.source t.label t rfl rfl]

/-! ## Functional automata -/

/--
An automaton is *functional at a state* when at most one of its transitions
leaves that state on any given label.

The deterministic mode of the interpreter follows the first transition that
leaves the current state, and the non-deterministic mode follows every one of
them: the two modes agree when the automaton is functional at the state the
run is at.
-/
def Automaton.functionalAt (m : Automaton) (st : String) : Prop :=
  ∀ label, (m.transitions.filter fun t => t.source == st && t.label == label).length ≤ 1

/-- A list of at most one element is empty, or holds one element. -/
theorem List.length_le_one {α : Type _} :
    ∀ (l : List α), l.length ≤ 1 → l = [] ∨ ∃ x, l = [x] := by
  intro l hlen
  cases l with
  | nil => exact Or.inl rfl
  | cons x rest =>
      cases rest with
      | nil => exact Or.inr ⟨x, rfl⟩
      | cons y rest' =>
          exfalso
          simp only [List.length_cons] at hlen
          omega

/--
The filter of a list that holds at most one element, and that holds an
element, holds that element alone.
-/
theorem List.filter_eq_singleton_of_mem {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (t : α), t ∈ l.filter p → (l.filter p).length ≤ 1 → l.filter p = [t] := by
  intro l t hmem hlen
  rcases List.length_le_one (l.filter p) hlen with h | ⟨x, hx⟩
  · rw [h] at hmem
    simp at hmem
  · rw [hx] at hmem
    have hxt : t = x := by simpa using hmem
    rw [hxt]
    exact hx

/-- The search of the list holds an element that satisfies the predicate only
when the filter of the list does. -/
theorem List.any_eq_true_of_mem_filter {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (t : α), t ∈ l.filter p → l.any p = true := by
  intro l t hmem
  apply List.any_eq_true.mpr
  exact ⟨t, (List.mem_filter.mp hmem).1, (List.mem_filter.mp hmem).2⟩

/-- The search of the list finds nothing when the filter of the list is
empty. -/
theorem List.any_eq_false_of_filter_eq_nil {α : Type _} (p : α → Bool) :
    ∀ (l : List α), l.filter p = [] → l.any p = false := by
  intro l h
  have hnot : ¬ l.any p = true := by
    intro hany
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hany
    have hxm : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, hp⟩
    rw [h] at hxm
    simp at hxm
  exact Bool.of_not_eq_true hnot

/-! ## The lists of transitions -/

/--
The filter of a list is empty when no element of the list satisfies the
predicate.
-/
theorem List.filter_eq_nil_of_forall_not {α : Type _} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, ¬ p x = true) → l.filter p = [] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a rest ih =>
      intro h
      by_cases hp : p a = true
      · exact (h a (List.mem_cons_self) hp).elim
      · rw [List.filter_cons_of_neg hp]
        exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

/--
The filter of the transitions is empty when the lookup of the automaton finds
nothing.
-/
theorem filter_eq_nil_of_lookup_none (m : Automaton) (source : String) (label : Label)
    (hlook : lookup m source label = none) :
    m.transitions.filter (fun t => t.source == source && t.label == label) = [] := by
  have hfind : m.transitions.find? (fun u => u.source == source && u.label == label) = none := by
    rw [← lookup_eq_find]
    exact hlook
  apply List.filter_eq_nil_of_forall_not
  intro x hx hp
  exact (List.find?_eq_none (p := fun u => u.source == source && u.label == label)
    (l := m.transitions)).mp hfind x hx hp

/--
The filter of the transitions of a functional automaton holds the transition
the lookup of the automaton finds.
-/
theorem filter_eq_singleton_of_lookup {m : Automaton} (hm : Automaton.functionalAt m source)
    (label : Label) (t : Transition) (hlook : lookup m source label = some t) :
    m.transitions.filter (fun u => u.source == source && u.label == label) = [t] := by
  have hfind : m.transitions.find? (fun u => u.source == source && u.label == label) = some t := by
    rw [← lookup_eq_find]
    exact hlook
  have hmemt : t ∈ m.transitions :=
    List.mem_of_find?_eq_some (p := fun u => u.source == source && u.label == label) (a := t)
      (l := m.transitions) hfind
  have hp : (t.source == source && t.label == label) = true :=
    List.find?_some (p := fun u => u.source == source && u.label == label) (a := t)
      (l := m.transitions) hfind
  have hmem : t ∈ m.transitions.filter (fun u => u.source == source && u.label == label) :=
    List.mem_filter.mpr ⟨hmemt, hp⟩
  exact List.filter_eq_singleton_of_mem _ _ _ hmem (hm label)

/-! ## The steps of the two modes -/

/--
The non-deterministic step of a path that has no transition to follow: the
path dies, and the trace holds the null step.
-/
theorem stepNondetAux_singleton_none (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (st : String) (label : Label)
    (hfilter : m.transitions.filter (fun t => t.source == st && t.label == label) = []) :
    stepNondetAux [{state := st, automaton := m}] label s b = ([], [traceStepNull st label]) := by
  simp only [stepNondetAux, hfilter, List.append_nil]

/--
The non-deterministic step of a path that has one transition to follow: the
path follows it, and the trace holds the trace of the step.
-/
theorem stepNondetAux_singleton_some (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (st : String) (label : Label) (t : Transition)
    (hfilter : m.transitions.filter (fun u => u.source == st && u.label == label) = [t]) :
    stepNondetAux [{state := st, automaton := m}] label s b
      = ([(processTransitionNondet t m s b).1], (processTransitionNondet t m s b).2) := by
  simp only [stepNondetAux, hfilter, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-! ## The expansion of a path -/

/--
The expansion of a path that has one internal transition: the path follows
it, and the trace holds the trace of the step.
-/
theorem expandInternally_singleton (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (st : String) (t : Transition)
    (hfilter : m.transitions.filter (fun u => u.source == st && u.label == .internal) = [t]) :
    expandInternally {state := st, automaton := m} s b
      = ([(processTransitionNondet t m s b).1], (processTransitionNondet t m s b).2) := by
  have hts : internalPaths {state := st, automaton := m} = [t] := by
    unfold internalPaths
    exact hfilter
  unfold expandInternally
  rw [hts]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The paths the frontier expands into, when the frontier holds a single
path with one internal transition. -/
theorem expandFrontier_singleton (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (st : String) (t : Transition)
    (hfilter : m.transitions.filter (fun u => u.source == st && u.label == .internal) = [t]) :
    expandFrontier [{state := st, automaton := m}] s b = [(processTransitionNondet t m s b).1] := by
  unfold expandFrontier
  rw [List.flatMap_cons, List.flatMap_nil]
  rw [expandInternally_singleton m s b st t hfilter]
  simp

/-- The trace of the expansion of the frontier, when the frontier holds a
single path with one internal transition. -/
theorem traceFrontier_singleton (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) (st : String) (t : Transition)
    (hfilter : m.transitions.filter (fun u => u.source == st && u.label == .internal) = [t]) :
    traceFrontier [{state := st, automaton := m}] s b = (processTransitionNondet t m s b).2 := by
  unfold traceFrontier
  rw [List.flatMap_cons, List.flatMap_nil]
  rw [expandInternally_singleton m s b st t hfilter]
  simp

/-- The frontier has an internal transition when the path has one. -/
theorem frontierHasInternal_singleton (m : Automaton) (st : String) :
    frontierHasInternal [{state := st, automaton := m}] =
      m.transitions.any fun t => t.source == st && t.label == .internal := by
  simp [frontierHasInternal, pathHasInternal]

/-! ## The invariant of the run -/

/--
The invariant of the run of a program: the automaton of the path is
functional at the state the path is at, and the step of the path keeps the
invariant.

The predicate `P` is the invariant itself: it says what the state and the
automaton of a path may be along the run.
-/
structure RunInvariant (P : String → Automaton → Prop) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : Prop
    where
  /-- The automaton of the path is functional at the state the path is at. -/
  functional : ∀ st m, P st m → Automaton.functionalAt m st
  /-- The step of the path keeps the invariant. -/
  preserved : ∀ (st : String) (m : Automaton) (label : Label) (t : Transition),
    P st m → lookup m st label = some t →
    ∃ (next : String) (m' : Automaton) (tr : Trace),
      P next m' ∧ step st label m s b = ⟨some next, m', tr⟩

/--
The two modes agree on the step of a path, when the invariant of the run
holds: they reach the same state, with the same automaton and the same trace.
-/
theorem step_agreement {P : String → Automaton → Prop} {s : Option Strategy}
    {b : optParam Budget defaultBudget} (hinv : RunInvariant P s b) (st : String) (m : Automaton)
    (label : Label) (t : Transition) (hP : P st m) (hlook : lookup m st label = some t) :
    ∃ (next : String) (m' : Automaton) (tr : Trace),
      P next m' ∧
      processTransitionNondet t m s b = (⟨next, m'⟩, tr) ∧
      step st label m s b = ⟨some next, m', tr⟩ := by
  obtain ⟨next, m', tr, hP', hdet⟩ := hinv.preserved st m label t hP hlook
  obtain ⟨next', m'', tr', hnd, hdet'⟩ := processTransitionNondet_eq_step t m s b st label hlook
  have hsame : (⟨some next, m', tr⟩ : RunStep) = ⟨some next', m'', tr'⟩ := by
    rw [← hdet, ← hdet']
  obtain ⟨hnext, hm', htr⟩ := RunStep.mk.inj hsame
  have hnext' : next = next' := Option.some.inj hnext
  rw [hnext', hm'] at hP'
  exact ⟨next', m'', tr', hP', hnd, hdet'⟩

/--
The step of the non-deterministic mode and the step of the deterministic mode
agree, when the invariant of the run holds.

The non-deterministic step either kills the path, when there is no transition
to follow, or follows the transition the deterministic step follows.
-/
theorem stepNondetAux_singleton {P : String → Automaton → Prop} {s : Option Strategy}
    {b : optParam Budget defaultBudget} (hinv : RunInvariant P s b) (st : String) (m : Automaton)
    (label : Label) (hP : P st m) :
    (∃ (next : String) (m' : Automaton) (tr : Trace),
        P next m' ∧
        stepNondetAux [{state := st, automaton := m}] label s b
          = ([{state := next, automaton := m'}], tr) ∧
        step st label m s b = ⟨some next, m', tr⟩)
    ∨ (stepNondetAux [{state := st, automaton := m}] label s b
          = ([], [traceStepNull st label]) ∧
        step st label m s b = ⟨none, m, [traceStepNull st label]⟩) := by
  by_cases hlook : lookup m st label = none
  · right
    refine ⟨?_, ?_⟩
    · have hfilter : m.transitions.filter (fun t => t.source == st && t.label == label) = [] :=
        filter_eq_nil_of_lookup_none m st label hlook
      rw [stepNondetAux_singleton_none m s b st label hfilter]
    · simp only [step]
      rw [hlook]
  · left
    obtain ⟨t, hlook'⟩ := Option.ne_none_iff_exists'.mp hlook
    have hfilter : m.transitions.filter (fun u => u.source == st && u.label == label) = [t] :=
      filter_eq_singleton_of_lookup (hinv.functional st m hP) label t hlook'
    obtain ⟨next, m', tr, hP', hnd, hdet⟩ := step_agreement hinv st m label t hP hlook'
    refine ⟨next, m', tr, hP', ?_, hdet⟩
    rw [stepNondetAux_singleton_some m s b st label t hfilter, hnd]

/-! ## The agreement of the closures -/

/--
The closure of the non-deterministic mode and the closure of the
deterministic mode agree, when the invariant of the run holds.

The closure of the non-deterministic mode holds a single path, and that path
is at the state the deterministic closure reaches, with the same automaton and
the same trace.
-/
theorem closeFrontierInternally_singleton {P : String → Automaton → Prop} {s : Option Strategy}
    {b : optParam Budget defaultBudget} (hinv : RunInvariant P s b) :
    ∀ (fuel : Nat) (st : String) (m : Automaton), P st m →
      (∃ (f' : Nat) (st' : String) (m' : Automaton) (tr : Trace),
          P st' m' ∧
          closeFrontierInternally fuel [{state := st, automaton := m}] s b
            = some (f', [{state := st', automaton := m'}], tr) ∧
          closeInternally fuel st m s b = some (f', st', m', tr))
      ∨ (closeFrontierInternally fuel [{state := st, automaton := m}] s b = none ∧
          closeInternally fuel st m s b = none) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih st m hP
  cases fuel with
  | zero =>
      right
      refine ⟨?_, ?_⟩
      · simp only [closeFrontierInternally]
      · simp only [closeInternally]
  | succ n =>
      by_cases hlook : lookup m st .internal = none
      · left
        refine ⟨Nat.succ n, st, m, [], hP, ?_, ?_⟩
        · -- the closure of the non-deterministic mode
          have hfilter : m.transitions.filter (fun u => u.source == st && u.label == .internal) = [] :=
            filter_eq_nil_of_lookup_none m st .internal hlook
          have hnone : m.transitions.any (fun u => u.source == st && u.label == .internal) = false :=
            List.any_eq_false_of_filter_eq_nil _ _ hfilter
          have hnointernal : internalPaths {state := st, automaton := m} = [] := by
            unfold internalPaths
            exact hfilter
          have hexp : expandFrontier [{state := st, automaton := m}] s b = [{state := st, automaton := m}] := by
            unfold expandFrontier
            rw [List.flatMap_cons, List.flatMap_nil]
            unfold expandInternally
            rw [hnointernal]
            simp
          have htr : traceFrontier [{state := st, automaton := m}] s b = [] := by
            unfold traceFrontier
            rw [List.flatMap_cons, List.flatMap_nil]
            unfold expandInternally
            rw [hnointernal]
            simp
          simp only [closeFrontierInternally]
          rw [frontierHasInternal_singleton, hnone, hexp, htr]
          simp
        · -- the closure of the deterministic mode
          simp only [closeInternally]
          rw [hlook]
      · obtain ⟨t, hlook'⟩ := Option.ne_none_iff_exists'.mp hlook
        have hfilter : m.transitions.filter (fun u => u.source == st && u.label == .internal) = [t] :=
          filter_eq_singleton_of_lookup (hinv.functional st m hP) .internal t hlook'
        obtain ⟨next, m', tr, hP', hnd, hdet⟩ := step_agreement hinv st m .internal t hP hlook'
        have hmem : t ∈ m.transitions.filter (fun u => u.source == st && u.label == .internal) := by
          rw [hfilter]
          simp
        have hmoved : m.transitions.any (fun u => u.source == st && u.label == .internal) = true := by
          exact List.any_eq_true.mpr ⟨t, (List.mem_filter.mp hmem).1, (List.mem_filter.mp hmem).2⟩
        have hexp : expandFrontier [{state := st, automaton := m}] s b
            = [{state := next, automaton := m'}] := by
          rw [expandFrontier_singleton m s b st t hfilter, hnd]
        have htr : traceFrontier [{state := st, automaton := m}] s b = tr := by
          rw [traceFrontier_singleton m s b st t hfilter, hnd]
        have hnondclose : closeFrontierInternally (Nat.succ n) [{state := st, automaton := m}] s b
            = match closeFrontierInternally n [{state := next, automaton := m'}] s b with
              | none => none
              | some (f', frontier', tr') => some (f', frontier', tr ++ tr') := by
          simp only [closeFrontierInternally]
          rw [frontierHasInternal_singleton, hmoved, hexp, htr]
          simp
          rfl
        have hdetclose : closeInternally (Nat.succ n) st m s b
            = match closeInternally n next m' s b with
              | none => none
              | some (f', st', m'', tr') => some (f', st', m'', tr ++ tr') := by
          simp only [closeInternally]
          rw [hlook', hdet]
          rfl
        rcases ih n (by omega) next m' hP' with hsome | hnone
        · obtain ⟨f', st', m'', tr', hP'', hnd', hdet'⟩ := hsome
          left
          refine ⟨f', st', m'', tr ++ tr', hP'', ?_, ?_⟩
          · rw [hnondclose, hnd']
          · rw [hdetclose, hdet']
        · right
          refine ⟨?_, ?_⟩
          · rw [hnondclose, hnone.1]
          · rw [hdetclose, hnone.2]

/-! ## The agreement of the recognitions -/

/--
The two modes agree on the loop of the recognition: they read the input one
symbol at a time, and they reach the same state, with the same automaton and
the same trace.
-/
theorem recognizeLoop_eq_recognizeNondetLoop {P : String → Automaton → Prop} {s : Option Strategy}
    {b : optParam Budget defaultBudget} (hinv : RunInvariant P s b) :
    ∀ (input : List String) (fuel : Nat) (st : String) (m : Automaton), P st m →
      recognizeLoop fuel input st m s b = recognizeNondetLoop fuel input [{state := st, automaton := m}] s b := by
  intro input
  induction input with
  | nil =>
      intro fuel st m hP
      cases fuel with
      | zero => rfl
      | succ f =>
          simp only [recognizeLoop, recognizeNondetLoop]
          simp
  | cons symbol input' ih =>
      intro fuel st m hP
      cases fuel with
      | zero => rfl
      | succ f =>
          rcases stepNondetAux_singleton hinv st m (.symbol symbol) hP with hsome | hnone
          · obtain ⟨next, m', tr, hP', hstep, hdet⟩ := hsome
            rcases closeFrontierInternally_singleton hinv f next m' hP' with hcl | hclnone
            · obtain ⟨f', st', m'', tr', hP'', hnd, hdet'⟩ := hcl
              have hloop : recognizeLoop f' input' st' m'' s b
                  = recognizeNondetLoop f' input' [{state := st', automaton := m''}] s b :=
                ih f' st' m'' hP''
              simp only [recognizeLoop, recognizeNondetLoop, stepNondet, hdet, hstep, hdet', hnd,
                hloop]
            · simp only [recognizeLoop, recognizeNondetLoop, stepNondet, hdet, hstep, hclnone.2,
                hclnone.1]
          · obtain ⟨hnone1, hnone2⟩ := hnone
            simp only [recognizeLoop, recognizeNondetLoop, stepNondet, hnone2, hnone1]

/--
The two modes agree on the recognition: the non-deterministic recognition of a
program whose invariant holds is the deterministic recognition of the program,
trace included.
-/
theorem recognizeAux_eq_recognizeNondetAux {P : String → Automaton → Prop} {s : Option Strategy}
    {b : optParam Budget defaultBudget} (hinv : RunInvariant P s b) :
    ∀ (fuel : Nat) (input : List String) (st : String) (m : Automaton), P st m →
      recognizeAux fuel input st m s b
        = recognizeNondetAux fuel input [{state := st, automaton := m}] s b := by
  intro fuel input st m hP
  cases fuel with
  | zero => rfl
  | succ f =>
      rcases closeFrontierInternally_singleton hinv (Nat.succ f) st m hP with hcl | hclnone
      · obtain ⟨f', st', m', tr', hP', hnd, hdet⟩ := hcl
        have hloop : recognizeLoop f' input st' m' s b
            = recognizeNondetLoop f' input [{state := st', automaton := m'}] s b :=
          recognizeLoop_eq_recognizeNondetLoop hinv input f' st' m' hP'
        simp only [recognizeAux, recognizeNondetAux, hdet, hnd, hloop]
      · simp only [recognizeAux, recognizeNondetAux]
        rw [hclnone.2, hclnone.1]

/--
The non-deterministic recognition of a program whose invariant holds is the
deterministic recognition of the program, trace included.
-/
theorem recognizeNondet_eq_recognize {P : String → Automaton → Prop} {s : Option Strategy}
    {b : optParam Budget defaultBudget} (hinv : RunInvariant P s b) (input : List String)
    (m : Automaton) (hP : P m.start m) :
    recognizeNondet input m s b = recognize input m s b := by
  unfold recognizeNondet recognize
  rw [Automaton.clone_eq m]
  exact (recognizeAux_eq_recognizeNondetAux hinv b.maxSteps input m.start m hP).symm

end

end Quiver
