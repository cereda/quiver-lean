/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Nondet
public import Quiver.NondetAdequate
public import Quiver.LiteralRun

/-!
# The agreement of the two modes of recognition for the literal scheme

The reference implementation has two modes of recognition: the deterministic
one, which follows the first transition that leaves the current state, and the
non-deterministic one, which follows every transition that leaves it, each on
its own copy of the automaton.

The module `Quiver/Nondet.lean` shows that the two modes agree when the
automaton of the run is *functional*, that is, when at most one of its
transitions leaves the state the run is at on any given label.  The module
`Quiver/NondetAdequate.lean` applies that theorem to the encoded program of
the *uniform* encoding of a counter machine.

This module applies the same theorem to the program of the *literal* scheme
of Section "The counter machine", the one the paper describes: the states of
the automaton are the instructions of the machine, the counters travel in the
value of the internal transition of the instruction the machine is at, and the
rules of the program rewrite that transition.

The automaton of the literal scheme is functional along the run, and the
module proves it.  The proof is organised in layers:

* the keys of the transitions of an automaton, and the distinctness of the
  keys of the transitions of the run;
* the shape of the automaton of the run: the two transitions of the loading
  phase, and the internal transitions of the states of the machine;
* the invariant of the run, which is the predicate `LiteralRun`;
* the agreement of the two modes of recognition, and the adequacy of the
  non-deterministic mode for the literal scheme.
-/

namespace Quiver

@[expose] public section

/-! ## The booleans of the comparisons -/

/-- The conjunction of two booleans is false when the first one is false. -/
theorem Bool.and_eq_false_left {a b : Bool} (h : a = false) : (a && b) = false := by
  rw [h]
  rfl

/-- The conjunction of two booleans is false when the second one is false. -/
theorem Bool.and_eq_false_right {a b : Bool} (h : b = false) : (a && b) = false := by
  cases a with
  | false => rfl
  | true =>
      rw [h]
      rfl

/-- The conjunction of two booleans is false when one of them is false. -/
theorem Bool.and_eq_false {a b : Bool} (h : (a && b) = false) : a = false ∨ b = false := by
  cases a with
  | false => exact Or.inl rfl
  | true =>
      cases b with
      | false => exact Or.inr rfl
      | true => simp at h

/--
The conjunction of two booleans is not true when the second one is false.
-/
theorem Bool.and_eq_true_of_eq_false {a b : Bool} (h : b = false) :
    ¬ ((a && b) = true) := by
  intro hcontra
  have h1 := Bool.and_eq_true_iff.mp hcontra
  rw [h] at h1
  exact Bool.noConfusion h1.2

/-! ## The distinct keys of the transitions -/

/--
The transitions of a list have distinct keys: at most one of them leaves a
given state on a given label.

The key of a transition is the pair of its source and of its label.
-/
def KeyDistinct : List Transition → Prop
  | [] => True
  | t :: tr => (∀ u ∈ tr, t.source ≠ u.source ∨ t.label ≠ u.label) ∧ KeyDistinct tr

/-- The empty list of transitions has distinct keys. -/
theorem KeyDistinct.nil : KeyDistinct [] := trivial

/-- A list of one transition has distinct keys. -/
theorem KeyDistinct.singleton {t : Transition} : KeyDistinct [t] :=
  ⟨by simp, KeyDistinct.nil⟩

/-- A list of transitions with distinct keys that is filtered keeps distinct
keys. -/
theorem KeyDistinct.filter {tr : List Transition} (p : Transition → Bool)
    (h : KeyDistinct tr) : KeyDistinct (tr.filter p) := by
  induction tr with
  | nil => exact KeyDistinct.nil
  | cons t tr ih =>
      rcases h with ⟨h₁, h₂⟩
      by_cases hp : p t = true
      · rw [List.filter_cons_of_pos hp]
        refine ⟨?_, ih h₂⟩
        intro u hu
        exact h₁ u (List.mem_filter.mp hu).1
      · rw [List.filter_cons_of_neg hp]
        exact ih h₂

/-- Two lists of transitions with distinct keys, and with no key in common,
make a list with distinct keys. -/
theorem KeyDistinct.append : ∀ (l₁ l₂ : List Transition), KeyDistinct l₁ →
    KeyDistinct l₂ →
    (∀ u ∈ l₁, ∀ v ∈ l₂, u.source ≠ v.source ∨ u.label ≠ v.label) →
    KeyDistinct (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h₁ h₂ h₁₂; simpa using h₂
  | cons t l₁ ih =>
      intro l₂ h₁ h₂ h₁₂
      rcases h₁ with ⟨h, h'⟩
      refine ⟨?_, ih l₂ h' h₂ ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact h u hu
        · exact h₁₂ t (List.mem_cons_self) u hu
      · intro u hu v hv
        exact h₁₂ u (List.mem_cons_of_mem t hu) v hv

/-- The comparison of the keys of two transitions fails when their sources
differ. -/
theorem and_eq_false_of_ne_source {t u : Transition} (h : t.source ≠ u.source) :
    (t.source == u.source && t.label == u.label) = false := by
  have hb : (t.source == u.source) = false := by
    cases hb : (t.source == u.source) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb) h
  exact Bool.and_eq_false_left hb

/-- The comparison of the keys of two transitions fails when their labels
differ. -/
theorem and_eq_false_of_ne_label {t u : Transition} (h : t.label ≠ u.label) :
    (t.source == u.source && t.label == u.label) = false := by
  have hb : (t.label == u.label) = false := by
    cases hb : (t.label == u.label) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb) h
  exact Bool.and_eq_false_right hb

/-- The keys of two transitions differ when the comparison of their keys
fails. -/
theorem KeyDistinct.ne_of_and_eq_false {t u : Transition}
    (h : (t.source == u.source && t.label == u.label) = false) :
    t.source ≠ u.source ∨ t.label ≠ u.label := by
  rcases Bool.and_eq_false h with h1 | h2
  · exact Or.inl (by
      intro heq
      have h' : (t.source == u.source) = true := beq_iff_eq.mpr heq
      rw [h'] at h1
      exact Bool.noConfusion h1)
  · exact Or.inr (by
      intro heq
      have h' : (t.label == u.label) = true := beq_iff_eq.mpr heq
      rw [h'] at h2
      exact Bool.noConfusion h2)

/--
The filter of a list of transitions with distinct keys, when the head of the
list has the key that is looked for, is empty: no other transition of the list
has that key.
-/
theorem filter_eq_nil_of_keyDistinct : ∀ (tr : List Transition) (t : Transition)
    (st : String) (l : Label), KeyDistinct tr →
    (∀ u ∈ tr, t.source ≠ u.source ∨ t.label ≠ u.label) →
    (t.source == st && t.label == l) = true →
    (tr.filter fun u => u.source == st && u.label == l) = [] := by
  intro tr
  induction tr with
  | nil => intro t st l h h₁ hp; rfl
  | cons u tr ih =>
      intro t st l h h₁ hp
      rcases h with ⟨h₁u, h₂⟩
      by_cases hpu : (u.source == st && u.label == l) = true
      · -- the head of the tail has the key: contradiction
        have htu := Bool.and_eq_true_iff.mp hpu
        have htt := Bool.and_eq_true_iff.mp hp
        have hus : u.source = st := eq_of_beq htu.1
        have hul : u.label = l := eq_of_beq htu.2
        have hts : t.source = st := eq_of_beq htt.1
        have htl : t.label = l := eq_of_beq htt.2
        rcases h₁ u (List.mem_cons_self) with hne | hne
        · exact absurd (hts.trans hus.symm) hne
        · exact absurd (htl.trans hul.symm) hne
      · rw [List.filter_cons_of_neg
          (p := fun w : Transition => w.source == st && w.label == l) hpu]
        exact ih t st l h₂ (fun v hv => h₁ v (List.mem_cons_of_mem u hv)) hp

/--
The automaton of a list of transitions with distinct keys is functional at
every state: at most one of its transitions leaves the state on any given
label.
-/
theorem functionalAt_of_keyDistinct {tr : List Transition} {st : String}
    (h : KeyDistinct tr) (l : Label) :
    (tr.filter fun t => t.source == st && t.label == l).length ≤ 1 := by
  induction tr with
  | nil => simp
  | cons t tr ih =>
      rcases h with ⟨h₁, h₂⟩
      by_cases hp : (t.source == st && t.label == l) = true
      · rw [List.filter_cons_of_pos
          (p := fun u : Transition => u.source == st && u.label == l) hp]
        have hempty : (tr.filter fun u => u.source == st && u.label == l) = [] :=
          filter_eq_nil_of_keyDistinct tr t st l h₂ h₁ hp
        rw [hempty]
        simp
      · rw [List.filter_cons_of_neg
          (p := fun u : Transition => u.source == st && u.label == l) hp]
        exact ih h₂

/-! ## The shape of the automaton of the run -/

/-- The marker is not the symbol of the loading phase. -/
theorem marker_ne_loadSymbol : markerName ≠ loadSymbol := by
  simp [markerName, loadSymbol]

/-- The transitions of the automaton after the insertion of one transition. -/
theorem Automaton.transitions_insertTransitions_singleton (m : Automaton) (t : TransKey) :
    (insertTransitions m [t]).transitions =
      (m.transitions.filter fun u => !(t.source == u.source && t.label == u.label))
        ++ [⟨t.source, t.label, t.target, t.value⟩] := by
  rw [insertTransitions_transitions m [t] (by simp)]
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
  rfl

/--
The shape of the automaton of the run of the literal scheme:

* the keys of the transitions are distinct;
* every transition that does not leave the loading state is the internal
  transition of a state of the machine;
* the transitions that leave the loading state carry the symbol of the word or
  the marker.
-/
def LiteralShape (M : QMachine) (m : Automaton) : Prop :=
  KeyDistinct m.transitions ∧
  (∀ t ∈ m.transitions, t.source ≠ qloadName → t.label = .internal ∧ t.source ∈ M.states) ∧
  (∀ t ∈ m.transitions, t.source = qloadName → t.label = .symbol loadSymbol ∨ t.label = .symbol markerName)

/-- The automaton of the run of the literal scheme is functional at every
state. -/
theorem LiteralShape_functional {M : QMachine} {m : Automaton}
    (h : LiteralShape M m) (st : String) : Automaton.functionalAt m st := by
  intro l
  exact functionalAt_of_keyDistinct h.1 l

/-- The transitions of the automaton of the loading phase have distinct keys:
the two of them leave the loading state on two different labels. -/
theorem qloadAutomaton_keyDistinct (M : QMachine) (cs : List Int) :
    KeyDistinct (qloadAutomaton M cs).transitions := by
  rw [qloadAutomaton_transitions]
  refine ⟨?_, KeyDistinct.singleton⟩
  intro u hu
  have hu' : u = ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ :=
    List.mem_singleton.mp hu
  subst hu'
  exact Or.inr (by
    intro h
    injection h with h1
    exact marker_ne_loadSymbol h1.symm)

/-- The automaton of the loading phase has the shape of the run of the literal
scheme. -/
theorem LiteralShape_qloadAutomaton (M : QMachine) (cs : List Int) :
    LiteralShape M (qloadAutomaton M cs) := by
  refine ⟨qloadAutomaton_keyDistinct M cs, ?_, ?_⟩
  · intro t ht hne
    rw [qloadAutomaton_transitions] at ht
    rcases (List.mem_cons.mp ht) with rfl | ht
    · exact False.elim (absurd (rfl : qloadName = qloadName) hne)
    · have ht' : t = ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ :=
        List.mem_singleton.mp ht
      subst ht'
      exact False.elim (absurd (rfl : qloadName = qloadName) hne)
  · intro t ht hq
    rw [qloadAutomaton_transitions] at ht
    rcases (List.mem_cons.mp ht) with rfl | ht
    · exact Or.inl rfl
    · have ht' : t = ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ :=
        List.mem_singleton.mp ht
      subst ht'
      exact Or.inr rfl

/-- The removal of the transitions of a key keeps the shape of the automaton of
the run of the literal scheme. -/
theorem LiteralShape_removeTransition {M : QMachine} {m : Automaton} {key : RemovalKey}
    (h : LiteralShape M m) : LiteralShape M (removeTransition m key) := by
  unfold LiteralShape
  rw [removeTransition_transitions]
  refine ⟨KeyDistinct.filter _ h.1, ?_, ?_⟩
  · intro t ht hne
    exact h.2.1 t (List.mem_filter.mp ht).1 hne
  · intro t ht hq
    exact h.2.2 t (List.mem_filter.mp ht).1 hq

/--
The keys of a transition and of a key of an insertion differ when the
comparison of their sources and labels fails.
-/
theorem key_ne_of_and_eq_false {t : Transition} {k : TransKey}
    (h : (k.source == t.source && k.label == t.label) = false) :
    t.source ≠ k.source ∨ t.label ≠ k.label := by
  rcases Bool.and_eq_false h with h1 | h2
  · exact Or.inl (by
      intro heq
      have h' : (k.source == t.source) = true := beq_iff_eq.mpr heq.symm
      rw [h'] at h1
      exact Bool.noConfusion h1)
  · exact Or.inr (by
      intro heq
      have h' : (k.label == t.label) = true := beq_iff_eq.mpr heq.symm
      rw [h'] at h2
      exact Bool.noConfusion h2)

/--
The insertion of one internal transition of a state of the machine keeps the
shape of the automaton of the run of the literal scheme.
-/
theorem LiteralShape_insertTransitions {M : QMachine} {m : Automaton} {t : TransKey}
    (h : LiteralShape M m)
    (hne : t.source ≠ qloadName)
    (hlabel : t.label = .internal)
    (hstates : t.source ∈ M.states) :
    LiteralShape M (insertTransitions m [t]) := by
  unfold LiteralShape
  rw [Automaton.transitions_insertTransitions_singleton]
  have hfilter : KeyDistinct (m.transitions.filter
      (fun u => !(t.source == u.source && t.label == u.label))) :=
    KeyDistinct.filter _ h.1
  have hcross : ∀ u ∈ m.transitions.filter
        (fun u => !(t.source == u.source && t.label == u.label)),
      u.source ≠ t.source ∨ u.label ≠ t.label := by
    intro u hu
    have hmem := List.mem_filter.mp hu
    have hp : (!(t.source == u.source && t.label == u.label)) = true := hmem.2
    cases hb : (t.source == u.source && t.label == u.label) with
    | false =>
        rcases key_ne_of_and_eq_false hb with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
    | true =>
        rw [hb] at hp
        simp at hp
  refine ⟨KeyDistinct.append (m.transitions.filter
      (fun u => !(t.source == u.source && t.label == u.label)))
      [⟨t.source, t.label, t.target, t.value⟩]
      hfilter KeyDistinct.singleton (by
        intro u hu v hv
        have hv' : v = ⟨t.source, t.label, t.target, t.value⟩ := List.mem_singleton.mp hv
        subst hv'
        exact hcross u hu), ?_, ?_⟩
  · intro u hu hne'
    rcases List.mem_append.mp hu with hu | hu
    · exact h.2.1 u (List.mem_filter.mp hu).1 hne'
    · have hu' : u = ⟨t.source, t.label, t.target, t.value⟩ := List.mem_singleton.mp hu
      subst hu'
      exact ⟨hlabel, hstates⟩
  · intro u hu hq
    rcases List.mem_append.mp hu with hu | hu
    · exact h.2.2 u (List.mem_filter.mp hu).1 hq
    · have hu' : u = ⟨t.source, t.label, t.target, t.value⟩ := List.mem_singleton.mp hu
      subst hu'
      exact False.elim (absurd hq hne)

/-! ## The lookups along the shape -/

/--
No transition leaves a state that is neither the loading state nor a state of
the machine.
-/
theorem LiteralShape_lookup_none {M : QMachine} {m : Automaton}
    (h : LiteralShape M m) (x : String) (l : Label)
    (hx : x ≠ qloadName) (hns : x ∉ M.states) :
    lookup m x l = none := by
  rw [lookup_eq_find?]
  apply List.find?_eq_none.mpr
  intro u hu hq
  have hq' : u.source = x ∧ u.label = l := by
    simp only [qleaves, Bool.and_eq_true] at hq
    exact ⟨beq_iff_eq.mp hq.1, beq_iff_eq.mp hq.2⟩
  have hne : u.source ≠ qloadName := by
    intro heq
    exact hx (hq'.1.symm.trans heq)
  have h2 := h.2.1 u hu hne
  exact hns (by rw [← hq'.1]; exact h2.2)

/--
No transition leaves a state of the machine on a symbol: the transitions of
the run that leave a state of the machine are the internal ones.
-/
theorem LiteralShape_lookup_symbol_none {M : QMachine} {m : Automaton}
    (h : LiteralShape M m) (x : String) (l : String) (hx : x ≠ qloadName) :
    lookup m x (.symbol l) = none := by
  rw [lookup_eq_find?]
  apply List.find?_eq_none.mpr
  intro u hu hq
  have hq' : u.source = x ∧ u.label = .symbol l := by
    simp only [qleaves, Bool.and_eq_true] at hq
    exact ⟨beq_iff_eq.mp hq.1, beq_iff_eq.mp hq.2⟩
  have hne : u.source ≠ qloadName := by
    intro heq
    exact hx (hq'.1.symm.trans heq)
  have h2 := h.2.1 u hu hne
  have hne' : Label.internal ≠ Label.symbol l := by simp
  exact hne' (h2.1.symm.trans hq'.2)

/-! ## The invariant of the run -/

/--
The invariant of the run of the literal scheme.

The run is in one of three phases:

* the loading phase: the run is at the loading state, and the automaton of the
  run is the one of the loading phase, at the counters it has read;
* the phase of the machine: the run is at a state of the machine, and the
  internal transition of that state carries the counters of the machine;
* the terminal phase: the run is at the accepting or at the rejecting state.

The automaton of the run always has the shape of the scheme: the keys of its
transitions are distinct, the transitions that leave the loading state carry
the symbol of the word or the marker, and the other ones are the internal
transitions of the states of the machine.
-/
def LiteralRun (M : QMachine) (st : String) (m : Automaton) : Prop :=
  LiteralShape M m ∧ (
    (∃ (cs : List Int), cs.length = M.counterCount ∧ st = qloadName ∧
      m = qloadAutomaton M cs)
    ∨ (∃ (cs : List Int), cs.length = M.counterCount ∧ st ∈ M.states ∧
      lookup m st .internal = some ⟨st, .internal, st, qcounterValue cs⟩)
    ∨ (st = acceptName ∨ st = rejectName))

/-- The automaton of the run of the literal scheme is functional at the state
the run is at. -/
theorem literalRun_functional (M : QMachine) :
    ∀ (st : String) (m : Automaton), LiteralRun M st m → Automaton.functionalAt m st := by
  intro st m h
  exact LiteralShape_functional h.1 st

/-! ## The loading phase -/

/-- The transition that reads a symbol of the word does not leave the loading
state on another symbol. -/
theorem qleaves_load_ne {cs : List Int} {l : String} (hne : l ≠ loadSymbol) :
    ¬ (qleaves ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩ qloadName
      (.symbol l) = true) := by
  have h2 : (Label.symbol loadSymbol == Label.symbol l) = false := by
    have hne' : loadSymbol ≠ l := Ne.symm hne
    cases hb : (Label.symbol loadSymbol == Label.symbol l) with
    | false => rfl
    | true =>
        exact absurd (beq_iff_eq.mp hb) (by
          intro heq
          exact hne' (Label.symbol.inj heq))
  simp only [qleaves, Transition.source_mk, Transition.label_mk]
  exact Bool.and_eq_true_of_eq_false h2

/-- The transition that reads the marker does not leave the loading state on
another symbol. -/
theorem qleaves_marker_ne {M : QMachine} {cs : List Int} {l : String} (hne : l ≠ markerName) :
    ¬ (qleaves ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ qloadName
      (.symbol l) = true) := by
  have h2 : (Label.symbol markerName == Label.symbol l) = false := by
    have hne' : markerName ≠ l := Ne.symm hne
    cases hb : (Label.symbol markerName == Label.symbol l) with
    | false => rfl
    | true =>
        exact absurd (beq_iff_eq.mp hb) (by
          intro heq
          exact hne' (Label.symbol.inj heq))
  simp only [qleaves, Transition.source_mk, Transition.label_mk]
  exact Bool.and_eq_true_of_eq_false h2

/-- The automaton of the loading phase has no transition on a symbol that is
neither the symbol of the word nor the marker. -/
theorem lookup_qloadAutomaton_none (M : QMachine) (cs : List Int) (l : String)
    (hl : l ≠ loadSymbol) (hm : l ≠ markerName) :
    lookup (qloadAutomaton M cs) qloadName (.symbol l) = none := by
  rw [lookup_eq_find?]
  rw [qloadAutomaton_transitions]
  rw [List.find?_cons_of_neg (p := fun t => qleaves t qloadName (.symbol l))
    (a := Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs))
    (h := qleaves_load_ne hl)]
  rw [List.find?_cons_of_neg (p := fun t => qleaves t qloadName (.symbol l))
    (a := Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs))
    (h := qleaves_marker_ne hm)]
  rfl

/-! ## The shape of the automaton of a firing -/

/--
The shape of the automaton of the firing of the rule of a case that halts the
machine.
-/
theorem LiteralShape_qcaseAutomaton_halt {M : QMachine} {m : Automaton}
    (h : LiteralShape M m) (i : QInstr) (c : QCase) (cs : List Int)
    (hne : i.name ≠ qloadName) (hstates : i.name ∈ M.states)
    (accepts : Bool) (ha : c.action = .halt accepts) :
    LiteralShape M (qcaseAutomaton i c cs m) := by
  simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates, ha]
  rw [insertTransitions_nil]
  exact LiteralShape_insertTransitions (LiteralShape_removeTransition h) hne rfl hstates

/--
The shape of the automaton of the firing of the rule of a case that goes on to
another instruction of the machine.
-/
theorem LiteralShape_qcaseAutomaton_goto {M : QMachine} {m : Automaton}
    (h : LiteralShape M m) (i : QInstr) (c : QCase) (cs : List Int)
    (hne : i.name ≠ qloadName) (hstates : i.name ∈ M.states)
    (target : String) (updates : List QUpdate) (ha : c.action = .goto target updates)
    (htarget : target ∈ M.states) (hne' : target ≠ qloadName) :
    LiteralShape M (qcaseAutomaton i c cs m) := by
  simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates, ha]
  exact LiteralShape_insertTransitions
    (LiteralShape_insertTransitions (LiteralShape_removeTransition h) hne rfl hstates)
    hne' rfl htarget

/--
The internal transition of the target of a case that goes on is materialised by
the firing of the rule of the case.
-/
theorem lookup_qcaseAutomaton_target' (i : QInstr) (c : QCase) (cs : List Int) (m : Automaton)
    (target : String) (updates : List QUpdate) (ha : c.action = .goto target updates) :
    lookup (qcaseAutomaton i c cs m) target .internal
      = some ⟨target, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩ := by
  have hceq : c = ⟨c.counter, c.test, .goto target updates⟩ := by
    cases c with
    | mk counter test action =>
        have ha' : action = .goto target updates := ha
        cases ha'
        rfl
  rw [hceq]
  exact lookup_qcaseAutomaton_target i c.counter c.test target updates cs m

/-! ## The machine that gets stuck -/

/--
A case whose test does not hold, and which is not the fallback case, does not
match the internal transition of the instruction.
-/
theorem qcaseMatches_false_of_holds_false {M : QMachine} {cs : List Int} {c : QCase}
    (hnotfb : (c.test == .other) = false)
    (hholds : c.test.holds (qcounterAt cs c.counter) = false) :
    ¬ qcaseMatches M cs c := by
  cases c with
  | mk counter test action =>
    cases test with
    | is n =>
        intro hm
        simp only [qcaseMatches] at hm
        have h3 : QTest.holds (.is n) (qcounterAt cs counter) = true := by
          simp [QTest.holds, hm.2]
        rw [h3] at hholds
        exact Bool.noConfusion hholds.symm
    | other =>
        have hcontra : (QTest.other == QTest.other) = true := rfl
        rw [hcontra] at hnotfb
        exact Bool.noConfusion hnotfb.symm

/--
None of the rules of the program fires when the machine is at an instruction
whose cases do not apply: the machine gets stuck.
-/
theorem fireOnce_literalRules_none (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (cs : List Int) (m : Automaton) (b : Budget)
    (hi : i ∈ M.instrs)
    (hlen : cs.length = M.counterCount)
    (hne : qcasesApplicable i.cases ⟨i.name, cs⟩ = none) :
    fireOnce (literalRules M)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none := by
  have hfind : i.cases.find?
        (fun c => c.test.holds (qcounterAt (⟨i.name, cs⟩ : QConfig).counters c.counter)) = none ∧
      i.cases.find? (fun c => c.test == .other) = none := by
    by_cases hf : i.cases.find?
        (fun c => c.test.holds (qcounterAt (⟨i.name, cs⟩ : QConfig).counters c.counter)) = none
    · have h2 : i.cases.find? (fun c => c.test == .other) = none := by
        rw [qcasesApplicable] at hne
        rw [hf] at hne
        exact hne
      exact ⟨hf, h2⟩
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hf
      rw [qcasesApplicable] at hne
      rw [hc] at hne
      simp at hne
  have hfind1 := hfind.1
  have hfind2 := hfind.2
  have hbelow : QCases.CountersBelow M.counterCount i.cases :=
    (QMachine.literalWellFormed_cases M hwf i hi).2.1
  have hplain : qplainNameB i.name = true := QMachine.literalWellFormed_name_plain M hwf i hi
  have hnoload : i.name ≠ qloadName := QMachine.literalWellFormed_name_ne_load M hwf i hi
  obtain ⟨pre, post, hinstrs⟩ := List.mem_iff_append.mp hi
  have hnodup := QMachine.literalWellFormed_states_nodup M hwf
  have hstates : M.states = pre.map QInstr.name ++ (i.name :: post.map QInstr.name) := by
    simp only [QMachine.states, hinstrs, List.map_append, List.map_cons]
  rw [hstates] at hnodup
  have hne' : i.name ∉ pre.map QInstr.name := by
    intro hmem
    exact (List.nodup_append.mp hnodup).2.2 i.name hmem i.name (by simp) rfl
  have hne'' : i.name ∉ post.map QInstr.name := by
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hnepre : ∀ j ∈ pre, j.name ≠ i.name := by
    intro j hj heq
    exact hne' (by rw [← heq]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
  have hnepost : ∀ j ∈ post, j.name ≠ i.name := by
    intro j hj heq
    exact hne'' (by rw [← heq]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
  have hmemPre : ∀ (j : QInstr) (hj : j ∈ pre), j ∈ M.instrs := by
    intro j hj
    rw [hinstrs]
    simp only [List.mem_append, List.mem_cons]
    exact Or.inl hj
  have hmemPost : ∀ (j : QInstr) (hj : j ∈ post), j ∈ M.instrs := by
    intro j hj
    rw [hinstrs]
    simp only [List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hj)
  have hpre : fireOnce (pre.flatMap (fun j => qinstrRules M j))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    fireOnce_qinstrRules_flatMap_none M pre i.name cs m b
      (fun j hj => QMachine.literalWellFormed_name_plain M hwf j (hmemPre j hj))
      hnepre
  have hpost : fireOnce (post.flatMap (fun j => qinstrRules M j))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    fireOnce_qinstrRules_flatMap_none M post i.name cs m b
      (fun j hj => QMachine.literalWellFormed_name_plain M hwf j (hmemPost j hj))
      hnepost
  have hown : fireOnce (qinstrRules M i)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none := by
    simp only [qinstrRules]
    apply fireOnce_none_of_all
    intro r hr
    obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hr
    rw [← hcr]
    have hholds : c.test.holds (qcounterAt cs c.counter) = false := by
      have h1 := List.find?_eq_none.mp hfind1 c hc
      exact Bool.of_not_eq_true h1
    have hnotfb : (c.test == .other) = false := by
      have h2 := List.find?_eq_none.mp hfind2 c hc
      exact Bool.of_not_eq_true h2
    exact tryFireRule_qcaseRule_none M i c cs i.name m b hplain hlen
      (QCases.CountersBelowB_mem M.counterCount i.cases hbelow c hc)
      (qcaseMatches_false_of_holds_false hnotfb hholds)
  have hload : tryFireRule (qloadRule M)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    tryFireRule_qloadRule_none M i.name cs i.name m b hnoload
  have hmarker : tryFireRule (qmarkerRule M)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    tryFireRule_qmarkerRule_none M i.name cs i.name m b hnoload
  have hfirst : fireOnce [qloadRule M, qmarkerRule M]
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none := by
    simp only [fireOnce]
    rw [hload, hmarker]
  have hrules : qmachineRules M
      = pre.flatMap (fun j => qinstrRules M j)
        ++ (qinstrRules M i ++ post.flatMap (fun j => qinstrRules M j)) := by
    simp only [qmachineRules, hinstrs, List.flatMap_append, List.flatMap_cons]
  refine ?_
  rw [literalRules, fireOnce_append, hfirst]
  rw [hrules, fireOnce_append, hpre, fireOnce_append, hown]
  exact hpost

/-! ## The step of the run -/

/--
The step of the run of the literal scheme keeps the invariant.
-/
theorem literalRun_preserved (M : QMachine) (hwf : M.LiteralWellFormed) (F : Nat) :
    ∀ (st : String) (m : Automaton) (label : Label) (t : Transition),
      LiteralRun M st m → lookup m st label = some t →
      ∃ (next : String) (m' : Automaton) (tr : Trace),
        LiteralRun M next m' ∧
        step st label m (literalStrategy M) (M.budget F) = ⟨some next, m', tr⟩ := by
  intro st m label t hrun hlook
  have hshape := hrun.1
  have hrewrite : (M.budget F).rewriteFuel = 4 := by simp [QMachine.budget]
  have hfuel : 2 * M.counterCount + 6 ≤ (M.budget F).evalFuel := by
    simp [QMachine.budget]
  have hk : 1 ≤ M.counterCount := by
    have hwf' := QMachine.literalWellFormed_wellFormed M hwf
    simp only [QMachine.WellFormed] at hwf'
    unfold QMachine.WellFormedB at hwf'
    have h := Bool.and_eq_true_iff.mp hwf'
    have h' := Bool.and_eq_true_iff.mp h.1
    have hpos : 0 < M.counterCount := of_decide_eq_true h'.1
    omega
  rcases hrun.2 with hload | hmach | hterm
  · -- the run is in the loading phase
    obtain ⟨cs, hlen, hst, hm⟩ := hload
    subst hst
    subst hm
    cases label with
    | internal =>
        have hn : lookup (qloadAutomaton M cs) qloadName .internal = none :=
          lookup_qloadAutomaton_internal M cs qloadName
        rw [hn] at hlook
        simp at hlook
    | symbol l =>
        by_cases hl : l = loadSymbol
        · -- the run reads a symbol of the word
          subst hl
          obtain ⟨tr, hstep⟩ := step_qload M hwf cs (M.budget F) hlen hrewrite hfuel
          refine ⟨qloadName, qloadAutomaton M (qloadCounters cs), tr, ?_, hstep⟩
          exact ⟨LiteralShape_qloadAutomaton M (qloadCounters cs),
            Or.inl ⟨qloadCounters cs, (qloadCounters_length cs).trans hlen, rfl, rfl⟩⟩
        · by_cases hm2 : l = markerName
          · -- the marker starts the machine
            subst hm2
            obtain ⟨tr, hstep⟩ := step_qmarker M hwf cs (M.budget F) hlen hk hrewrite hfuel
            obtain ⟨i0, hi0, hmem0, hname0⟩ := QMachine.literalWellFormed_start M hwf
            refine ⟨M.start, insertTransitions (qloadAutomaton M cs)
                [⟨M.start, .internal, M.start, qcounterValue cs⟩], tr, ?_, hstep⟩
            refine ⟨?_, Or.inr (Or.inl ⟨cs, hlen, ?_, ?_⟩)⟩
            · refine LiteralShape_insertTransitions (LiteralShape_qloadAutomaton M cs) ?_ rfl ?_
              · intro heq
                exact (QMachine.literalWellFormed_name_ne_load M hwf i0 hmem0)
                  (hname0.trans heq)
              · exact List.mem_map.mpr ⟨i0, hmem0, hname0⟩
            · exact List.mem_map.mpr ⟨i0, hmem0, hname0⟩
            · exact lookup_insertTransitions_some (qloadAutomaton M cs)
                [⟨M.start, .internal, M.start, qcounterValue cs⟩] M.start .internal
                ⟨M.start, .internal, M.start, qcounterValue cs⟩ (by
                  rw [List.map_cons, List.map_nil]
                  rw [List.find?_cons_of_pos (p := fun u => qleaves u M.start .internal)
                    (a := qtransOfKey ⟨M.start, .internal, M.start, qcounterValue cs⟩)
                    (h := by simp [qleaves, qtransOfKey])]
                  rfl)
          · -- there is no other symbol
            have hn : lookup (qloadAutomaton M cs) qloadName (.symbol l) = none :=
              lookup_qloadAutomaton_none M cs l hl hm2
            rw [hn] at hlook
            simp at hlook
  · -- the run is in the phase of the machine
    obtain ⟨cs, hlen, hst, hlookup⟩ := hmach
    obtain ⟨i, hi, hname⟩ := List.mem_map.mp hst
    have hmem : i.name ∈ M.states := by rw [hname]; exact hst
    subst st
    have hnoload : i.name ≠ qloadName := QMachine.literalWellFormed_name_ne_load M hwf i hi
    cases label with
    | symbol l =>
        have hn : lookup m i.name (.symbol l) = none :=
          LiteralShape_lookup_symbol_none hshape i.name l hnoload
        rw [hn] at hlook
        simp at hlook
    | internal =>
        by_cases happ : qcasesApplicable i.cases ⟨i.name, cs⟩ = none
        · -- the machine gets stuck: no case applies
          have hfire : fireOnce (literalRules M)
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              i.name m (M.budget F) = none :=
            fireOnce_literalRules_none M hwf i cs m (M.budget F) hi hlen happ
          have hres : rewriteStep .first defaultMaxIterations (literalRules M)
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              i.name m (M.budget F) = ⟨m, false, false, []⟩ := by
            simp only [rewriteStep]
            rw [hfire]
          refine ⟨i.name, m, [traceStep i.name .internal
              ⟨i.name, .internal, i.name, qcounterValue cs⟩] ++ [traceNoRule], ?_, ?_⟩
          · exact ⟨hshape, Or.inr (Or.inl ⟨cs, hlen, hmem, hlookup⟩)⟩
          · simp only [step]
            rw [hlookup]
            simp only [literalStrategy, firstStrategy, hres]
            simp
        · -- the machine executes the case that applies
          obtain ⟨c, happ⟩ := Option.ne_none_iff_exists'.mp happ
          have hmemc : c ∈ i.cases := QInstr.applicable_mem i ⟨i.name, cs⟩ c happ
          have htarget : qplainNameB (qcaseTarget c) = true :=
            qplainNameB_qcaseTarget M hwf i c hi hmemc
          obtain ⟨pre, post, hinstrs⟩ := List.mem_iff_append.mp hi
          obtain ⟨tr, hstep⟩ := step_qcase M hwf pre i post c cs m (M.budget F)
            hinstrs hk hlen hrewrite hfuel happ htarget hlookup
          refine ⟨qcaseTarget c, qcaseAutomaton i c cs m, tr, ?_, hstep⟩
          cases hac : c.action with
          | halt accepts =>
              have hsh : LiteralShape M (qcaseAutomaton i c cs m) :=
                LiteralShape_qcaseAutomaton_halt hshape i c cs hnoload hmem accepts hac
              refine ⟨hsh, Or.inr (Or.inr ?_)⟩
              simp only [qcaseTarget, hac]
              cases accepts with
              | false => exact Or.inr rfl
              | true => exact Or.inl rfl
          | goto target updates =>
              have hmemtarget : target ∈ M.states :=
                qcaseTarget_goto_mem_states M hwf i c hi hmemc target updates hac
              have htargetne : target ≠ qloadName := by
                intro heq
                exact QMachine.literalWellFormed_load_not_mem_states M hwf (by
                  rw [← heq]; exact hmemtarget)
              have hsh : LiteralShape M (qcaseAutomaton i c cs m) :=
                LiteralShape_qcaseAutomaton_goto hshape i c cs hnoload hmem
                  target updates hac hmemtarget htargetne
              refine ⟨hsh, Or.inr (Or.inl ⟨qupdatedFrom updates 0 cs, ?_, ?_, ?_⟩)⟩
              · exact (qupdatedFrom_length updates 0 cs).trans hlen
              · simpa only [qcaseTarget, hac] using hmemtarget
              · simpa only [qcaseTarget, hac] using
                  (lookup_qcaseAutomaton_target' i c cs m target updates hac)
  · -- the run is in the terminal phase
    rcases hterm with hterm | hterm
    · subst st
      have hn : lookup m acceptName label = none :=
        LiteralShape_lookup_none hshape acceptName label (by simp [acceptName, qloadName])
          (QMachine.literalWellFormed_accept_not_mem_states M hwf)
      rw [hn] at hlook
      simp at hlook
    · subst st
      have hn : lookup m rejectName label = none :=
        LiteralShape_lookup_none hshape rejectName label (by simp [rejectName, qloadName])
          (QMachine.literalWellFormed_reject_not_mem_states M hwf)
      rw [hn] at hlook
      simp at hlook

/-- The invariant of the run of the literal scheme holds along the run. -/
theorem literalRun_invariant (M : QMachine) (hwf : M.LiteralWellFormed) (F : Nat) :
    RunInvariant (LiteralRun M) (literalStrategy M) (M.budget F) :=
  { functional := literalRun_functional M
    preserved := literalRun_preserved M hwf F }

/-! ## The beginning of the run -/

/-- The invariant of the run holds at the beginning of the run of the literal
scheme: the run is in the loading phase, and the automaton it has is the
automaton of the loading phase. -/
theorem literalRun_initial (M : QMachine) :
    LiteralRun M (literalAutomaton M).start (literalAutomaton M) := by
  have hstart : (literalAutomaton M).start = qloadName := by
    rw [literalAutomaton]
    exact qloadAutomaton_start M (qzeroCounters M.counterCount)
  refine ⟨LiteralShape_qloadAutomaton M (qzeroCounters M.counterCount),
    Or.inl ⟨qzeroCounters M.counterCount, by simp [qzeroCounters], hstart, rfl⟩⟩

/-! ## The agreement of the two modes -/

/--
The two modes of the interpreter agree on the program of the literal scheme:
the non-deterministic recognition is the deterministic recognition, trace
included.

The automaton of the run of the literal scheme is functional at every state
the run reaches, and that is what the invariant `LiteralRun` says.
-/
theorem literal_acceptedResultNondet_eq_recognize (M : QMachine) (hwf : M.LiteralWellFormed)
    (input : List String) (F : Nat) :
    acceptedResultNondet input (literalAutomaton M) (literalStrategy M) (M.budget F)
      = acceptedResult input (literalAutomaton M) (literalStrategy M) (M.budget F) := by
  have hinv : RunInvariant (LiteralRun M) (literalStrategy M) (M.budget F) :=
    literalRun_invariant M hwf F
  have hrec : recognizeNondet input (literalAutomaton M) (literalStrategy M) (M.budget F)
      = recognize input (literalAutomaton M) (literalStrategy M) (M.budget F) :=
    recognizeNondet_eq_recognize hinv input (literalAutomaton M) (literalRun_initial M)
  unfold acceptedResultNondet acceptedResult
  rw [hrec]

/-! ## The adequacy of the non-deterministic mode -/

/--
The non-deterministic recognition of the program of the literal scheme accepts
the encoded word when the machine accepts the word it reads.

This is the theorem of Turing-completeness of the paper, in the
non-deterministic mode of the interpreter.
-/
theorem literal_acceptedResultNondet_qcomputation (M : QMachine) (hwf : M.LiteralWellFormed)
    (n : Nat) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation M accepts (M.initialConfig n) σs)
    (F : Nat) (hF : n + σs.length + 2 ≤ F) :
    acceptedResultNondet (literalInput n) (literalAutomaton M) (literalStrategy M) (M.budget F)
      = some accepts := by
  rw [literal_acceptedResultNondet_eq_recognize M hwf (literalInput n) F]
  exact acceptedResult_qcomputation M hwf n accepts σs hcomp F hF

/--
The non-deterministic recognition of the program of the literal scheme accepts
the encoded word when the machine accepts the word it reads, for a budget whose
number of steps is large enough.
-/
theorem literal_acceptedResultNondet_accepts (M : QMachine) (hwf : M.LiteralWellFormed)
    (n : Nat) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation M accepts (M.initialConfig n) σs) :
    ∃ (F : Nat), acceptedResultNondet (literalInput n) (literalAutomaton M)
        (literalStrategy M) (M.budget F) = some accepts := by
  refine ⟨n + σs.length + 2, ?_⟩
  exact literal_acceptedResultNondet_qcomputation M hwf n accepts σs hcomp _ (by omega)

/--
The unbounded computation of the program of the literal scheme terminates in
the non-deterministic mode when the machine halts.
-/
theorem literal_unbounded_terminates_nondet (M : QMachine) (hwf : M.LiteralWellFormed)
    (n : Nat) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation M accepts (M.initialConfig n) σs) :
    UnboundedTerminatesNondet (M.budget 0) (literalInput n) (literalAutomaton M)
        (literalStrategy M) := by
  obtain ⟨F, h⟩ := literal_acceptedResultNondet_accepts M hwf n accepts σs hcomp
  refine ⟨F, accepts, ?_⟩
  have hmax : (M.budget 0).withMaxSteps F = M.budget F := by
    simp [QMachine.budget, Budget.withMaxSteps]
  rw [hmax]
  exact h

end

end Quiver
