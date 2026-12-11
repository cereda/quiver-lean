/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Match
public import Quiver.Eval
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.Recognize
public import Quiver.Programs
public import Quiver.RichCounter
public import Quiver.Literal
public import Quiver.LiteralSim
public import Quiver.Turing
public import Quiver.GuardSound
public import Mathlib.Data.Bool.Basic

/-!
# The run of the literal scheme of the paper

The module `Quiver.Literal` gives the program that the scheme of Section "The
counter machine" produces, and the module `Quiver.LiteralSim` proves that the
rules of that program fire as the machine steps.  This module closes the
argument: the run of the program follows the computation of the machine.

The proof is organised in layers:

* the lookup of a transition, and the effect of an insertion and of a removal
  on it;
* the automaton that results from the firing of the rule of a case, and the
  transitions it holds;
* the selection of the rule of the case that applies, among all the rules of
  the program;
* the step of the run, which is the step of the machine;
* the closure of the run, which is the computation of the machine;
* the loading phase, which counts the symbols of the word;
* the run of the program, which accepts the word of the machine.
-/

namespace Quiver

@[expose] public section

/-! ## The lookup of a transition -/

/-- True when the transition leaves the state on the label. -/
def qleaves (t : Transition) (s : String) (l : Label) : Bool :=
  t.source == s && t.label == l

/-- The transition a key denotes. -/
def qtransOfKey (t : TransKey) : Transition :=
  .mk t.source t.label t.target t.value

/-- The lookup of an automaton is the search for the first transition that
leaves the state on the label. -/
theorem lookup_eq_find? (m : Automaton) (s : String) (l : Label) :
    lookup m s l = m.transitions.find? (fun t => qleaves t s l) := by
  unfold lookup
  congr 1
  funext t
  cases t with
  | mk s l d v => rfl

/-- The search of a transition is not changed by a filter that keeps the
transitions the search finds. -/
theorem find?_filter_keeps {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    ∀ (l : List α), l.find? p = (l.filter q).find? p := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases hp : p x = true
      · have hq : q x = true := h x hp
        simp [hp, hq]
      · by_cases hq : q x = true
        · simp [hq, hp, ih]
        · simp [hq, hp, ih]

/-- The removal of the transitions of a key removes them from the transitions of
the automaton. -/
theorem removeTransition_transitions (m : Automaton) (key : RemovalKey) :
    (removeTransition m key).transitions =
      m.transitions.filter (fun t =>
        !(t.source == key.source && key.labels.any fun x => x == t.label)) := by
  cases m with
  | mk s st ac tr c => rfl

/-- The insertion of a list of transitions appends them to the transitions of
the automaton, and removes the ones that share a key with them. -/
theorem insertTransitions_transitions (m : Automaton) (ts : List TransKey) (h : ts ≠ []) :
    (insertTransitions m ts).transitions =
      m.transitions.filter (fun t =>
        !(ts.map fun k => (k.source, k.label)).any
          (fun k => k.1 == t.source && k.2 == t.label)) ++ ts.map qtransOfKey := by
  cases ts with
  | nil => contradiction
  | cons t ts' =>
      cases m with
      | mk s st ac tr c =>
          simp only [insertTransitions]
          rw [foldl_addTransition_transitions]
          rfl

/-- The insertion of nothing leaves the automaton alone. -/
theorem insertTransitions_nil (m : Automaton) : insertTransitions m [] = m := rfl

/-- The lookup of an automaton is not changed by the removal of the internal
transitions of another state. -/
theorem lookup_removeTransition_internal_ne (m : Automaton) (s0 s : String) (l : Label)
    (hne : s ≠ s0) :
    lookup (removeTransition m ⟨s0, [.internal]⟩) s l = lookup m s l := by
  have hkeep : ∀ a, qleaves a s l = true →
      (!(a.source == s0 && [.internal].any fun x => x == a.label)) = true := by
    intro a ha
    simp only [qleaves, Bool.and_eq_true] at ha
    have hne' : a.source ≠ s0 := by
      intro heq
      have h1 : a.source = s := beq_iff_eq.mp ha.1
      have h2 : a.source = s0 := heq
      exact hne (h2.symm.trans h1).symm
    have hne'' : (a.source == s0) = false := by simp [hne']
    simp [hne'']
  rw [lookup_eq_find?, lookup_eq_find?]
  rw [removeTransition_transitions]
  rw [← find?_filter_keeps hkeep]

/-! ## The lookup after an insertion -/

/--
The lookup of an automaton after an insertion finds the first of the inserted
transitions that has the key.
-/
theorem lookup_insertTransitions_some (m : Automaton) (ts : List TransKey) (s : String)
    (l : Label) (t : Transition)
    (ht : (ts.map qtransOfKey).find? (fun u => qleaves u s l) = some t) :
    lookup (insertTransitions m ts) s l = some t := by
  cases ts with
  | nil => simp at ht
  | cons k ts' =>
      have hne : (k :: ts') ≠ [] := by simp
      rw [lookup_eq_find?]
      rw [insertTransitions_transitions m (k :: ts') hne]
      rw [List.find?_append]
      have hmem : t ∈ (k :: ts').map qtransOfKey := List.mem_of_find?_eq_some ht
      obtain ⟨kk, hkk, hkeq⟩ := List.mem_map.mp hmem
      have hp : qleaves t s l = true :=
        List.find?_some (p := fun u => qleaves u s l) (l := (k :: ts').map qtransOfKey)
          (a := t) ht
      simp only [qleaves, Bool.and_eq_true] at hp
      have hks : kk.source = t.source := by rw [← hkeq]; rfl
      have hkl : kk.label = t.label := by rw [← hkeq]; rfl
      have hnone : (m.transitions.filter (fun u =>
          !((k :: ts').map fun k => (k.source, k.label)).any
            (fun k => k.1 == u.source && k.2 == u.label))).find?
            (fun u => qleaves u s l) = none := by
        apply List.find?_eq_none.mpr
        intro u hu
        have hufilt : ((k :: ts').map fun k => (k.source, k.label)).any
            (fun k => k.1 == u.source && k.2 == u.label) = false := by
          have h := (List.mem_filter.mp hu).2
          exact Bool.eq_false_of_not_eq_true' h
        intro hcon
        simp only [qleaves, Bool.and_eq_true] at hcon
        have h1 : (kk.source == u.source && kk.label == u.label) = true := by
          apply Bool.and_eq_true_iff.mpr
          constructor
          · have hks' : kk.source = s := hks.trans (beq_iff_eq.mp hp.1)
            have hus' : u.source = s := beq_iff_eq.mp hcon.1
            exact beq_iff_eq.mpr (hks'.trans hus'.symm)
          · have hkl' : kk.label = l := hkl.trans (beq_iff_eq.mp hp.2)
            have hul' : u.label = l := beq_iff_eq.mp hcon.2
            exact beq_iff_eq.mpr (hkl'.trans hul'.symm)
        have hany : ((k :: ts').map fun k => (k.source, k.label)).any
            (fun k => k.1 == u.source && k.2 == u.label) = true := by
          apply List.any_eq_true.mpr
          refine ⟨(kk.source, kk.label), ?_, h1⟩
          exact List.mem_map.mpr ⟨kk, hkk, rfl⟩
        rw [hany] at hufilt
        exact Bool.noConfusion hufilt
      rw [hnone]
      simp only [Option.none_or]
      exact ht

/--
The lookup of an automaton after an insertion is not changed, when none of the
inserted transitions has the key.
-/
theorem lookup_insertTransitions_none (m : Automaton) (ts : List TransKey) (s : String)
    (l : Label) (h : ∀ t ∈ ts, ¬ (t.source == s && t.label == l)) :
    lookup (insertTransitions m ts) s l = lookup m s l := by
  cases ts with
  | nil => rw [insertTransitions_nil]
  | cons k ts' =>
      have hne : (k :: ts') ≠ [] := by simp
      rw [lookup_eq_find?, lookup_eq_find?]
      rw [insertTransitions_transitions m (k :: ts') hne]
      rw [List.find?_append]
      have hins : ((k :: ts').map qtransOfKey).find? (fun u => qleaves u s l) = none := by
        apply List.find?_eq_none.mpr
        intro u hu
        obtain ⟨kk, hkk, hkeq⟩ := List.mem_map.mp hu
        have hne2 : ¬ (kk.source == s && kk.label == l) := h kk hkk
        have hks : kk.source = u.source := by rw [← hkeq]; rfl
        have hkl : kk.label = u.label := by rw [← hkeq]; rfl
        intro hcon
        simp only [qleaves, Bool.and_eq_true] at hcon
        apply hne2
        apply Bool.and_eq_true_iff.mpr
        constructor
        · rw [hks]
          exact hcon.1
        · rw [hkl]
          exact hcon.2
      rw [hins]
      simp only [Option.or_none]
      have hkeep : ∀ a, qleaves a s l = true →
          (!((k :: ts').map fun k => (k.source, k.label)).any
            (fun k => k.1 == a.source && k.2 == a.label)) = true := by
        intro a ha
        simp only [qleaves, Bool.and_eq_true] at ha
        have hufilt : ((k :: ts').map fun k => (k.source, k.label)).any
            (fun k => k.1 == a.source && k.2 == a.label) = false := by
          by_contra hcon
          have hp : ((k :: ts').map fun k => (k.source, k.label)).any
              (fun k => k.1 == a.source && k.2 == a.label) = true :=
            Bool.of_not_eq_false hcon
          obtain ⟨kpair, hkpair, hconj⟩ := List.any_eq_true.mp hp
          simp only [Bool.and_eq_true] at hconj
          obtain ⟨kk, hkk, hkeq⟩ := List.mem_map.mp hkpair
          have hne2 : ¬ (kk.source == s && kk.label == l) := h kk hkk
          have hks : kk.source = a.source := by
            have hkk1 : kpair.1 = kk.source := by rw [← hkeq]
            have h2 : kpair.1 = a.source := beq_iff_eq.mp hconj.1
            exact hkk1.symm.trans h2
          have hkl : kk.label = a.label := by
            have hkk2 : kpair.2 = kk.label := by rw [← hkeq]
            have h2 : kpair.2 = a.label := beq_iff_eq.mp hconj.2
            exact hkk2.symm.trans h2
          apply hne2
          apply Bool.and_eq_true_iff.mpr
          constructor
          · rw [hks]
            exact ha.1
          · rw [hkl]
            exact ha.2
        rw [hufilt]
        rfl
      rw [← find?_filter_keeps hkeep]

/-! ## The automaton of the firing of a case -/

/-- The internal transition of the instruction after the firing of the rule of a
case: it leads to the target of the case. -/
theorem lookup_qcaseAutomaton_internal (i : QInstr) (c : QCase) (cs : List Int)
    (m : Automaton) :
    lookup (qcaseAutomaton i c cs m) i.name .internal
      = some ⟨i.name, .internal, qcaseTarget c,
          qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs)⟩ := by
  cases c with
  | mk counter test action =>
      cases action with
      | halt accepts =>
          simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates]
          rw [insertTransitions_nil]
          apply lookup_insertTransitions_some
          simp [qtransOfKey, qleaves]
      | goto target updates =>
          by_cases hne : i.name = target
          · simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates]
            apply lookup_insertTransitions_some
            simp [qtransOfKey, qleaves, hne]
          · simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates]
            rw [lookup_insertTransitions_none (m := insertTransitions
                (removeTransition m ⟨i.name, [.internal]⟩)
                [⟨i.name, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩])
              (ts := [⟨target, .internal, target,
                  qcounterValue (qupdatedFrom updates 0 cs)⟩])
              (s := i.name) (l := .internal) ?_]
            · apply lookup_insertTransitions_some
              simp [qtransOfKey, qleaves]
            · intro t ht
              simp only [List.mem_singleton] at ht
              subst ht
              intro hh
              simp only [Bool.and_eq_true] at hh
              exact hne (beq_iff_eq.mp hh.1).symm

/-- The internal transition of the target of a case is materialised by the
firing of the rule of the case. -/
theorem lookup_qcaseAutomaton_target (i : QInstr) (counter : Nat) (test : QTest)
    (target : String) (updates : List QUpdate) (cs : List Int) (m : Automaton) :
    lookup (qcaseAutomaton i ⟨counter, test, .goto target updates⟩ cs m) target .internal
      = some ⟨target, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩ := by
  simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates]
  apply lookup_insertTransitions_some
  simp [qtransOfKey, qleaves]

/-- The lookup of a state that is neither the instruction nor the target of the
case is not changed by the firing of the rule of the case. -/
theorem lookup_qcaseAutomaton_internal_none (i : QInstr) (c : QCase) (cs : List Int)
    (m : Automaton) (x : String) (hne : x ≠ i.name)
    (htarget : ∀ target updates, c.action = .goto target updates → x ≠ target)
    (hnone : lookup m x .internal = none) :
    lookup (qcaseAutomaton i c cs m) x .internal = none := by
  cases c with
  | mk counter test action =>
      cases action with
      | halt accepts =>
          simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates]
          rw [insertTransitions_nil]
          rw [lookup_insertTransitions_none (m := removeTransition m ⟨i.name, [.internal]⟩)
            (ts := [⟨i.name, .internal, if accepts = true then acceptName else rejectName,
                qcounterValue (qupdatedFrom [] 0 cs)⟩]) (s := x) (l := .internal) ?_]
          · rw [lookup_removeTransition_internal_ne m i.name x .internal hne]
            exact hnone
          · intro t ht
            simp only [List.mem_singleton] at ht
            subst ht
            intro hh
            simp only [Bool.and_eq_true] at hh
            exact hne (beq_iff_eq.mp hh.1).symm
      | goto target updates =>
          simp only [qcaseAutomaton, qcaseTarget, qcaseUpdates]
          rw [lookup_insertTransitions_none (m := insertTransitions
              (removeTransition m ⟨i.name, [.internal]⟩)
              [⟨i.name, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩])
            (ts := [⟨target, .internal, target,
                qcounterValue (qupdatedFrom updates 0 cs)⟩]) (s := x) (l := .internal) ?_]
          · rw [lookup_insertTransitions_none (m := removeTransition m ⟨i.name, [.internal]⟩)
              (ts := [⟨i.name, .internal, target,
                  qcounterValue (qupdatedFrom updates 0 cs)⟩]) (s := x) (l := .internal) ?_]
            · rw [lookup_removeTransition_internal_ne m i.name x .internal hne]
              exact hnone
            · intro t ht
              simp only [List.mem_singleton] at ht
              subst ht
              intro hh
              simp only [Bool.and_eq_true] at hh
              exact hne (beq_iff_eq.mp hh.1).symm
          · intro t ht
            simp only [List.mem_singleton] at ht
            subst ht
            intro hh
            simp only [Bool.and_eq_true] at hh
            exact htarget target updates rfl (beq_iff_eq.mp hh.1).symm

/-! ## The well-formedness of the cases of an instruction -/

/-- Every instruction of a well-formed machine is well formed. -/
theorem allQWellFormedB_mem (M : QMachine) : ∀ (is : List QInstr) (i : QInstr),
    allQWellFormedB M is = true → i ∈ is → QInstr.WellFormedB M i = true := by
  intro is
  induction is with
  | nil => intro i h hi; simp at hi
  | cons j is ih =>
      intro i h hi
      simp only [allQWellFormedB, Bool.and_eq_true] at h
      rw [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact h.1
      · exact ih i h.2 hi

/-- The cases of an instruction of a machine that is well formed for the literal
scheme are well formed. -/
theorem QMachine.literalWellFormed_cases (M : QMachine) (h : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) :
    QCases.WellFormed i.cases ∧ QCases.CountersBelow M.counterCount i.cases ∧
      QCases.TargetsKnown M i.cases := by
  have hwf := QMachine.literalWellFormed_wellFormed M h
  simp only [QMachine.WellFormed] at hwf
  unfold QMachine.WellFormedB at hwf
  have hwfb := Bool.and_eq_true_iff.mp hwf
  have hwfa := Bool.and_eq_true_iff.mp hwfb.1
  have hi' := allQWellFormedB_mem M M.instrs i hwfa.2 hi
  unfold QInstr.WellFormedB at hi'
  have hib := Bool.and_eq_true_iff.mp hi'
  have hia := Bool.and_eq_true_iff.mp hib.1
  exact ⟨hia.2, hia.1, hib.2⟩

/-- The name of the accepting state is a plain name. -/
theorem acceptName_plain : qplainNameB acceptName = true := by
  simp [qplainNameB, acceptName]

/-- The name of the rejecting state is a plain name. -/
theorem rejectName_plain : qplainNameB rejectName = true := by
  simp [qplainNameB, rejectName]

/-- The target of a case that goes on is the name of an instruction of the
machine. -/
theorem QCases.TargetsKnownB_goto (M : QMachine) : ∀ (cases : List QCase) (c : QCase)
    (target : String) (updates : List QUpdate),
    QCases.TargetsKnownB M cases = true → c ∈ cases → c.action = .goto target updates →
    (M.instrAt target).isSome = true := by
  intro cases
  induction cases with
  | nil => intro c target updates h hc ha; simp at hc
  | cons c' cases ih =>
      intro c target updates h hc ha
      simp only [QCases.TargetsKnownB, Bool.and_eq_true] at h
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · cases c with
        | mk counter test action =>
          cases action with
          | halt accepts => cases ha
          | goto target' updates' =>
              rw [ha] at h
              injection ha with htarget hupdates
              subst htarget
              exact h.1
      · exact ih c target updates h.2 hc ha

/-- The name of the target of a case of an instruction of a machine that is well
formed for the literal scheme is a plain name. -/
theorem qplainNameB_qcaseTarget (M : QMachine) (h : M.LiteralWellFormed) (i : QInstr)
    (c : QCase) (hi : i ∈ M.instrs) (hc : c ∈ i.cases) :
    qplainNameB (qcaseTarget c) = true := by
  cases c with
  | mk counter test action =>
      cases action with
      | halt accepts =>
          cases accepts <;> simp [qcaseTarget, acceptName_plain, rejectName_plain]
      | goto target updates =>
          have hknown := QCases.TargetsKnownB_goto M i.cases
            ⟨counter, test, .goto target updates⟩ target updates
            (QMachine.literalWellFormed_cases M h i hi).2.2 hc rfl
          cases hi2 : M.instrAt target with
          | none =>
              rw [hi2] at hknown
              exact Bool.noConfusion hknown
          | some j =>
              have hpl := QMachine.literalWellFormed_instrAt_plain M h target j hi2
              simp only [qcaseTarget]
              rw [hpl]

/-- The target of a case that goes on is the name of an instruction of the
machine. -/
theorem qcaseTarget_goto_mem_states (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (c : QCase) (hi : i ∈ M.instrs) (hc : c ∈ i.cases)
    (target : String) (updates : List QUpdate) (ha : c.action = .goto target updates) :
    target ∈ M.states := by
  have hknown := QCases.TargetsKnownB_goto M i.cases c target updates
    (QMachine.literalWellFormed_cases M hwf i hi).2.2 hc ha
  cases hi2 : M.instrAt target with
  | none =>
      rw [hi2] at hknown
      exact Bool.noConfusion hknown
  | some j =>
      have hmem : j ∈ M.instrs := by
        simp only [QMachine.instrAt] at hi2
        exact List.mem_of_find?_eq_some hi2
      have hname : (j.name == target) = true := by
        simp only [QMachine.instrAt] at hi2
        exact List.find?_some (p := fun k => k.name == target) (l := M.instrs) (a := j) hi2
      have heq : j.name = target := beq_iff_eq.mp hname
      exact List.mem_map.mpr ⟨j, hmem, heq⟩

/-- The accepting state is not the target of a case that goes on. -/
theorem qcaseTarget_goto_ne_accept (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (c : QCase) (hi : i ∈ M.instrs) (hc : c ∈ i.cases) :
    ∀ target updates, c.action = .goto target updates → acceptName ≠ target := by
  intro target updates ha
  have hmem := qcaseTarget_goto_mem_states M hwf i c hi hc target updates ha
  exact fun heq => QMachine.literalWellFormed_accept_not_mem_states M hwf (by rw [heq]; exact hmem)

/-- The rejecting state is not the target of a case that goes on. -/
theorem qcaseTarget_goto_ne_reject (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (c : QCase) (hi : i ∈ M.instrs) (hc : c ∈ i.cases) :
    ∀ target updates, c.action = .goto target updates → rejectName ≠ target := by
  intro target updates ha
  have hmem := qcaseTarget_goto_mem_states M hwf i c hi hc target updates ha
  exact fun heq => QMachine.literalWellFormed_reject_not_mem_states M hwf (by rw [heq]; exact hmem)

/-! ## The selection of the rule of the case that applies -/

/-- None of the rules of a list fires when every rule of the list fails. -/
theorem fireOnce_none_of_all (rs : List Rule) (subject : Value) (st : String) (m : Automaton)
    (b : Budget) (h : ∀ r ∈ rs, tryFireRule r subject st m b = none) :
    fireOnce rs subject st m b = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [fireOnce]
      rw [h r List.mem_cons_self]
      exact ih (fun r' hr' => h r' (List.mem_cons_of_mem r hr'))

/-- None of the rules of an instruction fires against the internal transition of
another instruction. -/
theorem fireOnce_qinstrRules_none_source (M : QMachine) (j : QInstr) (name : String)
    (cs : List Int) (m : Automaton) (b : Budget)
    (hpl : qplainNameB j.name = true) (hne : j.name ≠ name) :
    fireOnce (qinstrRules M j) (subject (Transition.mk name .internal name (qcounterValue cs)))
      name m b = none := by
  simp only [qinstrRules]
  apply fireOnce_none_of_all
  intro r hr
  obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hr
  rw [← hcr]
  exact tryFireRule_qcaseRule_none_source M j c name cs name m b hpl hne

/-- None of the rules of the instructions that come before the instruction the
machine is at fires. -/
theorem fireOnce_qinstrRules_flatMap_none (M : QMachine) : ∀ (pre : List QInstr) (name : String)
    (cs : List Int) (m : Automaton) (b : Budget),
    (∀ j ∈ pre, qplainNameB j.name = true) →
    (∀ j ∈ pre, j.name ≠ name) →
    fireOnce (pre.flatMap (fun j => qinstrRules M j))
      (subject (Transition.mk name .internal name (qcounterValue cs))) name m b = none := by
  intro pre
  induction pre with
  | nil => intro name cs m b hpl hne; rfl
  | cons j pre ih =>
      intro name cs m b hpl hne
      have hnone : fireOnce (qinstrRules M j)
          (subject (Transition.mk name .internal name (qcounterValue cs))) name m b = none :=
        fireOnce_qinstrRules_none_source M j name cs m b (hpl j List.mem_cons_self)
          (hne j List.mem_cons_self)
      rw [List.flatMap_cons, fireOnce_append, hnone]
      exact ih name cs m b (fun j' hj' => hpl j' (List.mem_cons_of_mem j hj'))
        (fun j' hj' => hne j' (List.mem_cons_of_mem j hj'))

/-- The rules of the machine select the rule of the case that applies to the
instruction the machine is at. -/
theorem fireOnce_qmachineRules (M : QMachine) (hwf : M.LiteralWellFormed)
    (pre : List QInstr) (i : QInstr) (post : List QInstr) (c : QCase)
    (cs : List Int) (m : Automaton) (b : Budget)
    (hinstrs : M.instrs = pre ++ i :: post)
    (hk : 1 ≤ M.counterCount)
    (hlen : cs.length = M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel)
    (happ : qcasesApplicable i.cases ⟨i.name, cs⟩ = some c)
    (htarget : qplainNameB (qcaseTarget c) = true) :
    ∃ tr, fireOnce (qmachineRules M)
        (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b
      = some ⟨qcaseEnv i c cs Env.nil, qcaseAutomaton i c cs m, tr⟩ := by
  have hi : i ∈ M.instrs := by rw [hinstrs]; simp
  have hcases := QMachine.literalWellFormed_cases M hwf i hi
  have hpl : qplainNameB i.name = true := QMachine.literalWellFormed_name_plain M hwf i hi
  have hnodup := QMachine.literalWellFormed_states_nodup M hwf
  have hstates : M.states = pre.map QInstr.name ++ (i.name :: post.map QInstr.name) := by
    simp only [QMachine.states, hinstrs, List.map_append, List.map_cons]
  rw [hstates] at hnodup
  have hne' : i.name ∉ pre.map QInstr.name := by
    intro hmem
    exact (List.nodup_append.mp hnodup).2.2 i.name hmem i.name (by simp) rfl
  have hne : ∀ j ∈ pre, j.name ≠ i.name := by
    intro j hj heq
    exact hne' (by rw [← heq]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
  have hnone : fireOnce (pre.flatMap (fun j => qinstrRules M j))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    fireOnce_qinstrRules_flatMap_none M pre i.name cs m b
      (fun j hj => QMachine.literalWellFormed_name_plain M hwf j (by rw [hinstrs]; simp [hj]))
      hne
  obtain ⟨tr, hfire⟩ := fireOnce_qinstrRules_aux M i cs m b hpl hk hlen hrewrite hfuel
    i.cases c hcases.1 hcases.2.1 happ htarget
  have hrules : qmachineRules M
      = pre.flatMap (fun j => qinstrRules M j)
        ++ (qinstrRules M i ++ post.flatMap (fun j => qinstrRules M j)) := by
    simp only [qmachineRules, hinstrs, List.flatMap_append, List.flatMap_cons]
  refine ⟨tr, ?_⟩
  rw [hrules, fireOnce_append, hnone, fireOnce_append]
  simp only [qinstrRules]
  rw [hfire]

/-- The rules of the program select the rule of the case that applies to the
instruction the machine is at. -/
theorem fireOnce_literalRules (M : QMachine) (hwf : M.LiteralWellFormed)
    (pre : List QInstr) (i : QInstr) (post : List QInstr) (c : QCase)
    (cs : List Int) (m : Automaton) (b : Budget)
    (hinstrs : M.instrs = pre ++ i :: post)
    (hk : 1 ≤ M.counterCount)
    (hlen : cs.length = M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel)
    (happ : qcasesApplicable i.cases ⟨i.name, cs⟩ = some c)
    (htarget : qplainNameB (qcaseTarget c) = true) :
    ∃ tr, fireOnce (literalRules M)
        (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b
      = some ⟨qcaseEnv i c cs Env.nil, qcaseAutomaton i c cs m, tr⟩ := by
  have hi : i ∈ M.instrs := by rw [hinstrs]; simp
  have hne : i.name ≠ qloadName := QMachine.literalWellFormed_name_ne_load M hwf i hi
  have hload : tryFireRule (qloadRule M)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    tryFireRule_qloadRule_none M i.name cs i.name m b hne
  have hmarker : tryFireRule (qmarkerRule M)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none :=
    tryFireRule_qmarkerRule_none M i.name cs i.name m b hne
  have hfirst : fireOnce [qloadRule M, qmarkerRule M]
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b = none := by
    simp only [fireOnce]
    rw [hload, hmarker]
  obtain ⟨tr, hfire⟩ := fireOnce_qmachineRules M hwf pre i post c cs m b hinstrs hk hlen
    hrewrite hfuel happ htarget
  refine ⟨tr, ?_⟩
  rw [literalRules, fireOnce_append, hfirst]
  exact hfire

/-! ## The inversion of the steps of the machine -/

/--
The case that applies to a configuration, when the machine steps: the machine
goes on to the target of the case, with the counters the case changes.
-/
theorem QMachine.step_inv (M : QMachine) (σ σ' : QConfig) (h : M.step σ = some σ') :
    ∃ i c target updates,
      M.instrAt σ.state = some i ∧
      i.applicable σ = some c ∧
      c.action = .goto target updates ∧
      σ' = ⟨target, qapplyUpdates updates σ.counters⟩ := by
  unfold QMachine.step QMachine.outcome at h
  by_cases hn : M.instrAt σ.state = none
  · rw [hn] at h
    simp at h
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hi] at h
    simp only [QInstr.outcome] at h
    by_cases hn2 : i.applicable σ = none
    · rw [hn2] at h
      simp at h
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn2
      rw [hc] at h
      simp only at h
      cases hac : c.action with
      | halt accepts =>
          rw [hac] at h
          simp at h
      | goto target updates =>
          rw [hac] at h
          simp only [Option.some.injEq] at h
          exact ⟨i, c, target, updates, hi, hc, hac, h.symm⟩

/--
The case that applies to a configuration, when the machine halts.
-/
theorem QMachine.halt_inv (M : QMachine) (σ : QConfig) (accepts : Bool)
    (h : M.halt σ = some accepts) :
    ∃ i c, M.instrAt σ.state = some i ∧ i.applicable σ = some c ∧
      c.action = .halt accepts := by
  unfold QMachine.halt QMachine.outcome at h
  by_cases hn : M.instrAt σ.state = none
  · rw [hn] at h
    simp at h
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hi] at h
    simp only [QInstr.outcome] at h
    by_cases hn2 : i.applicable σ = none
    · rw [hn2] at h
      simp at h
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hn2
      rw [hc] at h
      simp only at h
      cases hac : c.action with
      | halt accepts' =>
          rw [hac] at h
          simp only [Option.some.injEq] at h
          exact ⟨i, c, hi, hc, hac.trans (congrArg QAction.halt h)⟩
      | goto target updates =>
          rw [hac] at h
          simp at h

/--
The counters, with the changes the updates make on them applied, are the
counters the machine goes to.
-/
theorem qupdatedFrom_zero_eq (updates : List QUpdate) (cs : List Int) :
    qupdatedFrom updates 0 cs = qapplyUpdates updates cs := by
  apply list_eq_of_qcounterAt
  · rw [qupdatedFrom_length, qapplyUpdates_length]
  · intro j hj1 hj2
    have hlen1 : (qupdatedFrom updates 0 cs).length = cs.length :=
      qupdatedFrom_length updates 0 cs
    have hlen2 : (qapplyUpdates updates cs).length = cs.length :=
      qapplyUpdates_length updates cs
    rw [hlen1] at hj1
    rw [hlen2] at hj2
    rw [qupdatedFrom_at updates 0 cs j hj1, qapplyUpdates_at updates cs j hj2]
    rw [Nat.zero_add]

/-- The map of a list without repetitions is injective on the list. -/
theorem nodup_map_injective : ∀ (l : List α) (f : α → β), (l.map f).Nodup →
    ∀ (a b : α), a ∈ l → b ∈ l → f a = f b → a = b := by
  intro l
  induction l with
  | nil => intro f h a b ha hb hab; simp at ha
  | cons x xs ih =>
      intro f h a b ha hb hab
      simp only [List.map_cons, List.nodup_cons] at h
      rw [List.mem_cons] at ha
      rw [List.mem_cons] at hb
      rcases ha with hxa | ha
      · rcases hb with hxb | hb
        · exact hxa.trans hxb.symm
        · exfalso
          apply h.1
          refine List.mem_map.mpr ⟨b, hb, ?_⟩
          exact hxa ▸ hab.symm
      · rcases hb with hxb | hb
        · exfalso
          apply h.1
          refine List.mem_map.mpr ⟨a, ha, ?_⟩
          exact hxb ▸ hab
        · exact ih f h.2 a b ha hb hab

/-- Two distinct instructions of a well-formed machine have distinct names. -/
theorem QMachine.literalWellFormed_name_ne (M : QMachine) (hwf : M.LiteralWellFormed)
    (i j : QInstr) (hi : i ∈ M.instrs) (hj : j ∈ M.instrs) (hne : i ≠ j) :
    i.name ≠ j.name := by
  intro heq
  have hnodup : (M.instrs.map QInstr.name).Nodup :=
    QMachine.literalWellFormed_states_nodup M hwf
  exact hne (nodup_map_injective M.instrs QInstr.name hnodup i j hi hj heq)

/-- The instruction of the machine the given instruction names is itself. -/
theorem QMachine.literalWellFormed_instrAt_self (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : M.instrAt i.name = some i := by
  have hnodup : (M.instrs.map QInstr.name).Nodup :=
    QMachine.literalWellFormed_states_nodup M hwf
  obtain ⟨as, bs, has⟩ := List.mem_iff_append.mp hi
  have hmap : M.instrs.map QInstr.name
      = as.map QInstr.name ++ (i.name :: bs.map QInstr.name) := by
    rw [has, List.map_append, List.map_cons]
  rw [hmap] at hnodup
  have hnd := (List.nodup_append.mp hnodup).2.2
  have hnotas : i ∉ as := by
    intro hmem
    have h1 : i.name ∈ as.map QInstr.name := List.mem_map.mpr ⟨i, hmem, rfl⟩
    have h2 : i.name ∈ i.name :: bs.map QInstr.name := List.mem_cons_self
    exact hnd i.name h1 i.name h2 rfl
  unfold QMachine.instrAt
  refine (List.find?_eq_some_iff_append (p := fun k => k.name == i.name)
    (xs := M.instrs)).mpr ⟨?_, as, bs, has, ?_⟩
  · exact beq_iff_eq.mpr rfl
  · intro a ha
    have hne : a ≠ i := by
      intro heq
      exact hnotas (heq ▸ ha)
    have hmem : a ∈ M.instrs := by
      rw [has]
      exact List.mem_append.mpr (Or.inl ha)
    have hne' : a.name ≠ i.name :=
      QMachine.literalWellFormed_name_ne M hwf a i hmem hi hne
    simp [hne']

/-- The name of an instruction is not the name of the accepting state. -/
theorem QMachine.literalWellFormed_name_ne_accept' (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : i.name ≠ acceptName := by
  intro heq
  exact QMachine.literalWellFormed_accept_not_mem_states M hwf
    (by rw [← heq]; exact List.mem_map.mpr ⟨i, hi, rfl⟩)

/-- The name of an instruction is not the name of the rejecting state. -/
theorem QMachine.literalWellFormed_name_ne_reject' (M : QMachine) (hwf : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : i.name ≠ rejectName := by
  intro heq
  exact QMachine.literalWellFormed_reject_not_mem_states M hwf
    (by rw [← heq]; exact List.mem_map.mpr ⟨i, hi, rfl⟩)

/-! ## The step of the run -/

/-- The rewrite step of the strategy of the program, when a rule fires. -/
theorem rewriteStep_first (rules : List Rule) (subject : Value) (st : String) (m : Automaton)
    (b : Budget) (r : ClauseResult) (h : fireOnce rules subject st m b = some r) :
    rewriteStep .first defaultMaxIterations rules subject st m b
      = ⟨r.automaton, true, true, r.trace⟩ := by
  simp only [rewriteStep]
  rw [h]

/--
The step of the run of the program at the internal transition of the instruction
the machine is at: the run follows the rule of the case that applies, and moves
to the target of that case.
-/
theorem step_qcase (M : QMachine) (hwf : M.LiteralWellFormed)
    (pre : List QInstr) (i : QInstr) (post : List QInstr) (c : QCase)
    (cs : List Int) (m : Automaton) (b : Budget)
    (hinstrs : M.instrs = pre ++ i :: post)
    (hk : 1 ≤ M.counterCount)
    (hlen : cs.length = M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel)
    (happ : qcasesApplicable i.cases ⟨i.name, cs⟩ = some c)
    (htarget : qplainNameB (qcaseTarget c) = true)
    (hlookup : lookup m i.name .internal = some ⟨i.name, .internal, i.name, qcounterValue cs⟩) :
    ∃ tr, step i.name .internal m (literalStrategy M) b
      = ⟨some (qcaseTarget c), qcaseAutomaton i c cs m, tr⟩ := by
  obtain ⟨tr0, hfire⟩ := fireOnce_literalRules M hwf pre i post c cs m b hinstrs hk hlen
    hrewrite hfuel happ htarget
  have hres : rewriteStep .first defaultMaxIterations (literalRules M)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b
      = ⟨qcaseAutomaton i c cs m, true, true, tr0⟩ :=
    rewriteStep_first _ _ _ _ _ _ hfire
  refine ⟨[traceStep i.name .internal
    ⟨i.name, .internal, i.name, qcounterValue cs⟩] ++ tr0, ?_⟩
  simp only [step]
  rw [hlookup]
  simp only [literalStrategy, firstStrategy, hres]
  rw [lookup_qcaseAutomaton_internal i c cs m]
  rfl

/-! ## The loading phase -/

/-- The addition of a state keeps the accepting states of the automaton. -/
theorem addState_accepting (m : Automaton) (state : String) :
    (m.addState state).accepting = m.accepting := by
  cases m with
  | mk s st ac tr c =>
      by_cases h : memString state st = true
      · simp [Automaton.addState, Automaton.states, Automaton.accepting, h]
      · simp [Automaton.addState, Automaton.states, Automaton.accepting, h]

/-- The addition of a transition keeps the accepting states of the automaton. -/
theorem addTransition_accepting (m : Automaton) (source : String) (label : Label)
    (target : String) (value : Value) :
    (m.addTransition source label target value).accepting = m.accepting := by
  cases m with
  | mk s st ac tr c =>
      have h1 : (Automaton.addState (Automaton.mk s st ac tr c) source).accepting = ac :=
        addState_accepting _ _
      have h2 : (Automaton.addState (Automaton.addState (Automaton.mk s st ac tr c) source) target).accepting
          = ac := by
        rw [addState_accepting]
        exact h1
      unfold Automaton.addTransition
      generalize he : Automaton.addState (Automaton.addState (Automaton.mk s st ac tr c) source) target = m2
      cases m2 with
      | mk s' st' ac' tr' c' =>
          simp only [Automaton.accepting]
          have h4 : (Automaton.mk s' st' ac' tr' c').accepting
              = (Automaton.addState (Automaton.addState (Automaton.mk s st ac tr c) source) target).accepting := by
            rw [he]
          have h5 : (Automaton.mk s' st' ac' tr' c').accepting = ac' := rfl
          rw [h5] at h4
          rw [h2] at h4
          exact h4

/-- The addition of a list of transitions keeps the accepting states of the
automaton. -/
theorem foldl_addTransition_accepting (ts : List TransKey) (m : Automaton) :
    (ts.foldl (fun acc t => acc.addTransition t.source t.label t.target t.value) m).accepting
      = m.accepting := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.foldl_cons]
      rw [ih, addTransition_accepting]

/-- The insertion of a list of transitions keeps the accepting states of the
automaton. -/
theorem insertTransitions_accepting (m : Automaton) (ts : List TransKey) :
    (insertTransitions m ts).accepting = m.accepting := by
  cases m with
  | mk s st ac tr c =>
      cases ts with
      | nil => rfl
      | cons t ts' =>
          simp only [insertTransitions]
          rw [foldl_addTransition_accepting]
          rfl

/-- The removal of the transitions of a key keeps the accepting states of the
automaton. -/
theorem removeTransition_accepting (m : Automaton) (key : RemovalKey) :
    (removeTransition m key).accepting = m.accepting := by
  cases m with
  | mk s st ac tr c => rfl

/-- The automaton of the firing of the rule of a case keeps the accepting states
of the automaton. -/
theorem qcaseAutomaton_accepting (i : QInstr) (c : QCase) (cs : List Int) (m : Automaton) :
    (qcaseAutomaton i c cs m).accepting = m.accepting := by
  simp only [qcaseAutomaton]
  rw [insertTransitions_accepting, insertTransitions_accepting, removeTransition_accepting]

/-! ## The closure of the state of the machine -/

/--
The state of the run of the literal scheme when the machine is running: the
run is at the instruction of the machine, the internal transition of that
instruction carries the counters of the machine, and the accepting and the
rejecting states have no internal transition.
-/
def QMachinePhase (m : Automaton) (i : QInstr) (cs : List Int) : Prop :=
  lookup m i.name .internal = some ⟨i.name, .internal, i.name, qcounterValue cs⟩ ∧
  lookup m acceptName .internal = none ∧
  lookup m rejectName .internal = none

/-- The case that applies to a configuration is one of the cases of the
instruction. -/
theorem QInstr.applicable_mem (i : QInstr) (σ : QConfig) (c : QCase)
    (h : i.applicable σ = some c) : c ∈ i.cases := by
  unfold QInstr.applicable at h
  cases h1 : i.cases.find? (fun c => c.test.holds (qcounterAt σ.counters c.counter)) with
  | some c' =>
      rw [h1] at h
      have heq : c' = c := Option.some.inj h
      rw [← heq]
      exact List.mem_of_find?_eq_some h1
  | none =>
      rw [h1] at h
      exact List.mem_of_find?_eq_some h

/--
The closure of the state of the machine follows the chain of the
configurations of a computation of the machine.

The closure ends in the accepting or in the rejecting state, according to the
outcome of the computation.
-/
theorem closeInternally_qmachine (M : QMachine) (hwf : M.LiteralWellFormed)
    (accepts : Bool) (σ : QConfig) (σs : List QConfig) (m : Automaton) (b : Budget)
    (g : Nat) (i : QInstr) (cs : List Int)
    (hi : i ∈ M.instrs)
    (hσ : σ = ⟨i.name, cs⟩)
    (hlen : cs.length = M.counterCount)
    (hinv : QMachinePhase m i cs)
    (haccept : m.accepting = [acceptName])
    (hcomp : QComputation M accepts σ σs)
    (hg : σs.length + 1 ≤ g)
    (hk : 1 ≤ M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ (m' : Automaton) (tr : Trace),
      closeInternally g i.name m (literalStrategy M) b
        = some ⟨g - σs.length, (if accepts then acceptName else rejectName), m', tr⟩ ∧
      m'.accepting = [acceptName] := by
  induction hcomp generalizing m b g i cs with
  | halt hhalt =>
      rename_i σ
      obtain ⟨i', c, hi', happ', hact⟩ := QMachine.halt_inv M σ accepts hhalt
      have hstate : σ.state = i.name := by rw [hσ]
      rw [hstate] at hi'
      have hself : M.instrAt i.name = some i :=
        QMachine.literalWellFormed_instrAt_self M hwf i hi
      have hii : i' = i := by
        rw [hself] at hi'
        exact (Option.some.inj hi').symm
      rw [hii] at hi' happ'
      have hmemc : c ∈ i.cases := QInstr.applicable_mem i σ c happ'
      have htarget : qplainNameB (qcaseTarget c) = true :=
        qplainNameB_qcaseTarget M hwf i c hi hmemc
      have happ : qcasesApplicable i.cases ⟨i.name, cs⟩ = some c := by
        rw [qcasesApplicable_eq i ⟨i.name, cs⟩, ← hσ]
        exact happ'
      obtain ⟨pre, post, hinstrs⟩ := List.mem_iff_append.mp hi
      obtain ⟨tr, hstep⟩ := step_qcase M hwf pre i post c cs m b hinstrs hk hlen hrewrite
        hfuel happ htarget hinv.1
      have hqtarget : qcaseTarget c = (if accepts then acceptName else rejectName) := by
        simp only [qcaseTarget, hact]
      have hg2 : 2 ≤ g := by simpa using hg
      cases g with
      | zero => omega
      | succ fuel =>
          have hstep' : step i.name .internal m (literalStrategy M) b
              = ⟨some (if accepts then acceptName else rejectName),
                  qcaseAutomaton i c cs m, tr⟩ := by
            rw [hstep, hqtarget]
          cases accepts with
          | false =>
              have hnone : lookup (qcaseAutomaton i c cs m) rejectName .internal = none :=
                lookup_qcaseAutomaton_internal_none i c cs m rejectName
                  (QMachine.literalWellFormed_name_ne_reject' M hwf i hi).symm
                  (fun target updates hact' => by
                    rw [hact] at hact'
                    exact QAction.noConfusion hact')
                  hinv.2.2
              have hclose : closeInternally fuel rejectName (qcaseAutomaton i c cs m)
                  (literalStrategy M) b
                  = some (fuel, rejectName, qcaseAutomaton i c cs m, []) :=
                closeInternally_none fuel rejectName (qcaseAutomaton i c cs m)
                  (literalStrategy M) hnone (by omega)
              refine ⟨qcaseAutomaton i c cs m, tr ++ [], ?_, ?_⟩
              rw [closeInternally_unfold fuel i.name m (literalStrategy M)
                ⟨i.name, .internal, i.name, qcounterValue cs⟩ rejectName
                (qcaseAutomaton i c cs m) tr hinv.1 hstep']
              rw [hclose]
              simp
              rw [qcaseAutomaton_accepting i c cs m, haccept]
          | true =>
              have hnone : lookup (qcaseAutomaton i c cs m) acceptName .internal = none :=
                lookup_qcaseAutomaton_internal_none i c cs m acceptName
                  (QMachine.literalWellFormed_name_ne_accept' M hwf i hi).symm
                  (fun target updates hact' => by
                    rw [hact] at hact'
                    exact QAction.noConfusion hact')
                  hinv.2.1
              have hclose : closeInternally fuel acceptName (qcaseAutomaton i c cs m)
                  (literalStrategy M) b
                  = some (fuel, acceptName, qcaseAutomaton i c cs m, []) :=
                closeInternally_none fuel acceptName (qcaseAutomaton i c cs m)
                  (literalStrategy M) hnone (by omega)
              refine ⟨qcaseAutomaton i c cs m, tr ++ [], ?_, ?_⟩
              rw [closeInternally_unfold fuel i.name m (literalStrategy M)
                ⟨i.name, .internal, i.name, qcounterValue cs⟩ acceptName
                (qcaseAutomaton i c cs m) tr hinv.1 hstep']
              rw [hclose]
              simp
              rw [qcaseAutomaton_accepting i c cs m, haccept]
  | step hstepM hr ih =>
      rename_i σ σ' rest
      obtain ⟨i', c, target, updates, hi', happ', hact, hσ'⟩ :=
        QMachine.step_inv M σ σ' hstepM
      have hstate : σ.state = i.name := by rw [hσ]
      rw [hstate] at hi'
      have hself : M.instrAt i.name = some i :=
        QMachine.literalWellFormed_instrAt_self M hwf i hi
      have hii : i' = i := by
        rw [hself] at hi'
        exact (Option.some.inj hi').symm
      rw [hii] at hi' happ'
      have hmemc : c ∈ i.cases := QInstr.applicable_mem i σ c happ'
      have htarget : qplainNameB (qcaseTarget c) = true :=
        qplainNameB_qcaseTarget M hwf i c hi hmemc
      have happ : qcasesApplicable i.cases ⟨i.name, cs⟩ = some c := by
        rw [qcasesApplicable_eq i ⟨i.name, cs⟩, ← hσ]
        exact happ'
      have hceq : c = ⟨c.counter, c.test, .goto target updates⟩ := by
        cases c with
        | mk counter test action =>
            cases action with
            | halt accepts => cases hact
            | goto target' updates' =>
                injection hact with h1 h2
                subst h1
                subst h2
                rfl
      have hqtarget : qcaseTarget c = target := by
        simp only [qcaseTarget, hact]
      have hcs' : σ'.counters = qupdatedFrom updates 0 cs := by
        rw [hσ']
        have hcounters : σ.counters = cs := by rw [hσ]
        rw [hcounters]
        exact (qupdatedFrom_zero_eq updates cs).symm
      have hlen' : σ'.counters.length = M.counterCount := by
        rw [hcs']
        exact (qupdatedFrom_length updates 0 cs).trans hlen
      obtain ⟨j, hj, hjname⟩ := List.mem_map.mp
        (qcaseTarget_goto_mem_states M hwf i c hi hmemc target updates hact)
      have hinv' : QMachinePhase (qcaseAutomaton i c cs m) j σ'.counters := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hjname, hceq, lookup_qcaseAutomaton_target i c.counter c.test target updates cs m,
            hcs']
        · apply lookup_qcaseAutomaton_internal_none i c cs m acceptName
          · exact (QMachine.literalWellFormed_name_ne_accept' M hwf i hi).symm
          · exact qcaseTarget_goto_ne_accept M hwf i c hi hmemc
          · exact hinv.2.1
        · apply lookup_qcaseAutomaton_internal_none i c cs m rejectName
          · exact (QMachine.literalWellFormed_name_ne_reject' M hwf i hi).symm
          · exact qcaseTarget_goto_ne_reject M hwf i c hi hmemc
          · exact hinv.2.2
      have hσ'' : σ' = ⟨j.name, σ'.counters⟩ := by
        rw [hσ']
        congr 1
        exact hjname.symm
      obtain ⟨pre, post, hinstrs⟩ := List.mem_iff_append.mp hi
      obtain ⟨tr, hstep⟩ := step_qcase M hwf pre i post c cs m b hinstrs hk hlen hrewrite
        hfuel happ htarget hinv.1
      have hstep' : step i.name .internal m (literalStrategy M) b
          = ⟨some target, qcaseAutomaton i c cs m, tr⟩ := by
        rw [hstep, hqtarget]
      have hg' : rest.length + 2 ≤ g := by
        have h := hg
        rw [List.length_cons] at h
        omega
      cases g with
      | zero => omega
      | succ fuel =>
          have hgrest : rest.length + 1 ≤ fuel := by omega
          obtain ⟨m', tr', hclose, haccept'⟩ := ih (qcaseAutomaton i c cs m) b fuel j σ'.counters hj
            hσ'' hlen' hinv' (by rw [qcaseAutomaton_accepting i c cs m, haccept]) hgrest hrewrite hfuel
          rw [hjname] at hclose
          refine ⟨m', tr ++ tr', ?_, haccept'⟩
          rw [closeInternally_unfold fuel i.name m (literalStrategy M)
            ⟨i.name, .internal, i.name, qcounterValue cs⟩ target
            (qcaseAutomaton i c cs m) tr hinv.1 hstep']
          rw [hclose]
          rw [show (σ' :: rest).length = rest.length + 1 by simp]
          simp only [Option.some.injEq]
          apply Prod.ext
          · omega
          · apply Prod.ext
            · rfl
            · apply Prod.ext
              · rfl
              · rfl

/-! ## The loading phase -/

/-- The transitions of a list of transitions, added one by one. -/
theorem foldl_addTransition_transitions' (ts : List Transition) (m : Automaton) :
    (ts.foldl (fun acc t => acc.addTransition t.source t.label t.target t.value) m).transitions
      = m.transitions ++ ts := by
  induction ts generalizing m with
  | nil => simp
  | cons t ts ih =>
      cases t with
      | mk source label target value =>
          simp only [List.foldl_cons]
          rw [ih, addTransition_transitions]
          simp

/-- The transitions of the automaton of the mapping are the transitions it was
given. -/
theorem mkAutomaton_transitions (start : String) (accepting : List String)
    (ts : List Transition) :
    (mkAutomaton start accepting ts).transitions = ts := by
  simp only [mkAutomaton]
  rw [foldl_addTransition_transitions']
  rfl

/-- The addition of a list of transitions keeps the accepting states of the
automaton. -/
theorem foldl_addTransition_accepting' (ts : List Transition) (m : Automaton) :
    (ts.foldl (fun acc t => acc.addTransition t.source t.label t.target t.value) m).accepting
      = m.accepting := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.foldl_cons]
      rw [ih, addTransition_accepting]

/-- The accepting states of the automaton of the mapping are the ones it was
given. -/
theorem mkAutomaton_accepting (start : String) (accepting : List String)
    (ts : List Transition) :
    (mkAutomaton start accepting ts).accepting = accepting := by
  simp only [mkAutomaton]
  rw [foldl_addTransition_accepting']
  rfl

/-- The transitions of the automaton of the loading phase. -/
theorem qloadAutomaton_transitions (M : QMachine) (cs : List Int) :
    (qloadAutomaton M cs).transitions =
      [⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩,
       ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩] := by
  simp only [qloadAutomaton]
  rfl

/-- The accepting states of the automaton of the loading phase: the accepting
state of the program, and nothing else. -/
theorem qloadAutomaton_accepting (M : QMachine) (cs : List Int) :
    (qloadAutomaton M cs).accepting = [acceptName] := by
  simp only [qloadAutomaton]
  rfl

/-- The states of the automaton of the loading phase: the loading state, the
accepting state, and the state the machine starts at. -/
theorem qloadAutomaton_states (M : QMachine) (cs : List Int) :
    (qloadAutomaton M cs).states = [qloadName, acceptName, M.start] := by
  simp only [qloadAutomaton]
  rfl

/-- The initial state of the automaton of the loading phase: the loading
state. -/
theorem qloadAutomaton_start (M : QMachine) (cs : List Int) :
    (qloadAutomaton M cs).start = qloadName := by
  simp only [qloadAutomaton]
  rfl

/-- The transition that reads a symbol of the word leaves the loading state. -/
theorem qleaves_load (cs : List Int) :
    qleaves ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩ qloadName
      (.symbol loadSymbol) = true := by
  simp [qleaves, loadSymbol, qloadName]

/-- The transition that reads the marker does not leave the loading state on the
symbol of the word. -/
theorem qleaves_load_marker (cs : List Int) :
    ¬ (qleaves ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩ qloadName
      (.symbol markerName) = true) := by
  simp [qleaves, loadSymbol, qloadName, markerName]

/-- The transition that reads the marker leaves the loading state. -/
theorem qleaves_marker (M : QMachine) (cs : List Int) :
    qleaves ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ qloadName
      (.symbol markerName) = true := by
  simp [qleaves, markerName, qloadName]

/-- The transition that reads a symbol of the word does not leave a state on the
internal marker. -/
theorem qleaves_internal (cs : List Int) (x : String) :
    ¬ (qleaves ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩ x .internal = true) := by
  simp [qleaves, loadSymbol, qloadName]

/-- The transition that reads the marker does not leave a state on the internal
marker. -/
theorem qleaves_marker_internal (M : QMachine) (cs : List Int) (x : String) :
    ¬ (qleaves ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ x .internal = true) := by
  simp [qleaves, markerName, qloadName]

/-- The transition that reads a symbol of the word. -/
theorem lookup_qloadAutomaton_load (M : QMachine) (cs : List Int) :
    lookup (qloadAutomaton M cs) qloadName (.symbol loadSymbol)
      = some ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩ := by
  rw [lookup_eq_find?]
  rw [qloadAutomaton_transitions]
  rw [List.find?_cons_of_pos (p := fun t => qleaves t qloadName (.symbol loadSymbol))
    (a := Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs))
    (h := qleaves_load cs)]

/-- The transition that reads the marker. -/
theorem lookup_qloadAutomaton_marker (M : QMachine) (cs : List Int) :
    lookup (qloadAutomaton M cs) qloadName (.symbol markerName)
      = some ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ := by
  rw [lookup_eq_find?]
  rw [qloadAutomaton_transitions]
  rw [List.find?_cons_of_neg (p := fun t => qleaves t qloadName (.symbol markerName))
    (a := Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs))
    (h := qleaves_load_marker cs)]
  rw [List.find?_cons_of_pos (p := fun t => qleaves t qloadName (.symbol markerName))
    (a := Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs))
    (h := qleaves_marker M cs)]

/-- The automaton of the loading phase has no internal transition. -/
theorem lookup_qloadAutomaton_internal (M : QMachine) (cs : List Int) (x : String) :
    lookup (qloadAutomaton M cs) x .internal = none := by
  rw [lookup_eq_find?]
  rw [qloadAutomaton_transitions]
  rw [List.find?_cons_of_neg (p := fun t => qleaves t x .internal)
    (a := Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs))
    (h := qleaves_internal cs x)]
  rw [List.find?_cons_of_neg (p := fun t => qleaves t x .internal)
    (a := Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs))
    (h := qleaves_marker_internal M cs x)]
  rfl

/-! ## The counters of the loading phase -/

/-- The counters after one more symbol of the word has been read: the first
counter is one greater. -/
def qloadCounters (cs : List Int) : List Int := qupdatedFrom [⟨0, 1⟩] 0 cs

/-- The counters after `n` symbols of the word have been read. -/
def qloadCountersN : Nat → List Int → List Int
  | 0, cs => cs
  | n + 1, cs => qloadCountersN n (qloadCounters cs)

/-- The change the update of the loading phase makes on the counters: the first
counter grows by one, and the others do not change. -/
theorem qupdatedFrom_load_cons (c : Int) (cs : List Int) :
    qupdatedFrom [⟨0, 1⟩] 0 (c :: cs) = (c + 1) :: cs := by
  rw [qupdatedFrom_zero_eq]
  simp [qapplyUpdates, qaddAt]

/-- The counters of the loading phase, when there are none. -/
theorem qupdatedFrom_load_nil : qupdatedFrom [⟨0, 1⟩] 0 [] = [] := by
  rw [qupdatedFrom_zero_eq]
  simp [qapplyUpdates, qaddAt]

/-- The counters after one more symbol of the word has been read, when there
are none. -/
theorem qloadCounters_nil : qloadCounters [] = [] := by
  rw [qloadCounters, qupdatedFrom_load_nil]

/-- The counters after one more symbol of the word has been read: the first
counter is one greater. -/
theorem qloadCounters_cons (c : Int) (cs : List Int) :
    qloadCounters (c :: cs) = (c + 1) :: cs := by
  rw [qloadCounters, qupdatedFrom_load_cons]

/-- The number of counters does not change in the loading phase. -/
theorem qloadCounters_length (cs : List Int) : (qloadCounters cs).length = cs.length :=
  qupdatedFrom_length [⟨0, 1⟩] 0 cs

/-- The counters of the loading phase, when there are none. -/
theorem qloadCountersN_nil (n : Nat) : qloadCountersN n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [qloadCountersN, qloadCounters_nil, ih]

/-- Reading one more symbol and then `n` more symbols is the same as reading
`n + 1` symbols. -/
theorem qloadCountersN_succ (n : Nat) (cs : List Int) :
    qloadCountersN (n + 1) cs = qloadCounters (qloadCountersN n cs) := by
  have h : ∀ (n : Nat) (cs : List Int),
      qloadCountersN n (qloadCounters cs) = qloadCounters (qloadCountersN n cs) := by
    intro n
    induction n with
    | zero => intro cs; rfl
    | succ n ih =>
        intro cs
        rw [qloadCountersN, qloadCountersN, ih, ih]
  rw [qloadCountersN, h]

/-- Reading `n` symbols changes the first counter by `n`, and leaves the others
alone. -/
theorem qloadCountersN_cons : ∀ (n : Nat) (c : Int) (k : Nat),
    qloadCountersN n (c :: List.replicate k 0) = (c + Int.ofNat n) :: List.replicate k 0 := by
  intro n
  induction n with
  | zero =>
      intro c k
      rw [qloadCountersN]
      simp
  | succ n ih =>
      intro c k
      rw [qloadCountersN, qloadCounters_cons, ih]
      have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
        rw [← Nat.succ_eq_add_one]
        exact (Int.ofNat_add_one_out n).symm
      have h2 : (c + 1) + Int.ofNat n = c + (Int.ofNat n + 1) := by
        calc
          (c + 1) + Int.ofNat n = c + (1 + Int.ofNat n) := Int.add_assoc _ _ _
          _ = c + (Int.ofNat n + 1) := by
            have h3 : (1 : Int) + Int.ofNat n = Int.ofNat n + 1 := Int.add_comm _ _
            rw [h3]
      rw [h1, h2]

/-- The counters the machine starts at are the first counter set to the length
of the word, and the others set to zero. -/
theorem qinitialCounters_succ (k n : Nat) :
    qinitialCounters (Nat.succ k) n = Int.ofNat n :: List.replicate k 0 := by
  simp only [qinitialCounters]
  have h : Nat.succ k - 1 = k := by omega
  rw [h]

/-- The counters of the loading phase, after `n` symbols of the word have been
read, are the counters the machine starts at. -/
theorem qloadCountersN_initial (M : QMachine) (n : Nat) :
    qloadCountersN n (qzeroCounters M.counterCount) = qinitialCounters M.counterCount n := by
  cases M.counterCount with
  | zero =>
      rw [qzeroCounters, qinitialCounters]
      exact qloadCountersN_nil n
  | succ k =>
      have h1 : qzeroCounters (Nat.succ k) = 0 :: List.replicate k 0 := by
        simp only [qzeroCounters]
        rw [Nat.succ_eq_add_one, List.replicate_succ]
      rw [h1, qinitialCounters_succ]
      have h := qloadCountersN_cons n 0 k
      rw [h]
      simp

/--
The automaton that results from the firing of the rule of the loading phase is
the automaton of the loading phase with the counters the rule computes: the
rule replaces the transition that reads a symbol of the word, and the
transition that reads the marker.
-/
theorem insertTransitions_qloadAutomaton (M : QMachine) (cs : List Int) :
    insertTransitions (insertTransitions (qloadAutomaton M cs)
      [⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue (qloadCounters cs)⟩])
      [⟨qloadName, .symbol markerName, M.start, qcounterValue (qloadCounters cs)⟩]
    = qloadAutomaton M (qloadCounters cs) := by
  simp only [qloadAutomaton, insertTransitions, List.foldl_cons, List.foldl_nil,
    List.map_cons, List.map_nil, List.any_cons, List.any_nil, List.filter_cons]
  simp [trans, qloadName, loadSymbol, markerName, Automaton.addTransition, Automaton.addState,
    memString, Automaton.states]

/-! ## The names of the loading phase -/

/-- The name of the loading state is a plain name. -/
theorem qloadName_plain : qplainNameB qloadName = true := by
  simp [qplainNameB, qloadName]

/-- The name of the symbol of the word is a plain name. -/
theorem loadSymbol_plain : qplainNameB loadSymbol = true := by
  simp [qplainNameB, loadSymbol]

/-- The name of the marker is a plain name. -/
theorem markerName_plain : qplainNameB markerName = true := by
  simp [qplainNameB, markerName]

/-- A plain name is not the name of the variable of the target of the
transition. -/
theorem qplain_ne_to (name : String) (hpl : qplainNameB name = true) : name ≠ "$to" := by
  intro h
  have h1 : "$to".startsWith "$" = true := by simp
  have hnames := qplainNameB_eq name hpl
  have h2 : name.startsWith "$" = true := by rw [h]; exact h1
  exact Bool.noConfusion (h2.symm.trans hnames.2.1)

/-- The name of the variable of a counter is not the name of the variable of the
target of the transition. -/
theorem qcounterVarName_ne_to (p : Nat) : qcounterVarName p ≠ "$to" := by
  intro h
  have h1 : "$to".toList = "$c".toList ++ (toString (p + 1)).toList := by
    rw [show qcounterVarName p = "$c" ++ toString (p + 1) from rfl] at h
    rw [← h]
    exact String.toList_append
  have h2 : "$to".toList = ['$', 't', 'o'] := by rfl
  have h3 : "$c".toList = ['$', 'c'] := by rfl
  rw [h2, h3] at h1
  rw [List.cons_append] at h1
  have h4 := List.cons.inj h1
  have h5 : 't' = 'c' := List.cons.inj h4.2 |>.1
  exact absurd h5 (by decide)

/-- The name of the variable of a counter is not a plain name. -/
theorem qcounterVarName_ne_plain (p : Nat) (name : String) (hpl : qplainNameB name = true) :
    qcounterVarName p ≠ name := by
  intro h
  have h1 : (qcounterVarName p).startsWith "$" = true := qcounterVarName_isVar p
  rw [h] at h1
  have hnames := qplainNameB_eq name hpl
  exact Bool.noConfusion (h1.symm.trans hnames.2.1)

/-- The start state of a machine that is well formed for the literal scheme is
the name of an instruction, and it is a plain name. -/
theorem QMachine.literalWellFormed_start_plain (M : QMachine) (hwf : M.LiteralWellFormed) :
    qplainNameB M.start = true := by
  have hwf' := QMachine.literalWellFormed_wellFormed M hwf
  simp only [QMachine.WellFormed] at hwf'
  unfold QMachine.WellFormedB at hwf'
  have h := Bool.and_eq_true_iff.mp hwf'
  have hstart : (M.instrAt M.start).isSome = true := h.2
  cases hi : M.instrAt M.start with
  | none =>
      rw [hi] at hstart
      exact Bool.noConfusion hstart
  | some j =>
      exact QMachine.literalWellFormed_instrAt_plain M hwf M.start j hi

/-- The start state of a machine that is well formed for the literal scheme is
the name of an instruction of the machine. -/
theorem QMachine.literalWellFormed_start (M : QMachine) (hwf : M.LiteralWellFormed) :
    ∃ i, M.instrAt M.start = some i ∧ i ∈ M.instrs ∧ i.name = M.start := by
  have hwf' := QMachine.literalWellFormed_wellFormed M hwf
  simp only [QMachine.WellFormed] at hwf'
  unfold QMachine.WellFormedB at hwf'
  have h := Bool.and_eq_true_iff.mp hwf'
  have hstart : (M.instrAt M.start).isSome = true := h.2
  have hne : M.instrAt M.start ≠ none := by
    cases hi : M.instrAt M.start with
    | none =>
        rw [hi] at hstart
        change false = true at hstart
        exact fun _ => (Bool.false_ne_true hstart).elim
    | some j =>
        simp
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : i ∈ M.instrs := by
    simp only [QMachine.instrAt] at hi
    exact List.mem_of_find?_eq_some hi
  have hname : (i.name == M.start) = true := by
    simp only [QMachine.instrAt] at hi
    exact List.find?_some (p := fun j => j.name == M.start) (l := M.instrs) (a := i) hi
  exact ⟨i, hi, hmem, beq_iff_eq.mp hname⟩

/-! ## The environment of the loading phase -/

/-- The environment the matching of the pattern of the loading phase produces:
the target of the transition, and every counter. -/
def qloadEnv (cs : List Int) : Env :=
  qcounterEnvOnFrom cs 0 (Env.nil.insert "$to" (.symbolOf qloadName))

/-- The environment the matching of the pattern of the marker produces: the
target of the transition, and every counter. -/
def qmarkerEnv (M : QMachine) (cs : List Int) : Env :=
  qcounterEnvOnFrom cs 0 (Env.nil.insert "$to" (.symbolOf M.start))

/-- The environment of the loading phase binds the target of the transition. -/
theorem qloadEnv_lookup_to (cs : List Int) :
    (qloadEnv cs).lookup "$to" = some (.symbolOf qloadName) := by
  have hne : ∀ j, j < cs.length → "$to" ≠ qcounterVarName (0 + j) := by
    intro j hj
    rw [Nat.zero_add]
    exact (qcounterVarName_ne_to j).symm
  have h := qcounterEnvOnFrom_lookup_ne cs 0 (Env.nil.insert "$to" (.symbolOf qloadName)) "$to" hne
  simp only [qloadEnv]
  rw [h]
  exact Env.lookup_insert_same _ _ _

/-- The environment of the marker binds the target of the transition. -/
theorem qmarkerEnv_lookup_to (M : QMachine) (cs : List Int) :
    (qmarkerEnv M cs).lookup "$to" = some (.symbolOf M.start) := by
  have hne : ∀ j, j < cs.length → "$to" ≠ qcounterVarName (0 + j) := by
    intro j hj
    rw [Nat.zero_add]
    exact (qcounterVarName_ne_to j).symm
  have h := qcounterEnvOnFrom_lookup_ne cs 0 (Env.nil.insert "$to" (.symbolOf M.start)) "$to" hne
  simp only [qmarkerEnv]
  rw [h]
  exact Env.lookup_insert_same _ _ _

/-- The environment of the loading phase binds every counter to its own value. -/
theorem qloadEnv_counter (cs : List Int) (j : Nat) (hj : j < cs.length) :
    (qloadEnv cs).lookup (qcounterVarName j) = some (.int (qcounterAt cs j)) := by
  have h := qcounterEnvOnFrom_lookup cs 0 (Env.nil.insert "$to" (.symbolOf qloadName)) j hj
  simp only [qloadEnv]
  simpa using h

/-- The environment of the marker binds every counter to its own value. -/
theorem qmarkerEnv_counter (M : QMachine) (cs : List Int) (j : Nat) (hj : j < cs.length) :
    (qmarkerEnv M cs).lookup (qcounterVarName j) = some (.int (qcounterAt cs j)) := by
  have h := qcounterEnvOnFrom_lookup cs 0 (Env.nil.insert "$to" (.symbolOf M.start)) j hj
  simp only [qmarkerEnv]
  simpa using h

/-- The environment of the loading phase does not bind a name that is not the
name of a variable of a counter. -/
theorem qloadEnv_lookup_ne (cs : List Int) (x : String)
    (hx : ∀ j, j < cs.length → x ≠ qcounterVarName j) :
    (qloadEnv cs).lookup x = (Env.nil.insert "$to" (.symbolOf qloadName)).lookup x := by
  have hne : ∀ j, j < cs.length → x ≠ qcounterVarName (0 + j) := by
    intro j hj
    rw [Nat.zero_add]
    exact hx j hj
  have h := qcounterEnvOnFrom_lookup_ne cs 0 (Env.nil.insert "$to" (.symbolOf qloadName)) x hne
  simp only [qloadEnv]
  exact h

/-- The environment of the marker does not bind a name that is not the name of a
variable of a counter. -/
theorem qmarkerEnv_lookup_ne (M : QMachine) (cs : List Int) (x : String)
    (hx : ∀ j, j < cs.length → x ≠ qcounterVarName j) :
    (qmarkerEnv M cs).lookup x = (Env.nil.insert "$to" (.symbolOf M.start)).lookup x := by
  have hne : ∀ j, j < cs.length → x ≠ qcounterVarName (0 + j) := by
    intro j hj
    rw [Nat.zero_add]
    exact hx j hj
  have h := qcounterEnvOnFrom_lookup_ne cs 0 (Env.nil.insert "$to" (.symbolOf M.start)) x hne
  simp only [qmarkerEnv]
  exact h

/-! ## The matching of the patterns of the loading phase -/

/-- The matching of the pattern of the loading phase: the pattern binds the
target of the transition, and every counter. -/
theorem matchTerm_qloadPattern (M : QMachine) (cs : List Int)
    (hlen : cs.length = M.counterCount) :
    matchTerm (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      Env.nil = some (qloadEnv cs) := by
  have hnames := qplainNameB_eq qloadName qloadName_plain
  have hsrc : matchTerm (.sym qloadName) (.symbolOf qloadName) Env.nil = some Env.nil :=
    matchTerm_sym_literal qloadName Env.nil hnames.1 hnames.2.1 hnames.2.2
  have hnames2 := qplainNameB_eq loadSymbol loadSymbol_plain
  have hlbl : matchTerm (.sym loadSymbol) (.symbol (.symbol loadSymbol)) Env.nil = some Env.nil :=
    matchTerm_sym_literal loadSymbol Env.nil hnames2.1 hnames2.2.1 hnames2.2.2
  have hleft : matchTerm (.pair (.sym qloadName) (.sym loadSymbol))
      (.pair (.symbolOf qloadName) (.symbol (.symbol loadSymbol))) Env.nil = some Env.nil := by
    rw [matchTerm_pair _ _ _ _ _ _ hsrc]
    exact hlbl
  have hto : matchTerm (.sym "$to") (.symbolOf qloadName) Env.nil
      = some (Env.nil.insert "$to" (.symbolOf qloadName)) :=
    matchTerm_sym_var_fresh "$to" (.symbolOf qloadName) Env.nil (by simp) (by simp)
      (by simp [Env.lookup])
  have hfree : ∀ j, j < cs.length →
      (Env.nil.insert "$to" (.symbolOf qloadName)).lookup (qcounterVarName (0 + j)) = none := by
    intro j hj
    rw [Nat.zero_add]
    rw [Env.lookup_insert_ne_prop Env.nil "$to" (qcounterVarName j) (.symbolOf qloadName)
      (qcounterVarName_ne_to j).symm]
    simp [Env.lookup]
  have hval : matchTerm (qloadPattern M.counterCount) (qcounterValue cs)
      (Env.nil.insert "$to" (.symbolOf qloadName))
      = some (qcounterEnvOnFrom cs 0 (Env.nil.insert "$to" (.symbolOf qloadName))) :=
    matchTerm_qcounterVarsPatternFrom M.counterCount cs 0
      (Env.nil.insert "$to" (.symbolOf qloadName)) hlen hfree
  have hright : matchTerm (.pair (.sym "$to") (qloadPattern M.counterCount))
      (.pair (.symbolOf qloadName) (qcounterValue cs)) Env.nil
      = some (qcounterEnvOnFrom cs 0 (Env.nil.insert "$to" (.symbolOf qloadName))) := by
    rw [matchTerm_pair _ _ _ _ _ _ hto]
    exact hval
  show matchTerm (.arrow (.pair (.sym qloadName) (.sym loadSymbol))
      (.pair (.sym "$to") (qloadPattern M.counterCount)))
    (.pair (.pair (.symbolOf qloadName) (.symbol (.symbol loadSymbol)))
      (.pair (.symbolOf qloadName) (qcounterValue cs))) Env.nil = some (qloadEnv cs)
  rw [matchTerm_arrow _ _ _ _ _ _ hleft]
  rw [hright]
  rfl

/-- The matching of the pattern of the marker: the pattern binds the target of
the transition, and every counter. -/
theorem matchTerm_qmarkerPattern (M : QMachine) (cs : List Int)
    (hlen : cs.length = M.counterCount) :
    matchTerm (patLit qloadName markerName "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      Env.nil = some (qmarkerEnv M cs) := by
  have hnames := qplainNameB_eq qloadName qloadName_plain
  have hsrc : matchTerm (.sym qloadName) (.symbolOf qloadName) Env.nil = some Env.nil :=
    matchTerm_sym_literal qloadName Env.nil hnames.1 hnames.2.1 hnames.2.2
  have hnames2 := qplainNameB_eq markerName markerName_plain
  have hlbl : matchTerm (.sym markerName) (.symbol (.symbol markerName)) Env.nil = some Env.nil :=
    matchTerm_sym_literal markerName Env.nil hnames2.1 hnames2.2.1 hnames2.2.2
  have hleft : matchTerm (.pair (.sym qloadName) (.sym markerName))
      (.pair (.symbolOf qloadName) (.symbol (.symbol markerName))) Env.nil = some Env.nil := by
    rw [matchTerm_pair _ _ _ _ _ _ hsrc]
    exact hlbl
  have hto : matchTerm (.sym "$to") (.symbolOf M.start) Env.nil
      = some (Env.nil.insert "$to" (.symbolOf M.start)) :=
    matchTerm_sym_var_fresh "$to" (.symbolOf M.start) Env.nil (by simp) (by simp)
      (by simp [Env.lookup])
  have hfree : ∀ j, j < cs.length →
      (Env.nil.insert "$to" (.symbolOf M.start)).lookup (qcounterVarName (0 + j)) = none := by
    intro j hj
    rw [Nat.zero_add]
    rw [Env.lookup_insert_ne_prop Env.nil "$to" (qcounterVarName j) (.symbolOf M.start)
      (qcounterVarName_ne_to j).symm]
    simp [Env.lookup]
  have hval : matchTerm (qloadPattern M.counterCount) (qcounterValue cs)
      (Env.nil.insert "$to" (.symbolOf M.start))
      = some (qcounterEnvOnFrom cs 0 (Env.nil.insert "$to" (.symbolOf M.start))) :=
    matchTerm_qcounterVarsPatternFrom M.counterCount cs 0
      (Env.nil.insert "$to" (.symbolOf M.start)) hlen hfree
  have hright : matchTerm (.pair (.sym "$to") (qloadPattern M.counterCount))
      (.pair (.symbolOf M.start) (qcounterValue cs)) Env.nil
      = some (qcounterEnvOnFrom cs 0 (Env.nil.insert "$to" (.symbolOf M.start))) := by
    rw [matchTerm_pair _ _ _ _ _ _ hto]
    exact hval
  show matchTerm (.arrow (.pair (.sym qloadName) (.sym markerName))
      (.pair (.sym "$to") (qloadPattern M.counterCount)))
    (.pair (.pair (.symbolOf qloadName) (.symbol (.symbol markerName)))
      (.pair (.symbolOf M.start) (qcounterValue cs))) Env.nil = some (qmarkerEnv M cs)
  rw [matchTerm_arrow _ _ _ _ _ _ hleft]
  rw [hright]
  rfl

/-! ## The evaluation of the terms of the loading phase -/

/-- The evaluation of the term of a transition: the term denotes the
transition `(source, label) -> (target, value)`. -/
theorem eval_ins (src label target : String) (val : Expr) (env : Env)
    (st : String) (m : Automaton) (b : Budget) (vt vv : Value)
    (hsrc : env.lookup src = none)
    (hlabel : env.lookup label = none)
    (htarget : evalExpr ((b.evalFuel - 1) - 1) (.sym target) env st m = some (vt, m, []))
    (hval : evalExpr ((b.evalFuel - 1) - 1) val env st m = some (vv, m, []))
    (hfuel : 3 ≤ b.evalFuel) :
    eval (ins src label target val) env st m b
      = some (.pair (.pair (.symbolOf src) (.symbolOf label))
        (.pair vt vv), m, []) := by
  have hl1 : evalExpr ((b.evalFuel - 1) - 1) (.sym src) env st m
      = some (.symbolOf src, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) src env st m (by omega) hsrc]
  have hl2 : evalExpr ((b.evalFuel - 1) - 1) (.sym label) env st m
      = some (.symbolOf label, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) label env st m (by omega) hlabel]
  have hl : evalExpr (b.evalFuel - 1) (.pair (.sym src) (.sym label)) env st m
      = some (.pair (.symbolOf src) (.symbolOf label), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf src) (.symbolOf label) m m [] []
      (by rw [hl1]) (by rw [hl2])]
    rfl
  have hr : evalExpr (b.evalFuel - 1) (.pair (.sym target) val) env st m
      = some (.pair vt vv, m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      vt vv m m [] [] (by rw [htarget]) (by rw [hval])]
    rfl
  have hwhole : evalExpr b.evalFuel (ins src label target val) env st m
      = some (.pair (.pair (.symbolOf src) (.symbolOf label))
        (.pair vt vv), m, []) := by
    rw [ins]
    rw [evalExpr_arrow b.evalFuel _ _ _ st m (by omega)
      (.pair (.symbolOf src) (.symbolOf label)) (.pair vt vv)
      m m [] [] (by rw [hl]) (by rw [hr])]
    rfl
  simpa only [eval] using hwhole

/-- The evaluation of the term of a transition of the internal marker, when the
target is bound in the environment. -/
theorem eval_insInternal_bound (src target : String) (val : Expr) (env : Env)
    (st : String) (m : Automaton) (b : Budget) (vt vv : Value)
    (hsrc : env.lookup src = none)
    (htarget : evalExpr ((b.evalFuel - 1) - 1) (.sym target) env st m = some (vt, m, []))
    (hval : evalExpr ((b.evalFuel - 1) - 1) val env st m = some (vv, m, []))
    (hfuel : 3 ≤ b.evalFuel) :
    eval (insInternal src target val) env st m b
      = some (.pair (.pair (.symbolOf src) (.symbol .internal))
        (.pair vt vv), m, []) := by
  have hl1 : evalExpr ((b.evalFuel - 1) - 1) (.sym src) env st m
      = some (.symbolOf src, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) src env st m (by omega) hsrc]
  have hl2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon env st m
      = some (.symbol .internal, m, []) :=
    evalExpr_epsilon ((b.evalFuel - 1) - 1) env st m (by omega)
  have hl : evalExpr (b.evalFuel - 1) (.pair (.sym src) .epsilon) env st m
      = some (.pair (.symbolOf src) (.symbol .internal), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf src) (.symbol .internal) m m [] []
      (by rw [hl1]) (by rw [hl2])]
    rfl
  have hr : evalExpr (b.evalFuel - 1) (.pair (.sym target) val) env st m
      = some (.pair vt vv, m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      vt vv m m [] [] (by rw [htarget]) (by rw [hval])]
    rfl
  have hwhole : evalExpr b.evalFuel (insInternal src target val) env st m
      = some (.pair (.pair (.symbolOf src) (.symbol .internal))
        (.pair vt vv), m, []) := by
    rw [insInternal]
    rw [evalExpr_arrow b.evalFuel _ _ _ st m (by omega)
      (.pair (.symbolOf src) (.symbol .internal)) (.pair vt vv)
      m m [] [] (by rw [hl]) (by rw [hr])]
    rfl
  simpa only [eval] using hwhole

/-- The transition the term of a transition denotes. -/
theorem transitionsOf_ins (src label target : String) (v : Value) :
    transitionsOf (.pair (.pair (.symbolOf src) (.symbolOf label))
      (.pair (.symbolOf target) v)) = [⟨src, .symbol label, target, v⟩] := by
  simp [transitionsOf, transitionsOfPair, bulkTransitions, symbolLabels, symbolNames,
    Value.symbolOf, Label.text]

/-- The evaluation of the value of the counters of the loading phase: the
counters the loading phase has read so far.

The fuel of the evaluation is at least the number of the counters plus four.
-/
theorem eval_qloadValueExpr (k : Nat) (f : Nat) (cs : List Int) (env : Env)
    (st : String) (m : Automaton)
    (hlen : cs.length = k)
    (henv : ∀ j, j < k → env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)))
    (hfuel : k + 4 ≤ f) :
    evalExpr f (qloadValueExpr k) env st m
      = some (qcounterValue (qloadCounters cs), m, []) := by
  obtain ⟨f', hf⟩ := Nat.exists_eq_add_of_le hfuel
  have hf' : f = f' + k + 4 := by rw [hf, Nat.add_comm (k + 4) f', Nat.add_assoc]
  rw [hf']
  have h := eval_qcounterValueExprFrom_none k 0 f' [⟨0, 1⟩] .other cs env st m hlen henv
  exact h

/-- The evaluation of the pattern of the counters of the loading phase: the
value of the counters.

The fuel of the evaluation is at least twice the number of the counters, less
one.
-/
theorem eval_qloadPattern (k : Nat) (f : Nat) (cs : List Int) (env : Env)
    (st : String) (m : Automaton)
    (hk : 1 ≤ k)
    (hlen : cs.length = k)
    (henv : ∀ j, j < k → env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)))
    (hfuel : 2 * k ≤ f + 1) :
    evalExpr f (qloadPattern k) env st m = some (qcounterValue cs, m, []) := by
  have h := eval_qcounterVarsPatternFrom k 0 f cs env st m hk hlen henv hfuel
  exact h

/-- The environment of the loading phase does not bind a plain name. -/
theorem qloadEnv_lookup_plain (cs : List Int) (name : String)
    (hpl : qplainNameB name = true) :
    (qloadEnv cs).lookup name = none := by
  have hne : ∀ j, j < cs.length → name ≠ qcounterVarName j := by
    intro j hj
    exact (qcounterVarName_ne_plain j name hpl).symm
  have h := qloadEnv_lookup_ne cs name hne
  rw [h]
  rw [Env.lookup_insert_ne_prop Env.nil "$to" name (.symbolOf qloadName)
    (qplain_ne_to name hpl).symm]
  simp [Env.lookup]

/-- The environment of the marker does not bind a plain name. -/
theorem qmarkerEnv_lookup_plain (M : QMachine) (cs : List Int) (name : String)
    (hpl : qplainNameB name = true) :
    (qmarkerEnv M cs).lookup name = none := by
  have hne : ∀ j, j < cs.length → name ≠ qcounterVarName j := by
    intro j hj
    exact (qcounterVarName_ne_plain j name hpl).symm
  have h := qmarkerEnv_lookup_ne M cs name hne
  rw [h]
  rw [Env.lookup_insert_ne_prop Env.nil "$to" name (.symbolOf M.start)
    (qplain_ne_to name hpl).symm]
  simp [Env.lookup]

/-! ## The firing of the rules of the loading phase -/

/-- The trace of the firing of the rule of the loading phase: the insertion of
the transition that reads a symbol of the word, the insertion of the
transition that reads the marker, and the line that names the rule. -/
def qloadRuleTrace (M : QMachine) (cs : List Int) : Trace :=
  [traceInsert qloadName (.symbol loadSymbol) qloadName (qcounterValue (qloadCounters cs)),
   traceInsert qloadName (.symbol markerName) M.start (qcounterValue (qloadCounters cs))] ++
  [traceRuleFired (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))]

/-- The trace of the firing of the rule of the marker: the insertion of the
internal transition of the state the machine starts at, and the line that names
the rule. -/
def qmarkerRuleTrace (M : QMachine) (cs : List Int) : Trace :=
  [traceInsert M.start .internal M.start (qcounterValue cs)] ++
  [traceRuleFired (patLit qloadName markerName "to" (qloadPattern M.counterCount))]

/-- The insertion clause of the rule of the loading phase that replaces the
transition that reads a symbol of the word. -/
theorem applyInsertion_qloadRule (M : QMachine) (cs : List Int) (st : String)
    (m : Automaton) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    applyInsertion (ins qloadName loadSymbol "$to" (qloadValueExpr M.counterCount))
      .wildcard (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs) m st b
      = some ⟨qloadEnv cs,
          insertTransitions m [⟨qloadName, .symbol loadSymbol, qloadName,
            qcounterValue (qloadCounters cs)⟩],
          [traceInsert qloadName (.symbol loadSymbol) qloadName
            (qcounterValue (qloadCounters cs))]⟩ := by
  have henv : ∀ j, j < M.counterCount →
      (qloadEnv cs).lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj
    rw [Nat.zero_add]
    exact qloadEnv_counter cs j (by omega)
  have hval : evalExpr ((b.evalFuel - 1) - 1) (qloadValueExpr M.counterCount)
      (qloadEnv cs) st m = some (qcounterValue (qloadCounters cs), m, []) :=
    eval_qloadValueExpr M.counterCount ((b.evalFuel - 1) - 1) cs (qloadEnv cs) st m
      hlen henv (by omega)
  have hto : evalExpr ((b.evalFuel - 1) - 1) (.sym "$to") (qloadEnv cs) st m
      = some (.symbolOf qloadName, m, []) := by
    rw [evalExpr_sym_lookup ((b.evalFuel - 1) - 1) "$to" (qloadEnv cs) st m (by omega)
      (.symbolOf qloadName) (qloadEnv_lookup_to cs)]
  have hins : eval (ins qloadName loadSymbol "$to" (qloadValueExpr M.counterCount))
      (qloadEnv cs) st m b
      = some (.pair (.pair (.symbolOf qloadName) (.symbolOf loadSymbol))
        (.pair (.symbolOf qloadName) (qcounterValue (qloadCounters cs))), m, []) :=
    eval_ins qloadName loadSymbol "$to" (qloadValueExpr M.counterCount) (qloadEnv cs) st m b
      (.symbolOf qloadName) (qcounterValue (qloadCounters cs))
      (qloadEnv_lookup_plain cs qloadName qloadName_plain)
      (qloadEnv_lookup_plain cs loadSymbol loadSymbol_plain)
      hto hval (by omega)
  simp only [applyInsertion]
  have hwild : matchTerm .wildcard
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs) = some (qloadEnv cs) := by
    simp [matchTerm]
  simp only [hwild, hins, transitionsOf_ins]
  rfl

/-- The insertion clause of the rule of the loading phase that replaces the
transition that reads the marker. -/
theorem applyInsertion_qloadRule_marker (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    applyInsertion (ins qloadName markerName M.start (qloadValueExpr M.counterCount))
      .wildcard (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs) m st b
      = some ⟨qloadEnv cs,
          insertTransitions m [⟨qloadName, .symbol markerName, M.start,
            qcounterValue (qloadCounters cs)⟩],
          [traceInsert qloadName (.symbol markerName) M.start
            (qcounterValue (qloadCounters cs))]⟩ := by
  have henv : ∀ j, j < M.counterCount →
      (qloadEnv cs).lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj
    rw [Nat.zero_add]
    exact qloadEnv_counter cs j (by omega)
  have hval : evalExpr ((b.evalFuel - 1) - 1) (qloadValueExpr M.counterCount)
      (qloadEnv cs) st m = some (qcounterValue (qloadCounters cs), m, []) :=
    eval_qloadValueExpr M.counterCount ((b.evalFuel - 1) - 1) cs (qloadEnv cs) st m
      hlen henv (by omega)
  have hto : evalExpr ((b.evalFuel - 1) - 1) (.sym M.start) (qloadEnv cs) st m
      = some (.symbolOf M.start, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) M.start (qloadEnv cs) st m (by omega)
      (qloadEnv_lookup_plain cs M.start (QMachine.literalWellFormed_start_plain M hwf))]
  have hins : eval (ins qloadName markerName M.start (qloadValueExpr M.counterCount))
      (qloadEnv cs) st m b
      = some (.pair (.pair (.symbolOf qloadName) (.symbolOf markerName))
        (.pair (.symbolOf M.start) (qcounterValue (qloadCounters cs))), m, []) :=
    eval_ins qloadName markerName M.start (qloadValueExpr M.counterCount) (qloadEnv cs) st m b
      (.symbolOf M.start) (qcounterValue (qloadCounters cs))
      (qloadEnv_lookup_plain cs qloadName qloadName_plain)
      (qloadEnv_lookup_plain cs markerName markerName_plain)
      hto hval (by omega)
  simp only [applyInsertion]
  have hwild : matchTerm .wildcard
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs) = some (qloadEnv cs) := by
    simp [matchTerm]
  simp only [hwild, hins, transitionsOf_ins]
  rfl

/-- The insertion clause of the rule of the marker: it materialises the
internal transition of the state the machine starts at. -/
theorem applyInsertion_qmarkerRule (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hk : 1 ≤ M.counterCount)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    applyInsertion (insInternal M.start "$to" (qloadPattern M.counterCount))
      .wildcard (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      (qmarkerEnv M cs) m st b
      = some ⟨qmarkerEnv M cs,
          insertTransitions m [⟨M.start, .internal, M.start, qcounterValue cs⟩],
          [traceInsert M.start .internal M.start (qcounterValue cs)]⟩ := by
  have henv : ∀ j, j < M.counterCount →
      (qmarkerEnv M cs).lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj
    rw [Nat.zero_add]
    exact qmarkerEnv_counter M cs j (by omega)
  have hval : evalExpr ((b.evalFuel - 1) - 1) (qloadPattern M.counterCount)
      (qmarkerEnv M cs) st m = some (qcounterValue cs, m, []) := by
    apply eval_qloadPattern M.counterCount ((b.evalFuel - 1) - 1) cs (qmarkerEnv M cs) st m
      hk hlen henv
    omega
  have hto : evalExpr ((b.evalFuel - 1) - 1) (.sym "$to") (qmarkerEnv M cs) st m
      = some (.symbolOf M.start, m, []) := by
    rw [evalExpr_sym_lookup ((b.evalFuel - 1) - 1) "$to" (qmarkerEnv M cs) st m (by omega)
      (.symbolOf M.start) (qmarkerEnv_lookup_to M cs)]
  have hins : eval (insInternal M.start "$to" (qloadPattern M.counterCount))
      (qmarkerEnv M cs) st m b
      = some (.pair (.pair (.symbolOf M.start) (.symbol .internal))
        (.pair (.symbolOf M.start) (qcounterValue cs)), m, []) :=
    eval_insInternal_bound M.start "$to" (qloadPattern M.counterCount) (qmarkerEnv M cs) st m b
      (.symbolOf M.start) (qcounterValue cs)
      (qmarkerEnv_lookup_plain M cs M.start (QMachine.literalWellFormed_start_plain M hwf))
      hto hval (by omega)
  simp only [applyInsertion]
  have hwild : matchTerm .wildcard
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      (qmarkerEnv M cs) = some (qmarkerEnv M cs) := by
    simp [matchTerm]
  simp only [hwild, hins, transitionsOf_insInternal]
  rfl

/--
The firing of the rule of the loading phase: the rule replaces the transition
that reads a symbol of the word, and the transition that reads the marker, and
the first counter of the machine grows by one.
-/
theorem tryFireRule_qloadRule (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (st : String)
    (m : Automaton) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr, tryFireRule (qloadRule M)
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      st m b
      = some ⟨qloadEnv cs,
          insertTransitions (insertTransitions m
            [⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue (qloadCounters cs)⟩])
            [⟨qloadName, .symbol markerName, M.start, qcounterValue (qloadCounters cs)⟩],
          tr⟩ := by
  have htype : typeCompatibleImpl
      (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      = true := by
    simp [typeCompatibleImpl, patternType, valueType, patLit, subject]
  have hguard : guardHolds none (qloadEnv cs) st m b = some (true, []) := by
    simp [guardHolds]
  have hmatch : matchTerm
      (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      Env.nil = some (qloadEnv cs) :=
    matchTerm_qloadPattern M cs hlen
  have hins1 : applyClause 3 (insertion (ins qloadName loadSymbol "$to"
        (qloadValueExpr M.counterCount)))
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs) m st b
      = some ⟨qloadEnv cs,
          insertTransitions m [⟨qloadName, .symbol loadSymbol, qloadName,
            qcounterValue (qloadCounters cs)⟩],
          [traceInsert qloadName (.symbol loadSymbol) qloadName
            (qcounterValue (qloadCounters cs))]⟩ := by
    simp only [applyClause]
    exact applyInsertion_qloadRule M cs st m b hlen hfuel
  have hins2 : applyClause 2 (insertion (ins qloadName markerName M.start
        (qloadValueExpr M.counterCount)))
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs)
      (insertTransitions m [⟨qloadName, .symbol loadSymbol, qloadName,
        qcounterValue (qloadCounters cs)⟩]) st b
      = some ⟨qloadEnv cs,
          insertTransitions (insertTransitions m
            [⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue (qloadCounters cs)⟩])
            [⟨qloadName, .symbol markerName, M.start, qcounterValue (qloadCounters cs)⟩],
          [traceInsert qloadName (.symbol markerName) M.start
            (qcounterValue (qloadCounters cs))]⟩ := by
    simp only [applyClause]
    exact applyInsertion_qloadRule_marker M hwf cs st
      (insertTransitions m [⟨qloadName, .symbol loadSymbol, qloadName,
        qcounterValue (qloadCounters cs)⟩]) b hlen hfuel
  have hclauses : applyClauses b.rewriteFuel
      [insertion (ins qloadName loadSymbol "$to" (qloadValueExpr M.counterCount)),
       insertion (ins qloadName markerName M.start (qloadValueExpr M.counterCount))]
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      (qloadEnv cs) m st b
      = some ⟨qloadEnv cs,
          insertTransitions (insertTransitions m
            [⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue (qloadCounters cs)⟩])
            [⟨qloadName, .symbol markerName, M.start, qcounterValue (qloadCounters cs)⟩],
          [traceInsert qloadName (.symbol loadSymbol) qloadName (qcounterValue (qloadCounters cs)),
           traceInsert qloadName (.symbol markerName) M.start
             (qcounterValue (qloadCounters cs))]⟩ := by
    rw [show b.rewriteFuel = 4 from hrewrite]
    simp only [applyClauses]
    simp only [hins1]
    simp only [hins2]
    simp only [List.append_nil]
    rfl
  simp only [tryFireRule, rule, qloadRule, htype]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hmatch, hguard]
  rw [hclauses]
  refine ⟨qloadRuleTrace M cs, ?_⟩
  simp only [Option.some.injEq]
  rfl

/--
The firing of the rule of the marker: the rule materialises the internal
transition of the state the machine starts at, and the counters of the machine
are the ones the loading phase has read.
-/
theorem tryFireRule_qmarkerRule (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hk : 1 ≤ M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr, tryFireRule (qmarkerRule M)
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      st m b
      = some ⟨qmarkerEnv M cs,
          insertTransitions m [⟨M.start, .internal, M.start, qcounterValue cs⟩],
          tr⟩ := by
  have htype : typeCompatibleImpl
      (patLit qloadName markerName "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      = true := by
    simp [typeCompatibleImpl, patternType, valueType, patLit, subject]
  have hguard : guardHolds none (qmarkerEnv M cs) st m b = some (true, []) := by
    simp [guardHolds]
  have hmatch : matchTerm
      (patLit qloadName markerName "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      Env.nil = some (qmarkerEnv M cs) :=
    matchTerm_qmarkerPattern M cs hlen
  have hins1 : applyClause 3 (insertion (insInternal M.start "$to"
        (qloadPattern M.counterCount)))
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      (qmarkerEnv M cs) m st b
      = some ⟨qmarkerEnv M cs,
          insertTransitions m [⟨M.start, .internal, M.start, qcounterValue cs⟩],
          [traceInsert M.start .internal M.start (qcounterValue cs)]⟩ := by
    simp only [applyClause]
    exact applyInsertion_qmarkerRule M hwf cs st m b hlen hk hfuel
  have hclauses : applyClauses b.rewriteFuel
      [insertion (insInternal M.start "$to" (qloadPattern M.counterCount))]
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      (qmarkerEnv M cs) m st b
      = some ⟨qmarkerEnv M cs,
          insertTransitions m [⟨M.start, .internal, M.start, qcounterValue cs⟩],
          [traceInsert M.start .internal M.start (qcounterValue cs)]⟩ := by
    rw [show b.rewriteFuel = 4 from hrewrite]
    simp only [applyClauses]
    simp only [hins1]
    simp only [List.append_nil]
  simp only [tryFireRule, rule, qmarkerRule, htype]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hmatch, hguard]
  rw [hclauses]
  refine ⟨qmarkerRuleTrace M cs, ?_⟩
  simp only [Option.some.injEq]
  rfl

/-! ## The steps of the loading phase -/

/-- The rule of the loading phase does not match the transition of the marker:
the label of the transition is the marker, and not the symbol the rule reads. -/
theorem matchTerm_qloadPattern_none_marker (M : QMachine) (cs : List Int) (env : Env) :
    matchTerm (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs))) env = none := by
  have hnames := qplainNameB_eq qloadName qloadName_plain
  have hsrc : matchTerm (.sym qloadName) (.symbolOf qloadName) env = some env :=
    matchTerm_sym_literal qloadName env hnames.1 hnames.2.1 hnames.2.2
  have hlbl : matchTerm (.sym loadSymbol) (.symbolOf markerName) env = none :=
    matchTerm_sym_literal_ne loadSymbol markerName env loadSymbol_plain
      (by simp [loadSymbol, markerName])
  have hleft : matchTerm (.pair (.sym qloadName) (.sym loadSymbol))
      (.pair (.symbolOf qloadName) (.symbolOf markerName)) env = none :=
    matchTerm_pair_none' _ _ _ _ _ _ hsrc hlbl
  simp only [patLit, subject]
  exact matchTerm_arrow_none _ _ _ _ _ hleft

/-- The rule of the marker does not match the transition that reads a symbol of
the word: the label of the transition is the symbol, and not the marker. -/
theorem matchTerm_qmarkerPattern_none_load (M : QMachine) (cs : List Int) (env : Env) :
    matchTerm (patLit qloadName markerName "to" (qloadPattern M.counterCount))
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs))) env = none := by
  have hnames := qplainNameB_eq qloadName qloadName_plain
  have hsrc : matchTerm (.sym qloadName) (.symbolOf qloadName) env = some env :=
    matchTerm_sym_literal qloadName env hnames.1 hnames.2.1 hnames.2.2
  have hlbl : matchTerm (.sym markerName) (.symbolOf loadSymbol) env = none :=
    matchTerm_sym_literal_ne markerName loadSymbol env markerName_plain
      (by simp [loadSymbol, markerName])
  have hleft : matchTerm (.pair (.sym qloadName) (.sym markerName))
      (.pair (.symbolOf qloadName) (.symbolOf loadSymbol)) env = none :=
    matchTerm_pair_none' _ _ _ _ _ _ hsrc hlbl
  simp only [patLit, subject]
  exact matchTerm_arrow_none _ _ _ _ _ hleft

/-- The rule of the loading phase does not fire against the transition of the
marker. -/
theorem tryFireRule_qloadRule_none_marker (M : QMachine) (cs : List Int) (st : String)
    (m : Automaton) (b : Budget) :
    tryFireRule (qloadRule M)
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      st m b = none := by
  simp only [qloadRule, rule]
  exact tryFireRule_none_of_match_none
    (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount)) none _
    (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs))) st m b
    (matchTerm_qloadPattern_none_marker M cs Env.nil)

/--
The step at the transition of the loading phase that reads a symbol: the rule
of the loading phase fires, the first counter of the machine grows by one, and
the run stays in the loading state.
-/
theorem step_qload (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr, step qloadName (.symbol loadSymbol) (qloadAutomaton M cs) (literalStrategy M) b
      = ⟨some qloadName, qloadAutomaton M (qloadCounters cs), tr⟩ := by
  have hlookup : lookup (qloadAutomaton M cs) qloadName (.symbol loadSymbol)
      = some ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩ :=
    lookup_qloadAutomaton_load M cs
  obtain ⟨tr, hfire0⟩ := tryFireRule_qloadRule M hwf cs qloadName (qloadAutomaton M cs) b
    hlen hrewrite hfuel
  have hfire : fireOnce (literalRules M)
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      qloadName (qloadAutomaton M cs) b
      = some ⟨qloadEnv cs, qloadAutomaton M (qloadCounters cs), tr⟩ := by
    rw [literalRules, fireOnce_append]
    simp only [fireOnce]
    rw [hfire0]
    rw [insertTransitions_qloadAutomaton M cs]
  have hres : rewriteStep .first defaultMaxIterations (literalRules M)
      (subject (Transition.mk qloadName (.symbol loadSymbol) qloadName (qcounterValue cs)))
      qloadName (qloadAutomaton M cs) b
      = ⟨qloadAutomaton M (qloadCounters cs), true, true, tr⟩ :=
    rewriteStep_first _ _ _ _ _ _ hfire
  refine ⟨[traceStep qloadName (.symbol loadSymbol)
      ⟨qloadName, .symbol loadSymbol, qloadName, qcounterValue cs⟩] ++ tr, ?_⟩
  simp only [step]
  rw [hlookup]
  simp only [literalStrategy, firstStrategy, hres]
  rw [lookup_qloadAutomaton_load M (qloadCounters cs)]
  rfl

/--
The step at the transition of the marker: the rule of the marker fires, the
internal transition of the state the machine starts at is materialised, and the
run moves to that state.
-/
theorem step_qmarker (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (b : Budget)
    (hlen : cs.length = M.counterCount)
    (hk : 1 ≤ M.counterCount)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr, step qloadName (.symbol markerName) (qloadAutomaton M cs) (literalStrategy M) b
      = ⟨some M.start, insertTransitions (qloadAutomaton M cs)
          [⟨M.start, .internal, M.start, qcounterValue cs⟩], tr⟩ := by
  have hlookup : lookup (qloadAutomaton M cs) qloadName (.symbol markerName)
      = some ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩ :=
    lookup_qloadAutomaton_marker M cs
  have hloadnone : tryFireRule (qloadRule M)
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      qloadName (qloadAutomaton M cs) b = none :=
    tryFireRule_qloadRule_none_marker M cs qloadName (qloadAutomaton M cs) b
  obtain ⟨tr, hfire0⟩ := tryFireRule_qmarkerRule M hwf cs qloadName (qloadAutomaton M cs) b
    hlen hk hrewrite hfuel
  have hfire : fireOnce (literalRules M)
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      qloadName (qloadAutomaton M cs) b
      = some ⟨qmarkerEnv M cs,
          insertTransitions (qloadAutomaton M cs)
            [⟨M.start, .internal, M.start, qcounterValue cs⟩], tr⟩ := by
    rw [literalRules, fireOnce_append]
    simp only [fireOnce]
    rw [hloadnone]
    rw [hfire0]
  have hres : rewriteStep .first defaultMaxIterations (literalRules M)
      (subject (Transition.mk qloadName (.symbol markerName) M.start (qcounterValue cs)))
      qloadName (qloadAutomaton M cs) b
      = ⟨insertTransitions (qloadAutomaton M cs)
          [⟨M.start, .internal, M.start, qcounterValue cs⟩], true, true, tr⟩ :=
    rewriteStep_first _ _ _ _ _ _ hfire
  have hkeep : lookup (insertTransitions (qloadAutomaton M cs)
        [⟨M.start, .internal, M.start, qcounterValue cs⟩]) qloadName (.symbol markerName)
      = lookup (qloadAutomaton M cs) qloadName (.symbol markerName) := by
    apply lookup_insertTransitions_none
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp
  refine ⟨[traceStep qloadName (.symbol markerName)
      ⟨qloadName, .symbol markerName, M.start, qcounterValue cs⟩] ++ tr, ?_⟩
  simp only [step]
  rw [hlookup]
  simp only [literalStrategy, firstStrategy, hres]
  rw [hkeep, lookup_qloadAutomaton_marker M cs]
  rfl

/--
The counters the machine starts at are as many as the machine has counters.
-/
theorem qinitialCounters_length (k n : Nat) (h : 1 ≤ k) :
    (qinitialCounters k n).length = k := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le h
  rw [hk', Nat.add_comm 1 k', ← Nat.succ_eq_add_one k']
  have h1 := qinitialCounters_succ k' n
  rw [h1]
  simp

/-- The closure of the loading state: the run stays there. -/
theorem closeInternally_qload (M : QMachine) (cs : List Int) (fuel : Nat)
    (b : Budget) (hfuel : 1 ≤ fuel) :
    closeInternally fuel qloadName (qloadAutomaton M cs) (literalStrategy M) b
      = some (fuel, qloadName, qloadAutomaton M cs, []) := by
  have hlookup : lookup (qloadAutomaton M cs) qloadName .internal = none :=
    lookup_qloadAutomaton_internal M cs qloadName
  exact closeInternally_none fuel qloadName (qloadAutomaton M cs) (literalStrategy M) hlookup hfuel

/-! ## The loop of the recognition -/

/--
The loading phase: the run reads the symbols one at a time, and the first
counter of the machine grows by one at every symbol.
-/
theorem recognizeLoop_qload (M : QMachine) (hwf : M.LiteralWellFormed)
    (n k : Nat) (rest : List String) (cs : List Int)
    (hlen : cs.length = M.counterCount)
    (accepted : Bool) (tr : Trace)
    (hfin : recognizeLoop k rest qloadName (qloadAutomaton M (qloadCountersN n cs))
        (literalStrategy M) b = some (accepted, tr))
    (hk : 1 ≤ k)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr', recognizeLoop (k + n) (List.replicate n loadSymbol ++ rest) qloadName
        (qloadAutomaton M cs) (literalStrategy M) b = some (accepted, tr') := by
  induction n generalizing k cs with
  | zero =>
      refine ⟨tr, ?_⟩
      have h0 : qloadCountersN 0 cs = cs := rfl
      rw [h0] at hfin
      simp only [Nat.add_zero, List.replicate_zero, List.nil_append]
      exact hfin
  | succ n ih =>
      have hlen1 : (qloadCounters cs).length = M.counterCount := by
        rw [qloadCounters_length]
        exact hlen
      have h2 : qloadCountersN (Nat.succ n) cs = qloadCountersN n (qloadCounters cs) := rfl
      rw [h2] at hfin
      obtain ⟨tr2, h2'⟩ := ih k (qloadCounters cs) hlen1 hfin hk
      obtain ⟨tr1, hstep⟩ := step_qload M hwf cs b hlen hrewrite hfuel
      refine ⟨tr1 ++ tr2, ?_⟩
      rw [Nat.add_succ]
      rw [List.replicate_succ, List.cons_append]
      simp only [recognizeLoop]
      rw [hstep]
      simp only
      rw [closeInternally_qload M (qloadCounters cs) (k + n) b (by omega)]
      simp only
      rw [h2']
      simp only [List.append_nil]

/--
The marker starts the machine: the run follows the internal transition of the
machine, and comes to rest in the accepting or in the rejecting state.
-/
theorem recognizeLoop_qmarker (M : QMachine) (hwf : M.LiteralWellFormed)
    (cs : List Int) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation M accepts ⟨M.start, cs⟩ σs)
    (hlen : cs.length = M.counterCount)
    (fuel : Nat) (hfuel : σs.length + 2 ≤ fuel)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel' : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr, recognizeLoop fuel [markerName] qloadName
        (qloadAutomaton M cs) (literalStrategy M) b = some (accepts, tr) := by
  have hk : 1 ≤ M.counterCount := by
    have hwf' := QMachine.literalWellFormed_wellFormed M hwf
    simp only [QMachine.WellFormed] at hwf'
    unfold QMachine.WellFormedB at hwf'
    have h := Bool.and_eq_true_iff.mp hwf'
    have h' := Bool.and_eq_true_iff.mp h.1
    have hpos : 0 < M.counterCount := of_decide_eq_true h'.1
    omega
  obtain ⟨i, _hi, hmem, hiname⟩ := QMachine.literalWellFormed_start M hwf
  have hneacc : M.start ≠ acceptName :=
    fun h => QMachine.literalWellFormed_name_ne_accept' M hwf i hmem (hiname ▸ h)
  have hnerej : M.start ≠ rejectName :=
    fun h => QMachine.literalWellFormed_name_ne_reject' M hwf i hmem (hiname ▸ h)
  obtain ⟨trm, hstep⟩ := step_qmarker M hwf cs b hlen hk hrewrite hfuel'
  have hmkinv : QMachinePhase (insertTransitions (qloadAutomaton M cs)
        [⟨M.start, .internal, M.start, qcounterValue cs⟩]) i cs := by
    unfold QMachinePhase
    rw [hiname]
    refine ⟨?_, ?_, ?_⟩
    · apply lookup_insertTransitions_some
      simp only [List.map_cons, List.map_nil, qtransOfKey]
      rw [List.find?_cons_of_pos (p := fun u => qleaves u M.start .internal)
        (a := Transition.mk M.start .internal M.start (qcounterValue cs))
        (h := by simp [qleaves])]
    · apply lookup_insertTransitions_none
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      simp [hneacc]
    · apply lookup_insertTransitions_none
      intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      simp [hnerej]
  have haccepting : (insertTransitions (qloadAutomaton M cs)
        [⟨M.start, .internal, M.start, qcounterValue cs⟩]).accepting = [acceptName] := by
    rw [insertTransitions_accepting, qloadAutomaton_accepting]
  cases fuel with
  | zero => omega
  | succ f =>
      have hf : σs.length + 1 ≤ f := by omega
      obtain ⟨m', tr, hclose, haccept'⟩ := closeInternally_qmachine M hwf accepts ⟨M.start, cs⟩ σs
        (insertTransitions (qloadAutomaton M cs)
          [⟨M.start, .internal, M.start, qcounterValue cs⟩]) b f i cs hmem
        (by rw [hiname]) hlen hmkinv haccepting hcomp hf hk hrewrite hfuel'
      rw [hiname] at hclose
      refine ⟨trm ++ tr, ?_⟩
      simp only [recognizeLoop]
      rw [hstep]
      simp only
      rw [hclose]
      simp only
      rw [recognizeLoop_nil (f - σs.length) (if accepts then acceptName else rejectName) m'
        (literalStrategy M) (by omega)]
      simp only
      cases accepts with
      | false =>
          have hne : rejectName ≠ acceptName := by simp [rejectName, acceptName]
          simp [memString, haccept', hne]
      | true =>
          simp [memString, haccept', acceptName]

/-! ## The run of the program -/

/--
The run of the program accepts the word of the machine when the machine
accepts it.
-/
theorem recognize_qcomputation (M : QMachine) (hwf : M.LiteralWellFormed)
    (n : Nat) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation M accepts (M.initialConfig n) σs)
    (F : Nat) (hF : n + σs.length + 2 ≤ F) :
    ∃ tr, recognize (literalInput n) (literalAutomaton M) (literalStrategy M) (M.budget F)
      = some (accepts, tr) := by
  have hk : 1 ≤ M.counterCount := by
    have hwf' := QMachine.literalWellFormed_wellFormed M hwf
    simp only [QMachine.WellFormed] at hwf'
    unfold QMachine.WellFormedB at hwf'
    have h := Bool.and_eq_true_iff.mp hwf'
    have h' := Bool.and_eq_true_iff.mp h.1
    have hpos : 0 < M.counterCount := of_decide_eq_true h'.1
    omega
  have hlen0 : (qzeroCounters M.counterCount).length = M.counterCount := by
    simp [qzeroCounters]
  have hlen : (qinitialCounters M.counterCount n).length = M.counterCount :=
    qinitialCounters_length M.counterCount n hk
  have hrewrite : (M.budget F).rewriteFuel = 4 := by
    simp [QMachine.budget]
  have hfuel : 2 * M.counterCount + 6 ≤ (M.budget F).evalFuel := by
    simp [QMachine.budget]
  have hstart : (qloadAutomaton M (qzeroCounters M.counterCount)).start = qloadName := by
    simp [qloadAutomaton, Automaton.start]
  have hcomp' : QComputation M accepts ⟨M.start, qinitialCounters M.counterCount n⟩ σs := by
    rw [QMachine.initialConfig] at hcomp
    exact hcomp
  cases F with
  | zero => omega
  | succ f =>
      have hf : n + σs.length + 2 ≤ f + 1 := by omega
      have hk' : 1 ≤ f + 1 - n := by omega
      obtain ⟨tr, hmarker⟩ := recognizeLoop_qmarker M hwf (qinitialCounters M.counterCount n)
        accepts σs hcomp' hlen (f + 1 - n) (by omega) hrewrite hfuel
      have hload : qloadCountersN n (qzeroCounters M.counterCount)
          = qinitialCounters M.counterCount n :=
        qloadCountersN_initial M n
      rw [← hload] at hmarker
      obtain ⟨tr', hload'⟩ := recognizeLoop_qload M hwf n (f + 1 - n) [markerName]
        (qzeroCounters M.counterCount) hlen0 accepts tr hmarker hk' hrewrite hfuel
      refine ⟨tr', ?_⟩
      have hkrest : (f + 1 - n) + n = f + 1 := by omega
      rw [hkrest] at hload'
      simp only [recognize, QMachine.budget, literalAutomaton]
      rw [hstart]
      simp only [recognizeAux]
      have hclose : closeInternally (f + 1) qloadName
          (qloadAutomaton M (qzeroCounters M.counterCount)) (literalStrategy M)
          { evalFuel := 2 * M.counterCount + 8, rewriteFuel := 4, maxSteps := f + 1 }
          = some (f + 1, qloadName, qloadAutomaton M (qzeroCounters M.counterCount), []) := by
        have h := closeInternally_qload M (qzeroCounters M.counterCount) (f + 1)
          { evalFuel := 2 * M.counterCount + 8, rewriteFuel := 4, maxSteps := f + 1 } (by omega)
        exact h
      rw [hclose]
      simp only
      rw [show literalInput n = List.replicate n loadSymbol ++ [markerName] from rfl]
      have hload'' : recognizeLoop (f + 1) (List.replicate n loadSymbol ++ [markerName]) qloadName
          (qloadAutomaton M (qzeroCounters M.counterCount)) (literalStrategy M)
          { evalFuel := 2 * M.counterCount + 8, rewriteFuel := 4, maxSteps := f + 1 }
          = some (accepts, tr') := by
        simpa only [QMachine.budget] using hload'
      rw [hload'']
      simp only [List.nil_append]

/--
The forward half of the theorem of Turing-completeness of the literal scheme:
the encoded program accepts the encoded word when the machine accepts it.
-/
theorem acceptedResult_qcomputation (M : QMachine) (hwf : M.LiteralWellFormed)
    (n : Nat) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation M accepts (M.initialConfig n) σs)
    (F : Nat) (hF : n + σs.length + 2 ≤ F) :
    acceptedResult (literalInput n) (literalAutomaton M) (literalStrategy M) (M.budget F)
      = some accepts := by
  obtain ⟨tr, h⟩ := recognize_qcomputation M hwf n accepts σs hcomp F hF
  simp [acceptedResult, h]

end

end Quiver
