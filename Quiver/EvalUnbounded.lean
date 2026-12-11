/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Eval
public import Quiver.EvalMono
public import Quiver.FirstOrder
public import Quiver.Divergence

public import Mathlib.Data.Nat.Init

/-!
# The evaluation of the terms without a fuel

The evaluator of the module `Quiver/Eval.lean` is a bounded model of the
evaluation of the reference implementation: it consumes one unit of fuel at
every recursive evaluation, and it fails when the fuel runs out.  The
reference implementation has no such fuel, and the evaluation of a term
always ends — or never ends, and then the term has no value at all.

This module gives the evaluation of the terms *without* a fuel: the unbounded
evaluation is the limit of the bounded evaluations, the evaluation with a fuel
that succeeds.  The module then states the divergence gap exactly:

* the unbounded evaluation of a term fails if and only if the bounded
  evaluation fails at every fuel: the term has no value in the unbounded model
  if and only if it has none in the bounded one;
* the unbounded evaluation of a term that succeeds gives the same result as
  the bounded evaluation with the fuel that succeeds.

The unbounded evaluation is the evaluation of the reference implementation,
and the module `Quiver/Divergence.lean` gives the term that has no value in
it: the self-application.  The first-order fragment has no divergence at all:
the module `Quiver/FirstOrder.lean` shows that the evaluation of a first-order
term does not depend on the fuel, and this module shows that the unbounded
evaluation of such a term is decided by the bounded evaluation with the fuel
of its depth.

The unbounded evaluation is defined from the bounded one, and not the other
way around: the formalisation is a bounded model, and the unbounded model is
the limit of the bounded ones.  The definition is therefore in the classical
logic, and it is not a computation: the evaluation of a term that never ends
is the one thing a computation cannot give.
-/

namespace Quiver

@[expose] public section

noncomputable section

open Classical

/-! ## The evaluation without a fuel -/

/--
The unbounded evaluation of a term: the result of the evaluation of the term
with a fuel that succeeds, when such a fuel exists, and nothing otherwise.

The fuel that succeeds is not unique, but the result is: the module
`Quiver/EvalMono.lean` proves that two evaluations that succeed give the
same result, and so the choice of the fuel does not matter.

The definition is in the classical logic, and it is not a computation: the
evaluation of a term that never ends is the one thing a computation cannot
give.
-/
def evalUnboundedExpr (e : Expr) (env : Env) (st : String) (m : Automaton) : EvalResult :=
  if h : ∃ p : Nat × (Value × Automaton × Trace), evalExpr p.1 e env st m = some p.2 then
    some (Classical.choose h).2
  else
    none

/--
The unbounded evaluation of the items of a sequence: the result of the
evaluation of the items with a fuel that succeeds, when such a fuel exists,
and nothing otherwise.
-/
def evalUnboundedSeqItems (items : List Expr) (env : Env) (st : String) (m : Automaton) :
    Option (List Value × Automaton × Trace) :=
  if h : ∃ p : Nat × (List Value × Automaton × Trace),
      evalSeqItems p.1 items env st m = some p.2 then
    some (Classical.choose h).2
  else
    none

/--
The unbounded evaluation of a term, without a budget: the evaluation of the
reference implementation, which has no budget of its own.
-/
def evalUnbounded (e : Expr) (env : Env) (currentState : String) (m : Automaton) : EvalResult :=
  evalUnboundedExpr e env currentState m

/-! ## The uniqueness of the result of an evaluation -/

/--
Two evaluations of the same term that succeed give the same result: the same
value, the same automaton and the same trace.

The proof takes the larger of the two fuels, and uses the monotonicity of the
evaluation.
-/
theorem evalExpr_result_unique : ∀ (n n' : Nat) (e : Expr) (env : Env) (st : String)
    (m : Automaton) (r r' : Value × Automaton × Trace),
    evalExpr n e env st m = some r → evalExpr n' e env st m = some r' → r = r' := by
  intro n n' e env st m r r' h h'
  have h1 : evalExpr (max n n') e env st m = some r :=
    evalExpr_mono n (max n n') (Nat.le_max_left n n') e env st m r h
  have h2 : evalExpr (max n n') e env st m = some r' :=
    evalExpr_mono n' (max n n') (Nat.le_max_right n n') e env st m r' h'
  exact Option.some.inj (h1.symm.trans h2)

/--
Two evaluations of the items of a sequence that succeed give the same result.
-/
theorem evalSeqItems_result_unique : ∀ (n n' : Nat) (items : List Expr) (env : Env)
    (st : String) (m : Automaton) (r r' : List Value × Automaton × Trace),
    evalSeqItems n items env st m = some r → evalSeqItems n' items env st m = some r' →
    r = r' := by
  intro n n' items env st m r r' h h'
  have h1 : evalSeqItems (max n n') items env st m = some r :=
    evalSeqItems_mono n (max n n') (Nat.le_max_left n n') items env st m r h
  have h2 : evalSeqItems (max n n') items env st m = some r' :=
    evalSeqItems_mono n' (max n n') (Nat.le_max_right n n') items env st m r' h'
  exact Option.some.inj (h1.symm.trans h2)

/-! ## The unbounded evaluation and the bounded one -/

/--
The unbounded evaluation of a term agrees with a bounded evaluation that
succeeds: it gives the same value, the same automaton and the same trace.

The unbounded evaluation is the limit of the bounded ones, and the limit does
not depend on the fuel that succeeds, because two evaluations that succeed
give the same result.
-/
theorem evalUnboundedExpr_of_evalExpr (e : Expr) (env : Env) (st : String) (m : Automaton)
    (n : Nat) (r : Value × Automaton × Trace) (h : evalExpr n e env st m = some r) :
    evalUnboundedExpr e env st m = some r := by
  have hex : ∃ p : Nat × (Value × Automaton × Trace), evalExpr p.1 e env st m = some p.2 :=
    ⟨(n, r), h⟩
  rw [evalUnboundedExpr, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hu := evalExpr_result_unique (Classical.choose hex).1 n e env st m
    (Classical.choose hex).2 r hspec h
  exact congrArg some hu

/--
The unbounded evaluation of the items of a sequence agrees with a bounded
evaluation that succeeds.
-/
theorem evalUnboundedSeqItems_of_evalSeqItems (items : List Expr) (env : Env) (st : String)
    (m : Automaton) (n : Nat) (r : List Value × Automaton × Trace)
    (h : evalSeqItems n items env st m = some r) :
    evalUnboundedSeqItems items env st m = some r := by
  have hex : ∃ p : Nat × (List Value × Automaton × Trace),
      evalSeqItems p.1 items env st m = some p.2 :=
    ⟨(n, r), h⟩
  rw [evalUnboundedSeqItems, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hu := evalSeqItems_result_unique (Classical.choose hex).1 n items env st m
    (Classical.choose hex).2 r hspec h
  exact congrArg some hu

/-! ## The divergence gap -/

/--
The divergence gap, for the evaluation of a term: the unbounded evaluation
fails if and only if the bounded evaluation fails at every fuel.

The term has no value in the unbounded model if and only if it has none in
the bounded one: the fuel of the evaluation does not make the difference
between a term that has a value and a term that has none.
-/
theorem evalUnboundedExpr_none_iff (e : Expr) (env : Env) (st : String) (m : Automaton) :
    evalUnboundedExpr e env st m = none ↔ ∀ n, evalExpr n e env st m = none := by
  constructor
  · intro h n
    cases hev : evalExpr n e env st m with
    | none => rfl
    | some r =>
        have h2 := evalUnboundedExpr_of_evalExpr e env st m n r hev
        rw [h] at h2
        simp at h2
  · intro h
    have hne : ¬ ∃ p : Nat × (Value × Automaton × Trace),
        evalExpr p.1 e env st m = some p.2 := by
      rintro ⟨p, hp⟩
      have hh := h p.1
      rw [hp] at hh
      simp at hh
    rw [evalUnboundedExpr, dite_eq_right hne]

/--
The divergence gap, for the evaluation of the items of a sequence: the
unbounded evaluation fails if and only if the bounded evaluation fails at
every fuel.
-/
theorem evalUnboundedSeqItems_none_iff (items : List Expr) (env : Env) (st : String)
    (m : Automaton) :
    evalUnboundedSeqItems items env st m = none ↔ ∀ n, evalSeqItems n items env st m = none := by
  constructor
  · intro h n
    cases hev : evalSeqItems n items env st m with
    | none => rfl
    | some r =>
        have h2 := evalUnboundedSeqItems_of_evalSeqItems items env st m n r hev
        rw [h] at h2
        simp at h2
  · intro h
    have hne : ¬ ∃ p : Nat × (List Value × Automaton × Trace),
        evalSeqItems p.1 items env st m = some p.2 := by
      rintro ⟨p, hp⟩
      have hh := h p.1
      rw [hp] at hh
      simp at hh
    rw [evalUnboundedSeqItems, dite_eq_right hne]

/--
The unbounded evaluation of a term succeeds if and only if some bounded
evaluation of it succeeds, and the two give the same result.
-/
theorem evalUnboundedExpr_eq_some_iff (e : Expr) (env : Env) (st : String) (m : Automaton)
    (r : Value × Automaton × Trace) :
    evalUnboundedExpr e env st m = some r ↔ ∃ n, evalExpr n e env st m = some r := by
  constructor
  · intro h
    by_contra hcon
    have hne : evalUnboundedExpr e env st m ≠ none := by
      intro hn
      rw [hn] at h
      simp at h
    have hex : ∃ p : Nat × (Value × Automaton × Trace),
        evalExpr p.1 e env st m = some p.2 := by
      by_contra hcon'
      have hall : ∀ n, evalExpr n e env st m = none := by
        intro n
        cases hev : evalExpr n e env st m with
        | none => rfl
        | some r' =>
            exfalso
            exact hcon' ⟨(n, r'), hev⟩
      have hn := (evalUnboundedExpr_none_iff e env st m).2 hall
      exact hne hn
    have hspec := Classical.choose_spec hex
    have hdef : evalUnboundedExpr e env st m = some (Classical.choose hex).2 := by
      rw [evalUnboundedExpr, dite_eq_left hex]
    have hex' := hex
    obtain ⟨p, hp⟩ := hex'
    have hu := evalExpr_result_unique (Classical.choose hex).1 p.1 e env st m
      (Classical.choose hex).2 p.2 hspec hp
    have hr : p.2 = r := Option.some.inj ((congrArg some hu.symm).trans (hdef.symm.trans h))
    exact hcon ⟨p.1, by rw [hp, hr]⟩
  · rintro ⟨n, hn⟩
    exact evalUnboundedExpr_of_evalExpr e env st m n r hn

/--
The unbounded evaluation of the items of a sequence succeeds if and only if
some bounded evaluation of them succeeds, and the two give the same result.
-/
theorem evalUnboundedSeqItems_eq_some_iff (items : List Expr) (env : Env) (st : String)
    (m : Automaton) (r : List Value × Automaton × Trace) :
    evalUnboundedSeqItems items env st m = some r ↔
      ∃ n, evalSeqItems n items env st m = some r := by
  constructor
  · intro h
    by_contra hcon
    have hne : evalUnboundedSeqItems items env st m ≠ none := by
      intro hn
      rw [hn] at h
      simp at h
    have hex : ∃ p : Nat × (List Value × Automaton × Trace),
        evalSeqItems p.1 items env st m = some p.2 := by
      by_contra hcon'
      have hall : ∀ n, evalSeqItems n items env st m = none := by
        intro n
        cases hev : evalSeqItems n items env st m with
        | none => rfl
        | some r' =>
            exfalso
            exact hcon' ⟨(n, r'), hev⟩
      have hn := (evalUnboundedSeqItems_none_iff items env st m).2 hall
      exact hne hn
    have hspec := Classical.choose_spec hex
    have hdef : evalUnboundedSeqItems items env st m = some (Classical.choose hex).2 := by
      rw [evalUnboundedSeqItems, dite_eq_left hex]
    have hex' := hex
    obtain ⟨p, hp⟩ := hex'
    have hu := evalSeqItems_result_unique (Classical.choose hex).1 p.1 items env st m
      (Classical.choose hex).2 p.2 hspec hp
    have hr : p.2 = r := Option.some.inj ((congrArg some hu.symm).trans (hdef.symm.trans h))
    exact hcon ⟨p.1, by rw [hp, hr]⟩
  · rintro ⟨n, hn⟩
    exact evalUnboundedSeqItems_of_evalSeqItems items env st m n r hn

/--
The self-application has no value in the unbounded model: its evaluation
fails at every fuel, and so the unbounded evaluation of it fails as well.

The module `Quiver/Divergence.lean` gives the term; this module says that the
fuel of the evaluation is not what makes the difference.
-/
theorem evalUnboundedExpr_omega_none (env : Env) (st : String) (m : Automaton) :
    evalUnboundedExpr omega env st m = none :=
  (evalUnboundedExpr_none_iff omega env st m).2 fun n => evalExpr_omega_none n env st m

/--
The self-application has no value in the unbounded model: the term is
divergent, and the unbounded evaluation of it fails.
-/
theorem omega_diverges_unbounded (env : Env) (st : String) (m : Automaton) :
    evalUnboundedExpr omega env st m = none :=
  evalUnboundedExpr_omega_none env st m

/-! ## The first-order fragment has no divergence -/

/--
The evaluation of a first-order term with the fuel of its depth is the
evaluation with any larger fuel.
-/
theorem evalExpr_firstOrder_deep (e : Expr) (h : e.isFirstOrder = true) (env : Env)
    (st : String) (m : Automaton) (n : Nat) (hd : e.depth ≤ n) :
    evalExpr e.depth e env st m = evalExpr n e env st m := by
  refine Nat.le_induction (motive := fun k (_ : e.depth ≤ k) =>
      evalExpr e.depth e env st m = evalExpr k e env st m) rfl
    (fun k hk ih => ih.trans (evalExpr_firstOrder_stable e h env st m k hk)) n hd

/--
The unbounded evaluation of a first-order term is decided by the bounded
evaluation with the fuel of its depth: the first-order fragment of the
language has no divergence.

The proof has two halves.  If the term has no value at the fuel of its
depth, it has none at any larger fuel, because the evaluation of a
first-order term does not change when the fuel grows; and it has none at any
smaller fuel either, because an evaluation that succeeds with a small fuel
succeeds with a larger one.  If the term has a value at the fuel of its
depth, it has one at every fuel, and the unbounded evaluation gives it.
-/
theorem evalUnboundedExpr_firstOrder (e : Expr) (h : e.isFirstOrder = true) (env : Env)
    (st : String) (m : Automaton) :
    evalUnboundedExpr e env st m = none ↔ evalExpr e.depth e env st m = none := by
  constructor
  · intro hn
    exact (evalUnboundedExpr_none_iff e env st m).mp hn e.depth
  · intro hh
    apply (evalUnboundedExpr_none_iff e env st m).mpr
    intro n
    by_cases hdn : e.depth ≤ n
    · rw [← evalExpr_firstOrder_deep e h env st m n hdn]
      exact hh
    · cases hev : evalExpr n e env st m with
      | none => rfl
      | some r =>
          exfalso
          have hmono := evalExpr_mono n e.depth (by omega) e env st m r hev
          rw [hh] at hmono
          simp at hmono

/--
The unbounded evaluation of a first-order term gives the same result as the
bounded evaluation with the fuel of its depth.
-/
theorem evalUnboundedExpr_firstOrder_some (e : Expr) (h : e.isFirstOrder = true) (env : Env)
    (st : String) (m : Automaton) (r : Value × Automaton × Trace) :
    evalUnboundedExpr e env st m = some r ↔ evalExpr e.depth e env st m = some r := by
  constructor
  · intro hu
    obtain ⟨n, hn⟩ := (evalUnboundedExpr_eq_some_iff e env st m r).mp hu
    by_cases hdn : e.depth ≤ n
    · rw [evalExpr_firstOrder_deep e h env st m n hdn]
      exact hn
    · exact evalExpr_mono n e.depth (by omega) e env st m r hn
  · intro hd
    exact (evalUnboundedExpr_eq_some_iff e env st m r).mpr ⟨e.depth, hd⟩

end

end

end Quiver
