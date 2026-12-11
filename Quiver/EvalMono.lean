/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Eval

public import Mathlib.Data.Nat.Init

/-!
# The fuel of an evaluation does not change its result

The evaluator of the module `Quiver/Eval.lean` is a bounded model of the
evaluation of the reference implementation: it consumes one unit of fuel at
every recursive evaluation, and it fails when the fuel runs out.  The bound is
an artefact of the formalisation, and not a property of the language, and this
module proves that the artefact is invisible in the results: an evaluation that
succeeds with a given fuel succeeds with any larger fuel, and it gives the
*same* value, the same automaton and the same trace.

The theorem is the first of the three that make the bounded model adequate:
the fuel of the evaluation, the fuel of the rewriting and the number of steps
of the run are the three bounds of a run, and this module proves that the
first of them does not change the outcome of a run.

The proof is an induction on the fuel, with a strong induction, because the
application of a closure evaluates the body of the closure, and that body is
an arbitrary expression, unrelated to the expression that applies it.  The
induction is mutual, because the evaluation of a sequence evaluates its items
with the same function.
-/

namespace Quiver

@[expose] public section

/-- A successful bind gives the successful evaluation of its argument, and the
result of the continuation. -/
theorem Option.bind_some_inv {α β} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp [Option.bind] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simpa [Option.bind] using h

/--
The monotonicity of the evaluation, in its two halves: the evaluation of an
expression, and the evaluation of the items of a sequence.

The statement is the conjunction of the two halves, so that the induction on
the fuel is mutual: the evaluation of a sequence evaluates its items, and the
evaluation of an expression may evaluate a sequence.
-/
def EvalMono (n : Nat) : Prop :=
  (∀ n', n ≤ n' →
    ∀ (e : Expr) (env : Env) (st : String) (m : Automaton) (r : Value × Automaton × Trace),
      evalExpr n e env st m = some r → evalExpr n' e env st m = some r) ∧
  (∀ n', n ≤ n' →
    ∀ (items : List Expr) (env : Env) (st : String) (m : Automaton)
      (r : List Value × Automaton × Trace),
      evalSeqItems n items env st m = some r →
      evalSeqItems n' items env st m = some r)

/-- The evaluation with more fuel gives the same result, for every fuel. -/
theorem eval_mono : ∀ n : Nat, EvalMono n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  -- the monotonicity at a smaller fuel
  have monoAt : ∀ (k : Nat), k < n → ∀ (k' : Nat), k ≤ k' → EvalMono k := by
    intro k hk k' hkk'
    exact ih k hk
  simp only [EvalMono]
  constructor
  · intro n' hn e env st m r h
    cases n with
    | zero => simp [evalExpr] at h
    | succ k =>
      cases n' with
      | zero => omega
      | succ k' =>
        have mono : ∀ (e : Expr) (env : Env) (st : String) (m : Automaton)
            (r : Value × Automaton × Trace),
            evalExpr k e env st m = some r → evalExpr k' e env st m = some r :=
          (monoAt k (by omega) k' (by omega)).1 k' (by omega)
        have monoSeq : ∀ (items : List Expr) (env : Env) (st : String) (m : Automaton)
            (r : List Value × Automaton × Trace),
            evalSeqItems k items env st m = some r →
            evalSeqItems k' items env st m = some r :=
          (monoAt k (by omega) k' (by omega)).2 k' (by omega)
        cases e with
        | sym name =>
          simp only [evalExpr] at h ⊢
          exact h
        | epsilon =>
          simp only [evalExpr] at h ⊢
          exact h
        | pair l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hlast⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hlast
        | seq items =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vs, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := monoSeq items env st m (vs, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | arrow l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hlast⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hlast
        | plus l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hrest2⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hrest2
        | minus l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hrest2⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hrest2
        | int k =>
          simp only [evalExpr] at h ⊢
          exact h
        | bind varName expr =>
          simp only [evalExpr] at h ⊢
          exact h
        | wildcard =>
          simp only [evalExpr] at h ⊢
          exact h
        | bool c =>
          simp only [evalExpr] at h ⊢
          exact h
        | lam params body =>
          simp only [evalExpr] at h ⊢
          exact h
        | app fn arg =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vf, m1, trf⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨va, m2, tra⟩, h2, hlast⟩ := Option.bind_some_inv hrest
          have h1' := mono fn env st m (vf, m1, trf) h1
          have h2' := mono arg env st m1 (va, m2, tra) h2
          cases vf with
          | func params body cenv =>
            have h3' := mono body (cenv.merge (Env.ofBindings (params.zip [va]))) st m2 r hlast
            rw [h1']
            dsimp
            rw [h2']
            dsimp
            exact h3'
          | symbol l => simp at hlast
          | int n => simp at hlast
          | bool b => simp at hlast
          | pair v1 v2 => simp at hlast
          | seq items => simp at hlast
          | automaton a => simp at hlast
          | set items => simp at hlast
        | emit e =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono e env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | stateRef =>
          simp only [evalExpr] at h ⊢
          exact h
        | transitionsFrom s =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono s env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | targetsFrom s =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono s env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | symbolsFrom s =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono s env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | isEmpty e =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono e env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | size e =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono e env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | setOf e =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨v, m1, tr⟩, h1, hrest⟩ := Option.bind_some_inv h
          have h1' := mono e env st m (v, m1, tr) h1
          rw [h1']
          dsimp
          exact hrest
        | union l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hrest2⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hrest2
        | intersection l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hrest2⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hrest2
        | difference l r =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vl, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vr, m2, tr2⟩, h2, hrest2⟩ := Option.bind_some_inv hrest
          have h1' := mono l env st m (vl, m1, tr1) h1
          have h2' := mono r env st m1 (vr, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hrest2
        | contains s e =>
          simp only [evalExpr] at h ⊢
          obtain ⟨⟨vs, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨ve, m2, tr2⟩, h2, hrest2⟩ := Option.bind_some_inv hrest
          have h1' := mono s env st m (vs, m1, tr1) h1
          have h2' := mono e env st m1 (ve, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hrest2
        | cloneAutomaton =>
          simp only [evalExpr] at h ⊢
          exact h
        | freshState =>
          simp only [evalExpr] at h ⊢
          exact h
  · intro n' hn items env st m r h
    cases n with
    | zero => simp [evalSeqItems] at h
    | succ k =>
      cases n' with
      | zero => omega
      | succ k' =>
        have mono : ∀ (e : Expr) (env : Env) (st : String) (m : Automaton)
            (r : Value × Automaton × Trace),
            evalExpr k e env st m = some r → evalExpr k' e env st m = some r :=
          (monoAt k (by omega) k' (by omega)).1 k' (by omega)
        have monoSeq : ∀ (items : List Expr) (env : Env) (st : String) (m : Automaton)
            (r : List Value × Automaton × Trace),
            evalSeqItems k items env st m = some r →
            evalSeqItems k' items env st m = some r :=
          (monoAt k (by omega) k' (by omega)).2 k' (by omega)
        cases items with
        | nil =>
          simp only [evalSeqItems] at h ⊢
          exact h
        | cons e es =>
          simp only [evalSeqItems] at h ⊢
          obtain ⟨⟨v, m1, tr1⟩, h1, hrest⟩ := Option.bind_some_inv h
          obtain ⟨⟨vs, m2, tr2⟩, h2, hlast⟩ := Option.bind_some_inv hrest
          have h1' := mono e env st m (v, m1, tr1) h1
          have h2' := monoSeq es env st m1 (vs, m2, tr2) h2
          rw [h1']
          dsimp
          rw [h2']
          dsimp
          exact hlast

/-- The evaluation of an expression with more fuel gives the same result: the
same value, the same automaton and the same trace. -/
theorem evalExpr_mono (n n' : Nat) (h : n ≤ n') (e : Expr) (env : Env) (st : String)
    (m : Automaton) (r : Value × Automaton × Trace) (hr : evalExpr n e env st m = some r) :
    evalExpr n' e env st m = some r :=
  (eval_mono n).1 n' h e env st m r hr

/-- The evaluation of the items of a sequence with more fuel gives the same
result: the same values, the same automaton and the same trace. -/
theorem evalSeqItems_mono (n n' : Nat) (h : n ≤ n') (items : List Expr) (env : Env)
    (st : String) (m : Automaton) (r : List Value × Automaton × Trace)
    (hr : evalSeqItems n items env st m = some r) :
    evalSeqItems n' items env st m = some r :=
  (eval_mono n).2 n' h items env st m r hr

end

end Quiver
