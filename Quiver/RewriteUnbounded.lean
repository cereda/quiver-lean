/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Budget
public import Quiver.Eval
public import Quiver.EvalMono
public import Quiver.Match
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.RewriteMono
public import Quiver.RewriteFinite
public import Quiver.EvalUnbounded

public import Mathlib.Data.Nat.Init

/-!
# The rewriting of a step without a fuel

The rewriting of the module `Quiver/Rewrite.lean` is a bounded model of the
rewriting of the reference implementation: the application of the clauses
spends one unit of fuel at every clause it applies, and the evaluation of the
terms of the clauses spends the fuel of the evaluation of the budget of the
run.

The module `Quiver/RewriteFinite.lean` removes the first of the two bounds: the
application of the clauses is given without a fuel, as a well-founded
recursion over the tree of the clauses.  The second bound — the fuel of the
evaluation — is still there, and this module removes it as well.

The module is a *parallel* one: it does not touch `Quiver/RewriteFinite.lean`,
and it gives the rewriting with a **parameterised evaluator**.  The
application of the clauses, of one clause, of a sweep and the firings of a
sweep are given with an evaluator as a parameter, and the fuel of the
evaluation is not among the arguments: the evaluator is what evaluates the
terms of the clauses, and the unbounded evaluator of the module
`Quiver/EvalUnbounded.lean` is the evaluator of the reference implementation.

The module then relates the rewriting without a fuel to the bounded model of
the formalisation:

* the rewriting with the unbounded evaluator succeeds with the same result as
  the bounded rewriting whenever the bounded one succeeds: the bounded model
  never has more than the unbounded one (`applyClausesFiniteUnbounded_of_bounded`);
* the rewriting with the unbounded evaluator succeeds if and only if some
  bounded rewriting succeeds, and it gives the same result
  (`applyClausesFiniteUnbounded_eq_some_iff`): the two models agree on the
  rewriting;
* the rewriting without a fuel fails if and only if the bounded rewriting
  fails at every fuel of the rewriting and at every fuel of the evaluation
  (`applyClausesFiniteUnbounded_none_iff`): the divergence of the rewriting is
  the divergence of the evaluations of its terms, and nothing else.

The proof of the correspondence uses the monotonicity of the rewriting in the
fuel of the evaluation (`eval_fuel_mono`): the rewriting does not depend on
the fuel of the evaluation, once it succeeds.
-/

namespace Quiver

@[expose] public section

noncomputable section

open Classical

/-! ## The evaluator -/

/--
The type of an evaluator: it evaluates a term in an environment, at a state,
against an automaton.
-/
abbrev Evaluator := Expr → Env → String → Automaton → EvalResult

/--
The evaluator of a budget: it evaluates the terms of the clauses with the
fuel of the evaluation of the budget.
-/
def budgetEvaluator (b : Budget) : Evaluator :=
  fun e env st m => eval e env st m b

/--
The evaluator without a fuel: it evaluates the terms of the clauses as the
reference implementation does, and the evaluation of a term that diverges
fails.
-/
def unboundedEvaluator : Evaluator :=
  fun e env st m => evalUnboundedExpr e env st m

/-! ## The elementary actions, with a parameterised evaluator -/

/--
The removal action of a clause, with a parameterised evaluator: it removes
the transitions denoted by the key of the left-hand side.

The evaluator is what evaluates the left-hand side, and the module
`Quiver/EvalUnbounded.lean` gives the evaluator of the reference
implementation, which has no fuel of its own.
-/
def applyRemovalWith (ev : Evaluator) : Expr → Value → Env → Automaton → String →
    Option ClauseResult
  | left, subject, env, m, st =>
      match matchTerm left subject env with
      | none => none
      | some currentEnv =>
          match ev left currentEnv st m with
          | none => none
          | some (v, m1, tr) =>
              match transitionKey v with
              | none => some ⟨currentEnv, m1, tr⟩
              | some key =>
                  some ⟨currentEnv, removeTransition m1 key,
                    tr ++ [traceRemove key.source key.labels]⟩

/--
The insertion action of a clause, with a parameterised evaluator: it inserts
the transitions denoted by the right-hand side.
-/
def applyInsertionWith (ev : Evaluator) : Expr → Expr → Value → Env → Automaton → String →
    Option ClauseResult
  | expr, left, subject, env, m, st =>
      match matchTerm left subject env with
      | none => none
      | some currentEnv =>
          match ev expr currentEnv st m with
          | none => none
          | some (v, m1, tr) =>
              let ts := transitionsOf v
              let lines := ts.map fun t => traceInsert t.source t.label t.target t.value
              some ⟨currentEnv, insertTransitions m1 ts, tr ++ lines⟩

/-! ## The rewriting without a fuel, with a parameterised evaluator -/

mutual

/--
The application of a list of clauses, without a fuel and with a parameterised
evaluator.

The application is a well-founded recursion over the tree of the clauses: the
tree is finite, and the recursion goes down it.
-/
def applyClausesFiniteWith (ev : Evaluator) : List Clause → Value → Env → Automaton → String →
    UnboundedOutcome ClauseResult
  | [], _, env, m, _ => ⟨some ⟨env, m, []⟩, 0⟩
  | c :: cs, subject, env, m, st =>
      match applyClauseFiniteWith ev c subject env m st with
      | ⟨none, n1⟩ => ⟨none, n1 + 1⟩
      | ⟨some r1, n1⟩ =>
          match applyClausesFiniteWith ev cs subject r1.env r1.automaton st with
          | ⟨none, n2⟩ => ⟨none, max n1 n2 + 1⟩
          | ⟨some r2, n2⟩ =>
              ⟨some ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩, max n1 n2 + 1⟩
termination_by clauses => (clauseTreeSizeList clauses, 0)
decreasing_by
  all_goals
    have hcons : clauseTreeSizeList (c :: cs) = 1 + clauseTreeSize c + clauseTreeSizeList cs := rfl
    have hpos : 0 < clauseTreeSizeList cs := clauseTreeSizeList_pos cs
    exact Prod.Lex.left _ _ (by omega)

/--
The application of one clause, without a fuel and with a parameterised
evaluator.

The application of a clause that is a block runs the clauses of the block, and
the application of a clause that is a sweep runs the firings of the sweep;
both go down the tree of the clauses.
-/
def applyClauseFiniteWith (ev : Evaluator) : Clause → Value → Env → Automaton → String →
    UnboundedOutcome ClauseResult
  | .mk left right, subject, env, m, st =>
      match right with
      | .sweep clauses =>
          match applySweepFiniteWith ev left clauses env m st with
          | ⟨res, n⟩ => ⟨res, n + 1⟩
      | .wildcard =>
          match applyRemovalWith ev left subject env m st with
          | none => ⟨none, 0⟩
          | some r => ⟨some r, 0⟩
      | .rhs expr =>
          match applyInsertionWith ev expr left subject env m st with
          | none => ⟨none, 0⟩
          | some r => ⟨some r, 0⟩
      | .block clauses =>
          match matchTerm left subject env with
          | none => ⟨some ⟨env, m, []⟩, 0⟩
          | some env2 =>
              match applyClausesFiniteWith ev clauses subject env2 m st with
              | ⟨none, n⟩ => ⟨none, n + 1⟩
              | ⟨some r, n⟩ => ⟨some ⟨r.env, r.automaton, r.trace⟩, n + 1⟩
termination_by clause => (clauseTreeSize clause + 1, 0)
decreasing_by
  all_goals
    first
    | have h : clauseTreeSize (.mk left (.sweep clauses)) = 1 + clauseTreeSizeList clauses := rfl
      exact Prod.Lex.left _ _ (by omega)
    | have h : clauseTreeSize (.mk left (.block clauses)) = 1 + clauseTreeSizeList clauses := rfl
      exact Prod.Lex.left _ _ (by omega)

/--
The application of a sweep, without a fuel and with a parameterised evaluator.

The firings of the sweep are collected before the first firing, so their
number is the number of the transitions of the automaton when the sweep
starts, and the recursion over the firings is finite.
-/
def applySweepFiniteWith (ev : Evaluator) : Expr → List Clause → Env → Automaton → String →
    UnboundedOutcome ClauseResult
  | pattern, clauses, env, m, st =>
      let setup := sweepSetup pattern env m
      match sweepFiringsFiniteWith ev pattern setup.1 setup.2.1 clauses env m st setup.2.2 with
      | ⟨none, n⟩ => ⟨none, n + 1⟩
      | ⟨some (collected, m1, tr), n⟩ =>
          let bindings := collected.map fun p => (p.fst, Value.set p.2)
          ⟨some ⟨env.merge (Env.ofBindings bindings), m1, tr⟩, n + 1⟩
termination_by _pattern clauses => (clauseTreeSizeList clauses + 1, 0)
decreasing_by
  exact Prod.Lex.left _ _ (by omega)

/--
The firings of a sweep, without a fuel and with a parameterised evaluator.
-/
def sweepFiringsFiniteWith (ev : Evaluator) : Expr → List (Env × Value) →
    List (String × String) → List Clause → Env → Automaton → String →
    List (String × List Value) → UnboundedOutcome (List (String × List Value) × Automaton × Trace)
  | _pattern, [], _vars, _clauses, _env, m, _st, collected => ⟨some (collected, m, []), 0⟩
  | pattern, (firingEnv, term) :: firings, vars, clauses, env, m, st, collected =>
      let setup := sweepFiringSetup vars firingEnv collected env
      match applyClausesFiniteWith ev clauses term setup.2 m st with
      | ⟨none, n1⟩ => ⟨none, n1 + 1⟩
      | ⟨some r, n1⟩ =>
          match sweepFiringsFiniteWith ev pattern firings vars clauses env r.automaton st setup.1 with
          | ⟨none, n2⟩ => ⟨none, max n1 n2 + 1⟩
          | ⟨some (collected2, m2, tr2), n2⟩ =>
              ⟨some (collected2, m2, [traceSweep pattern term] ++ r.trace ++ tr2), max n1 n2 + 1⟩
termination_by _pattern firings _vars clauses _env _m _st _collected =>
  (clauseTreeSizeList clauses, firings.length)
decreasing_by
  all_goals
    simp only [List.length_cons]
    exact Prod.Lex.right _ (by omega)

end

/-! ## The equations of the rewriting without a fuel -/

/--
The application of a list of clauses whose first clause fails.
-/
theorem applyClausesFiniteWith_cons_none {ev : Evaluator} {c : Clause} {cs : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String} {n : Nat}
    (h : applyClauseFiniteWith ev c subject env m st = ⟨none, n⟩) :
    applyClausesFiniteWith ev (c :: cs) subject env m st = ⟨none, n + 1⟩ := by
  simp only [applyClausesFiniteWith.eq_2, h]

/--
The application of a list of clauses whose first clause succeeds and whose
remaining clauses fail.
-/
theorem applyClausesFiniteWith_cons_some_none {ev : Evaluator} {c : Clause} {cs : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String} {r1 : ClauseResult} {n1 : Nat}
    (h1 : applyClauseFiniteWith ev c subject env m st = ⟨some r1, n1⟩)
    {n2 : Nat}
    (h2 : applyClausesFiniteWith ev cs subject r1.env r1.automaton st = ⟨none, n2⟩) :
    applyClausesFiniteWith ev (c :: cs) subject env m st = ⟨none, max n1 n2 + 1⟩ := by
  simp only [applyClausesFiniteWith.eq_2, h1, h2]

/--
The application of a list of clauses that succeeds.
-/
theorem applyClausesFiniteWith_cons_some {ev : Evaluator} {c : Clause} {cs : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String} {r1 : ClauseResult} {n1 : Nat}
    (h1 : applyClauseFiniteWith ev c subject env m st = ⟨some r1, n1⟩)
    {r2 : ClauseResult} {n2 : Nat}
    (h2 : applyClausesFiniteWith ev cs subject r1.env r1.automaton st = ⟨some r2, n2⟩) :
    applyClausesFiniteWith ev (c :: cs) subject env m st =
      ⟨some ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩, max n1 n2 + 1⟩ := by
  simp only [applyClausesFiniteWith.eq_2, h1, h2]

/-- The application of a clause that is a sweep. -/
theorem applyClauseFiniteWith_sweep {ev : Evaluator} {left : Expr} {clauses : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String} {res : Option ClauseResult}
    {n : Nat}
    (h : applySweepFiniteWith ev left clauses env m st = ⟨res, n⟩) :
    applyClauseFiniteWith ev (Clause.mk left (ClauseRight.sweep clauses)) subject env m st =
      ⟨res, n + 1⟩ := by
  simp only [applyClauseFiniteWith.eq_1, h]

/-- The application of a clause whose action is a removal, when the removal fails. -/
theorem applyClauseFiniteWith_wildcard_none {ev : Evaluator} {left : Expr} {subject : Value}
    {env : Env} {m : Automaton} {st : String}
    (h : applyRemovalWith ev left subject env m st = none) :
    applyClauseFiniteWith ev (Clause.mk left ClauseRight.wildcard) subject env m st = ⟨none, 0⟩ := by
  simp only [applyClauseFiniteWith.eq_2, h]

/-- The application of a clause whose action is a removal, when the removal succeeds. -/
theorem applyClauseFiniteWith_wildcard_some {ev : Evaluator} {left : Expr} {subject : Value}
    {env : Env} {m : Automaton} {st : String} {r : ClauseResult}
    (h : applyRemovalWith ev left subject env m st = some r) :
    applyClauseFiniteWith ev (Clause.mk left ClauseRight.wildcard) subject env m st = ⟨some r, 0⟩ := by
  simp only [applyClauseFiniteWith.eq_2, h]

/-- The application of a clause whose action is an insertion, when the insertion fails. -/
theorem applyClauseFiniteWith_rhs_none {ev : Evaluator} {left expr : Expr} {subject : Value}
    {env : Env} {m : Automaton} {st : String}
    (h : applyInsertionWith ev expr left subject env m st = none) :
    applyClauseFiniteWith ev (Clause.mk left (ClauseRight.rhs expr)) subject env m st = ⟨none, 0⟩ := by
  simp only [applyClauseFiniteWith.eq_3, h]

/-- The application of a clause whose action is an insertion, when the insertion succeeds. -/
theorem applyClauseFiniteWith_rhs_some {ev : Evaluator} {left expr : Expr} {subject : Value}
    {env : Env} {m : Automaton} {st : String} {r : ClauseResult}
    (h : applyInsertionWith ev expr left subject env m st = some r) :
    applyClauseFiniteWith ev (Clause.mk left (ClauseRight.rhs expr)) subject env m st = ⟨some r, 0⟩ := by
  simp only [applyClauseFiniteWith.eq_3, h]

/-- The application of a clause that is a block, when the pattern does not match. -/
theorem applyClauseFiniteWith_block_none {ev : Evaluator} {left : Expr} {clauses : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String}
    (h : matchTerm left subject env = none) :
    applyClauseFiniteWith ev (Clause.mk left (ClauseRight.block clauses)) subject env m st =
      ⟨some ⟨env, m, []⟩, 0⟩ := by
  simp only [applyClauseFiniteWith.eq_4, h]

/-- The application of a clause that is a block, when the clauses of the block fail. -/
theorem applyClauseFiniteWith_block_none2 {ev : Evaluator} {left : Expr} {clauses : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String} {env2 : Env} {n : Nat}
    (h1 : matchTerm left subject env = some env2)
    (h2 : applyClausesFiniteWith ev clauses subject env2 m st = ⟨none, n⟩) :
    applyClauseFiniteWith ev (Clause.mk left (ClauseRight.block clauses)) subject env m st =
      ⟨none, n + 1⟩ := by
  simp only [applyClauseFiniteWith.eq_4, h1, h2]

/-- The application of a clause that is a block, when the clauses of the block succeed. -/
theorem applyClauseFiniteWith_block_some {ev : Evaluator} {left : Expr} {clauses : List Clause}
    {subject : Value} {env : Env} {m : Automaton} {st : String} {env2 : Env} {r : ClauseResult}
    {n : Nat}
    (h1 : matchTerm left subject env = some env2)
    (h2 : applyClausesFiniteWith ev clauses subject env2 m st = ⟨some r, n⟩) :
    applyClauseFiniteWith ev (Clause.mk left (ClauseRight.block clauses)) subject env m st =
      ⟨some ⟨r.env, r.automaton, r.trace⟩, n + 1⟩ := by
  simp only [applyClauseFiniteWith.eq_4, h1, h2]

/-- The application of a sweep whose firings fail. -/
theorem applySweepFiniteWith_none {ev : Evaluator} {pattern : Expr} {clauses : List Clause}
    {env : Env} {m : Automaton} {st : String} {n : Nat}
    (h : sweepFiringsFiniteWith ev pattern (sweepSetup pattern env m).1
      (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 = ⟨none, n⟩) :
    applySweepFiniteWith ev pattern clauses env m st = ⟨none, n + 1⟩ := by
  simp only [applySweepFiniteWith.eq_1, h]

/-- The application of a sweep whose firings succeed. -/
theorem applySweepFiniteWith_some {ev : Evaluator} {pattern : Expr} {clauses : List Clause}
    {env : Env} {m : Automaton} {st : String} {collected : List (String × List Value)} {m1 : Automaton}
    {tr : Trace} {n : Nat}
    (h : sweepFiringsFiniteWith ev pattern (sweepSetup pattern env m).1
      (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 = ⟨some (collected, m1, tr), n⟩) :
    applySweepFiniteWith ev pattern clauses env m st =
      ⟨some ⟨env.merge (Env.ofBindings (collected.map fun p => (p.fst, Value.set p.snd))), m1, tr⟩, n + 1⟩ := by
  simp only [applySweepFiniteWith.eq_1, h]

/-- The firings of a sweep, when the sweep has no firing. -/
theorem sweepFiringsFiniteWith_cons_nil {ev : Evaluator} {pattern : Expr}
    {vars : List (String × String)} {clauses : List Clause} {env : Env} {m : Automaton}
    {st : String} {collected : List (String × List Value)} :
    sweepFiringsFiniteWith ev pattern [] vars clauses env m st collected = ⟨some (collected, m, []), 0⟩ := by
  simp only [sweepFiringsFiniteWith.eq_1]

/-- The firings of a sweep, when the clauses of the firing fail. -/
theorem sweepFiringsFiniteWith_cons_none {ev : Evaluator} {pattern : Expr} {firingEnv : Env}
    {term : Value} {firings : List (Env × Value)} {vars : List (String × String)}
    {clauses : List Clause} {env : Env} {m : Automaton} {st : String}
    {collected : List (String × List Value)} {n : Nat}
    (h : applyClausesFiniteWith ev clauses term (sweepFiringSetup vars firingEnv collected env).2 m st =
      ⟨none, n⟩) :
    sweepFiringsFiniteWith ev pattern ((firingEnv, term) :: firings) vars clauses env m st collected =
      ⟨none, n + 1⟩ := by
  simp only [sweepFiringsFiniteWith.eq_2, h]

/-- The firings of a sweep, when the clauses of the firing succeed and the next firing fails. -/
theorem sweepFiringsFiniteWith_cons_some_none {ev : Evaluator} {pattern : Expr} {firingEnv : Env}
    {term : Value} {firings : List (Env × Value)} {vars : List (String × String)}
    {clauses : List Clause} {env : Env} {m : Automaton} {st : String}
    {collected : List (String × List Value)} {r : ClauseResult} {n1 : Nat}
    (h1 : applyClausesFiniteWith ev clauses term (sweepFiringSetup vars firingEnv collected env).2 m st =
      ⟨some r, n1⟩)
    {n2 : Nat}
    (h2 : sweepFiringsFiniteWith ev pattern firings vars clauses env r.automaton st
      (sweepFiringSetup vars firingEnv collected env).1 = ⟨none, n2⟩) :
    sweepFiringsFiniteWith ev pattern ((firingEnv, term) :: firings) vars clauses env m st collected =
      ⟨none, max n1 n2 + 1⟩ := by
  simp only [sweepFiringsFiniteWith.eq_2, h1, h2]

/-- The firings of a sweep, when the clauses of the firing and the next firing succeed. -/
theorem sweepFiringsFiniteWith_cons_some {ev : Evaluator} {pattern : Expr} {firingEnv : Env}
    {term : Value} {firings : List (Env × Value)} {vars : List (String × String)}
    {clauses : List Clause} {env : Env} {m : Automaton} {st : String}
    {collected : List (String × List Value)} {r : ClauseResult} {n1 : Nat}
    (h1 : applyClausesFiniteWith ev clauses term (sweepFiringSetup vars firingEnv collected env).2 m st =
      ⟨some r, n1⟩)
    {collected2 : List (String × List Value)} {m2 : Automaton} {tr2 : Trace} {n2 : Nat}
    (h2 : sweepFiringsFiniteWith ev pattern firings vars clauses env r.automaton st
      (sweepFiringSetup vars firingEnv collected env).1 = ⟨some (collected2, m2, tr2), n2⟩) :
    sweepFiringsFiniteWith ev pattern ((firingEnv, term) :: firings) vars clauses env m st collected =
      ⟨some (collected2, m2, [traceSweep pattern term] ++ r.trace ++ tr2), max n1 n2 + 1⟩ := by
  simp only [sweepFiringsFiniteWith.eq_2, h1, h2]

/-! ## The equations of the bounded rewriting -/

/--
The bounded application of a sweep, in terms of the firings of the sweep.
-/
theorem applySweep_eq' {n : Nat} {pattern : Expr} {clauses : List Clause} {env : Env} {m : Automaton}
    {st : String} {b : Budget} :
    applySweep (Nat.succ n) pattern clauses env m st b =
      match sweepFirings n pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
          (sweepSetup pattern env m).2.2 b with
      | none => none
      | some (collected, m1, tr) =>
          some ⟨env.merge (Env.ofBindings (collected.map fun p => (p.fst, Value.set p.snd))), m1, tr⟩ := by
  rfl

/-- The bounded firings of a sweep, when the sweep has no firing. -/
theorem sweepFirings_eq_nil' {n : Nat} {pattern : Expr} {vars : List (String × String)}
    {clauses : List Clause} {env : Env} {m : Automaton} {st : String}
    {collected : List (String × List Value)} {b : Budget} :
    sweepFirings (Nat.succ n) pattern [] vars clauses env m st collected b = some (collected, m, []) := by
  rfl

/-- The bounded firings of a sweep, in terms of the clauses of the firing and of the next firing. -/
theorem sweepFirings_eq_cons' {n : Nat} {pattern : Expr} {firingEnv : Env} {term : Value}
    {firings : List (Env × Value)} {vars : List (String × String)} {clauses : List Clause} {env : Env}
    {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget} :
    sweepFirings (Nat.succ n) pattern ((firingEnv, term) :: firings) vars clauses env m st collected b =
      match applyClauses n clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b with
      | none => none
      | some r1 =>
        match sweepFirings n pattern firings vars clauses env r1.automaton st
            (sweepFiringSetup vars firingEnv collected env).1 b with
        | none => none
        | some (collected2, m2, tr2) => some (collected2, m2, [traceSweep pattern term] ++ r1.trace ++ tr2) := by
  rfl

/-! ## The rewriting does not depend on the fuel of the evaluation -/

/--
The monotonicity of the rewriting in the fuel of the evaluation, in its four
halves: the application of a list of clauses, the application of one clause,
the application of a sweep, and the firings of a sweep.

The statement is the conjunction of the four halves, so that the induction on
the fuel is mutual: a clause may be a sweep, a sweep runs clauses, and a
block of clauses runs clauses.
-/
def EvalFuelMono (n : Nat) : Prop :=
  (∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (b b' : Budget) (r : ClauseResult),
      b.evalFuel ≤ b'.evalFuel → applyClauses n clauses subject env m st b = some r →
        applyClauses n clauses subject env m st b' = some r) ∧
  (∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (b b' : Budget) (r : ClauseResult),
      b.evalFuel ≤ b'.evalFuel → applyClause n clause subject env m st b = some r →
        applyClause n clause subject env m st b' = some r) ∧
  (∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (b b' : Budget) (r : ClauseResult),
      b.evalFuel ≤ b'.evalFuel → applySweep n pattern clauses env m st b = some r →
        applySweep n pattern clauses env m st b' = some r) ∧
  (∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value)) (b b' : Budget)
      (r : List (String × List Value) × Automaton × Trace),
      b.evalFuel ≤ b'.evalFuel → sweepFirings n pattern firings vars clauses env m st collected b = some r →
        sweepFirings n pattern firings vars clauses env m st collected b' = some r)

/--
The rewriting does not depend on the fuel of the evaluation, once it
succeeds: the rewriting with more fuel of the evaluation gives the same
result.

The proof is an induction on the fuel of the rewriting, with a strong
induction, and it is mutual over the four functions of the rewriting.
-/
theorem eval_fuel_mono : ∀ n, EvalFuelMono n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [EvalFuelMono]
  constructor
  · -- the application of a list of clauses
    intro clauses subject env m st b b' r hbf h
    cases n with
    | zero =>
        simp only [applyClauses] at h
        exact absurd h (by simp)
    | succ k =>
        cases clauses with
        | nil =>
            simp only [applyClauses] at h ⊢
            exact h
        | cons c clauses =>
            simp only [applyClauses] at h ⊢
            cases h1 : applyClause k c subject env m st b with
            | none =>
                simp only [h1] at h
                cases h
            | some r1 =>
                cases h2 : applyClauses k clauses subject r1.env r1.automaton st b with
                | none =>
                    simp only [h1, h2] at h
                    cases h
                | some r2 =>
                    simp only [h1, h2] at h
                    have hr : r = ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ :=
                        Option.some.inj h.symm
                    rw [hr]
                    have h1' : applyClause k c subject env m st b' = some r1 :=
                        (ih k (by omega)).2.1 c subject env m st b b' r1 hbf h1
                    have h2' : applyClauses k clauses subject r1.env r1.automaton st b' = some r2 :=
                        (ih k (by omega)).1 clauses subject r1.env r1.automaton st b b' r2 hbf h2
                    simp only [h1', h2']
  constructor
  · -- the application of one clause
    intro clause subject env m st b b' r hbf h
    cases n with
    | zero =>
        simp only [applyClause] at h
        exact absurd h (by simp)
    | succ k =>
        cases clause with
        | mk left right =>
            cases right with
            | sweep clauses =>
                simp only [applyClause] at h ⊢
                exact (ih k (by omega)).2.2.1 left clauses env m st b b' r hbf h
            | wildcard =>
                simp only [applyClause, applyRemoval] at h ⊢
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    cases h
                | some currentEnv =>
                    cases h2 : eval left currentEnv st m b with
                    | none =>
                        simp only [h1, h2] at h
                        cases h
                    | some res =>
                        simp only [h1, h2] at h
                        have h2e : evalExpr b.evalFuel left currentEnv st m = some res := by
                            simpa only [eval] using h2
                        have h2' : evalExpr b'.evalFuel left currentEnv st m = some res :=
                            evalExpr_mono b.evalFuel b'.evalFuel hbf left currentEnv st m res h2e
                        simp only [eval, h2']
                        exact h
            | rhs expr =>
                simp only [applyClause, applyInsertion] at h ⊢
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    cases h
                | some currentEnv =>
                    cases h2 : eval expr currentEnv st m b with
                    | none =>
                        simp only [h1, h2] at h
                        cases h
                    | some res =>
                        simp only [h1, h2] at h
                        have h2e : evalExpr b.evalFuel expr currentEnv st m = some res := by
                            simpa only [eval] using h2
                        have h2' : evalExpr b'.evalFuel expr currentEnv st m = some res :=
                            evalExpr_mono b.evalFuel b'.evalFuel hbf expr currentEnv st m res h2e
                        simp only [eval, h2']
                        exact h
            | block clauses =>
                simp only [applyClause] at h ⊢
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    exact h
                | some env2 =>
                    cases h2 : applyClauses k clauses subject env2 m st b with
                    | none =>
                        simp only [h1, h2] at h
                        cases h
                    | some r2 =>
                        simp only [h1, h2] at h
                        have hr : r = ⟨r2.env, r2.automaton, r2.trace⟩ := Option.some.inj h.symm
                        rw [hr]
                        have h2' : applyClauses k clauses subject env2 m st b' = some r2 :=
                            (ih k (by omega)).1 clauses subject env2 m st b b' r2 hbf h2
                        simp only [h2']
  constructor
  · -- the application of a sweep
    intro pattern clauses env m st b b' r hbf h
    cases n with
    | zero =>
        simp only [applySweep] at h
        exact absurd h (by simp)
    | succ k =>
        rw [applySweep_eq'] at h ⊢
        cases h1 : sweepFirings k pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
            (sweepSetup pattern env m).2.2 b with
        | none =>
            simp only [h1] at h
            cases h
        | some res =>
            simp only [h1] at h
            have h1' : sweepFirings k pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
                (sweepSetup pattern env m).2.2 b' = some res :=
                (ih k (by omega)).2.2.2 pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses
                  env m st (sweepSetup pattern env m).2.2 b b' res hbf h1
            simp only [h1']
            exact h
  · -- the firings of a sweep
    intro pattern firings vars clauses env m st collected b b' r hbf h
    cases n with
    | zero =>
        simp only [sweepFirings] at h
        exact absurd h (by simp)
    | succ k =>
        cases firings with
        | nil =>
            rw [sweepFirings_eq_nil'] at h ⊢
            exact h
        | cons g firings =>
            rcases g with ⟨firingEnv, term⟩
            rw [sweepFirings_eq_cons'] at h ⊢
            cases h1 : applyClauses k clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b with
            | none =>
                simp only [h1] at h
                cases h
            | some r1 =>
                cases h2 : sweepFirings k pattern firings vars clauses env r1.automaton st
                    (sweepFiringSetup vars firingEnv collected env).1 b with
                | none =>
                    simp only [h1, h2] at h
                    cases h
                | some res =>
                    simp only [h1, h2] at h
                    have hr : r = (res.1, res.2.1, [traceSweep pattern term] ++ r1.trace ++ res.2.2) :=
                        Option.some.inj h.symm
                    rw [hr]
                    have h1' : applyClauses k clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b' = some r1 :=
                        (ih k (by omega)).1 clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b b' r1 hbf h1
                    have h2' : sweepFirings k pattern firings vars clauses env r1.automaton st
                        (sweepFiringSetup vars firingEnv collected env).1 b' = some res :=
                        (ih k (by omega)).2.2.2 pattern firings vars clauses env r1.automaton st
                          (sweepFiringSetup vars firingEnv collected env).1 b b' res hbf h2
                    simp only [h1', h2']

/-! ## The rewriting without a fuel succeeds when the bounded one succeeds -/

/--
The outcome of an application, when its result is given: the application
succeeds with that result.
-/
theorem outcome_eq_of_result {X : Type} {o : UnboundedOutcome X} {r : X}
    (h : o.result = some r) : ∃ n, o = ⟨some r, n⟩ := by
  cases o with
  | mk res n =>
      cases res with
      | none => simp at h
      | some r' =>
          have hr : r' = r := by
            have h' : some r' = some r := h
            exact Option.some.inj h'
          subst hr
          exact ⟨n, rfl⟩

/--
The statement of the correspondence from the bounded model to the rewriting
without a fuel, in its four halves: the application of a list of clauses, the
application of one clause, the application of a sweep, and the firings of a
sweep.
-/
def BoundedToUnbounded (f : Nat) : Prop :=
  (∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (b : Budget) (r : ClauseResult),
      applyClauses f clauses subject env m st b = some r →
        (applyClausesFiniteWith unboundedEvaluator clauses subject env m st).result = some r) ∧
  (∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (b : Budget) (r : ClauseResult),
      applyClause f clause subject env m st b = some r →
        (applyClauseFiniteWith unboundedEvaluator clause subject env m st).result = some r) ∧
  (∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (b : Budget) (r : ClauseResult),
      applySweep f pattern clauses env m st b = some r →
        (applySweepFiniteWith unboundedEvaluator pattern clauses env m st).result = some r) ∧
  (∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value)) (b : Budget)
      (r : List (String × List Value) × Automaton × Trace),
      sweepFirings f pattern firings vars clauses env m st collected b = some r →
        (sweepFiringsFiniteWith unboundedEvaluator pattern firings vars clauses env m st collected).result = some r)

/--
The rewriting without a fuel succeeds whenever the bounded rewriting
succeeds, and it gives the same result.

The proof is an induction on the fuel of the rewriting, with a strong
induction, and it is mutual over the four functions of the rewriting.  The
only difference between the two models is the fuel: the evaluation of the
terms of the clauses is the one of the reference implementation, and a
successful evaluation gives the same result as the bounded one.
-/
theorem bounded_to_unbounded : ∀ f, BoundedToUnbounded f := by
  intro f
  refine Nat.strong_induction_on f ?_
  intro f ih
  simp only [BoundedToUnbounded]
  constructor
  · -- the application of a list of clauses
    intro clauses subject env m st b r h
    cases f with
    | zero =>
        simp only [applyClauses] at h
        exact absurd h (by simp)
    | succ k =>
        cases clauses with
        | nil =>
            simp only [applyClauses] at h
            have hr : r = ⟨env, m, []⟩ := Option.some.inj h.symm
            subst hr
            simp only [applyClausesFiniteWith.eq_1]
        | cons c clauses =>
            simp only [applyClauses] at h
            cases h1 : applyClause k c subject env m st b with
            | none =>
                simp only [h1] at h
                exact absurd h (by simp)
            | some r1 =>
                simp only [h1] at h
                cases h2 : applyClauses k clauses subject r1.env r1.automaton st b with
                | none =>
                    simp only [h2] at h
                    exact absurd h (by simp)
                | some r2 =>
                    simp only [h2] at h
                    have hr : r = ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ :=
                        Option.some.inj h.symm
                    subst hr
                    have hC := (ih k (by omega)).2.1 c subject env m st b r1 h1
                    have hD := (ih k (by omega)).1 clauses subject r1.env r1.automaton st b r2 h2
                    obtain ⟨n1, h3⟩ := outcome_eq_of_result hC
                    obtain ⟨n2, h4⟩ := outcome_eq_of_result hD
                    have h5 := applyClausesFiniteWith_cons_some h3 h4
                    rw [h5]
  constructor
  · -- the application of one clause
    intro clause subject env m st b r h
    cases f with
    | zero =>
        simp only [applyClause] at h
        exact absurd h (by simp)
    | succ k =>
        cases clause with
        | mk left right =>
            cases right with
            | sweep clauses =>
                simp only [applyClause] at h
                have hh := (ih k (by omega)).2.2.1 left clauses env m st b r h
                obtain ⟨n, h3⟩ := outcome_eq_of_result hh
                have h4 := applyClauseFiniteWith_sweep (subject := subject) h3
                rw [h4]
            | wildcard =>
                simp only [applyClause, applyRemoval] at h
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    exact absurd h (by simp)
                | some currentEnv =>
                    cases h2 : eval left currentEnv st m b with
                    | none =>
                        simp only [h1, h2] at h
                        exact absurd h (by simp)
                    | some res =>
                        simp only [h1, h2] at h
                        have he : evalExpr b.evalFuel left currentEnv st m = some res := by
                            simpa only [eval] using h2
                        have h2' : evalUnboundedExpr left currentEnv st m = some res :=
                            evalUnboundedExpr_of_evalExpr left currentEnv st m b.evalFuel res he
                        have h3 : applyRemovalWith unboundedEvaluator left subject env m st = some r := by
                            simp only [applyRemovalWith, unboundedEvaluator, h1, h2']
                            exact h
                        have h4 := applyClauseFiniteWith_wildcard_some h3
                        rw [h4]
            | rhs expr =>
                simp only [applyClause, applyInsertion] at h
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    exact absurd h (by simp)
                | some currentEnv =>
                    cases h2 : eval expr currentEnv st m b with
                    | none =>
                        simp only [h1, h2] at h
                        exact absurd h (by simp)
                    | some res =>
                        simp only [h1, h2] at h
                        have he : evalExpr b.evalFuel expr currentEnv st m = some res := by
                            simpa only [eval] using h2
                        have h2' : evalUnboundedExpr expr currentEnv st m = some res :=
                            evalUnboundedExpr_of_evalExpr expr currentEnv st m b.evalFuel res he
                        have h3 : applyInsertionWith unboundedEvaluator expr left subject env m st = some r := by
                            simp only [applyInsertionWith, unboundedEvaluator, h1, h2']
                            exact h
                        have h4 := applyClauseFiniteWith_rhs_some h3
                        rw [h4]
            | block clauses =>
                simp only [applyClause] at h
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    have hr : r = ⟨env, m, []⟩ := Option.some.inj h.symm
                    subst hr
                    have h4 := applyClauseFiniteWith_block_none (ev := unboundedEvaluator)
                      (clauses := clauses) (m := m) (st := st) h1
                    rw [h4]
                | some env2 =>
                    cases h2 : applyClauses k clauses subject env2 m st b with
                    | none =>
                        simp only [h1, h2] at h
                        exact absurd h (by simp)
                    | some r2 =>
                        simp only [h1, h2] at h
                        have hr : r = ⟨r2.env, r2.automaton, r2.trace⟩ := Option.some.inj h.symm
                        subst hr
                        have hh := (ih k (by omega)).1 clauses subject env2 m st b r2 h2
                        obtain ⟨n, h3⟩ := outcome_eq_of_result hh
                        have h4 := applyClauseFiniteWith_block_some h1 h3
                        rw [h4]
  constructor
  · -- the application of a sweep
    intro pattern clauses env m st b r h
    cases f with
    | zero =>
        simp only [applySweep] at h
        exact absurd h (by simp)
    | succ k =>
        rw [applySweep_eq'] at h
        cases h1 : sweepFirings k pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
            (sweepSetup pattern env m).2.2 b with
        | none =>
            simp only [h1] at h
            exact absurd h (by simp)
        | some res =>
            simp only [h1] at h
            have hr : r = ⟨env.merge (Env.ofBindings (res.1.map fun p => (p.fst, Value.set p.snd))), res.2.1, res.2.2⟩ :=
                Option.some.inj h.symm
            subst hr
            have hh := (ih k (by omega)).2.2.2 pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses
                env m st (sweepSetup pattern env m).2.2 b res h1
            obtain ⟨n, h2⟩ := outcome_eq_of_result hh
            have h3 := applySweepFiniteWith_some h2
            rw [h3]
  · -- the firings of a sweep
    intro pattern firings vars clauses env m st collected b r h
    cases f with
    | zero =>
        simp only [sweepFirings] at h
        exact absurd h (by simp)
    | succ k =>
        cases firings with
        | nil =>
            rw [sweepFirings_eq_nil'] at h
            have hr : r = (collected, m, []) := Option.some.inj h.symm
            subst hr
            simp only [sweepFiringsFiniteWith.eq_1]
        | cons g firings =>
            rcases g with ⟨firingEnv, term⟩
            rw [sweepFirings_eq_cons'] at h
            cases h1 : applyClauses k clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b with
            | none =>
                simp only [h1] at h
                exact absurd h (by simp)
            | some r1 =>
                simp only [h1] at h
                cases h2 : sweepFirings k pattern firings vars clauses env r1.automaton st
                    (sweepFiringSetup vars firingEnv collected env).1 b with
                | none =>
                    simp only [h2] at h
                    exact absurd h (by simp)
                | some res =>
                    simp only [h2] at h
                    have hr : r = (res.1, res.2.1, [traceSweep pattern term] ++ r1.trace ++ res.2.2) :=
                        Option.some.inj h.symm
                    subst hr
                    have hA := (ih k (by omega)).1 clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b r1 h1
                    have hB := (ih k (by omega)).2.2.2 pattern firings vars clauses env r1.automaton st
                        (sweepFiringSetup vars firingEnv collected env).1 b res h2
                    obtain ⟨n1, h3⟩ := outcome_eq_of_result hA
                    obtain ⟨n2, h4⟩ := outcome_eq_of_result hB
                    have h5 := sweepFiringsFiniteWith_cons_some h3 h4
                    rw [h5]

/-! ## The rewriting without a fuel succeeds only when the bounded one succeeds -/

/--
The removal with the unbounded evaluator succeeds if and only if the removal
succeeds with some fuel of the evaluation.
-/
theorem applyRemovalWith_unbounded {left : Expr} {subject : Value} {env : Env} {m : Automaton}
    {st : String} {f : Nat} {ru : ClauseResult}
    (h : applyRemovalWith unboundedEvaluator left subject env m st = some ru) :
    ∃ (n : Nat), applyRemoval left subject env m st { rewriteFuel := f, evalFuel := n } = some ru := by
  simp only [applyRemovalWith, unboundedEvaluator, applyRemoval] at h ⊢
  cases h1 : matchTerm left subject env with
  | none =>
      simp only [h1] at h
      exact absurd h (by simp)
  | some currentEnv =>
      cases h2 : evalUnboundedExpr left currentEnv st m with
      | none =>
          simp only [h1, h2] at h
          exact absurd h (by simp)
      | some res =>
          simp only [h1, h2] at h
          obtain ⟨n, hn⟩ := (evalUnboundedExpr_eq_some_iff left currentEnv st m res).mp h2
          refine ⟨n, ?_⟩
          simp only [eval, hn]
          exact h

/--
The insertion with the unbounded evaluator succeeds if and only if the
insertion succeeds with some fuel of the evaluation.
-/
theorem applyInsertionWith_unbounded {left expr : Expr} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {f : Nat} {ru : ClauseResult}
    (h : applyInsertionWith unboundedEvaluator expr left subject env m st = some ru) :
    ∃ (n : Nat), applyInsertion expr left subject env m st { rewriteFuel := f, evalFuel := n } = some ru := by
  simp only [applyInsertionWith, unboundedEvaluator, applyInsertion] at h ⊢
  cases h1 : matchTerm left subject env with
  | none =>
      simp only [h1] at h
      exact absurd h (by simp)
  | some currentEnv =>
      cases h2 : evalUnboundedExpr expr currentEnv st m with
      | none =>
          simp only [h1, h2] at h
          exact absurd h (by simp)
      | some res =>
          simp only [h1, h2] at h
          obtain ⟨n, hn⟩ := (evalUnboundedExpr_eq_some_iff expr currentEnv st m res).mp h2
          refine ⟨n, ?_⟩
          simp only [eval, hn]
          exact h

/--
The statement of the correspondence from the rewriting without a fuel to the
bounded model, in its four halves: the application of a list of clauses, the
application of one clause, the application of a sweep, and the firings of a
sweep.

The fuel of the application is the one the rewriting needs, and the fuel of
the evaluation is the one the terms of the clauses need.
-/
def UnboundedToBounded (k : Nat) : Prop :=
  (∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (r : ClauseResult),
      applyClausesFiniteWith unboundedEvaluator clauses subject env m st = ⟨some r, k⟩ →
        ∃ (f : Nat) (n : Nat),
          applyClauses f clauses subject env m st { rewriteFuel := f, evalFuel := n } = some r) ∧
  (∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (r : ClauseResult),
      applyClauseFiniteWith unboundedEvaluator clause subject env m st = ⟨some r, k⟩ →
        ∃ (f : Nat) (n : Nat),
          applyClause f clause subject env m st { rewriteFuel := f, evalFuel := n } = some r) ∧
  (∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (r : ClauseResult),
      applySweepFiniteWith unboundedEvaluator pattern clauses env m st = ⟨some r, k⟩ →
        ∃ (f : Nat) (n : Nat),
          applySweep f pattern clauses env m st { rewriteFuel := f, evalFuel := n } = some r) ∧
  (∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value))
      (r : List (String × List Value) × Automaton × Trace),
      sweepFiringsFiniteWith unboundedEvaluator pattern firings vars clauses env m st collected = ⟨some r, k⟩ →
        ∃ (f : Nat) (n : Nat),
          sweepFirings f pattern firings vars clauses env m st collected { rewriteFuel := f, evalFuel := n } = some r)

/--
The rewriting without a fuel succeeds only when the bounded rewriting
succeeds: the bounded model succeeds with the same result, with a fuel of the
rewriting and a fuel of the evaluation that are large enough.

The proof is an induction on the fuel that the rewriting without a fuel needs,
with a strong induction, and it is mutual over the four functions of the
rewriting.  The two models agree on the result, and the proof uses the
monotonicity of the rewriting in the fuel of the evaluation: the terms of the
clauses may be evaluated with a larger fuel, and they give the same result.
-/
theorem unbounded_to_bounded : ∀ k, UnboundedToBounded k := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih
  simp only [UnboundedToBounded]
  constructor
  · -- the application of a list of clauses
    intro clauses subject env m st r h
    cases clauses with
    | nil =>
        have h0 : applyClausesFiniteWith unboundedEvaluator [] subject env m st =
            ⟨some ⟨env, m, []⟩, 0⟩ :=
          applyClausesFiniteWith.eq_1 unboundedEvaluator subject env m st
        rw [h0] at h
        injection h with hres hneed
        have hr : r = ⟨env, m, []⟩ := (Option.some.inj hres).symm
        subst hr
        refine ⟨1, 0, ?_⟩
        simp only [applyClauses]
    | cons c clauses =>
        cases h1 : applyClauseFiniteWith unboundedEvaluator c subject env m st with
        | mk res1 n1 =>
            cases res1 with
            | none =>
                rw [applyClausesFiniteWith_cons_none h1] at h
                injection h with hres hneed
                exact absurd hres (by simp)
            | some r1 =>
                cases h2 : applyClausesFiniteWith unboundedEvaluator clauses subject r1.env r1.automaton st with
                | mk res2 n2 =>
                    cases res2 with
                    | none =>
                        rw [applyClausesFiniteWith_cons_some_none h1 h2] at h
                        injection h with hres hneed
                        exact absurd hres (by simp)
                    | some r2 =>
                        rw [applyClausesFiniteWith_cons_some h1 h2] at h
                        injection h with hres hneed
                        have hr : r = ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ :=
                            (Option.some.inj hres).symm
                        have hk : max n1 n2 + 1 = k := hneed
                        subst hr
                        obtain ⟨f1, n1', hA⟩ := (ih n1 (by omega)).2.1 c subject env m st r1 h1
                        obtain ⟨f2, n2', hB⟩ := (ih n2 (by omega)).1 clauses subject r1.env r1.automaton st r2 h2
                        have hA' : applyClause f1 c subject env m st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some r1 :=
                          (eval_fuel_mono f1).2.1 c subject env m st
                            { rewriteFuel := f1, evalFuel := n1' }
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' }
                            r1 (Nat.le_max_left n1' n2') hA
                        have hA'' : applyClause (max f1 f2) c subject env m st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some r1 :=
                          applyClause_mono f1 (max f1 f2) (by omega) c subject env m st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } r1 hA'
                        have hB' : applyClauses f2 clauses subject r1.env r1.automaton st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some r2 :=
                          (eval_fuel_mono f2).1 clauses subject r1.env r1.automaton st
                            { rewriteFuel := f2, evalFuel := n2' }
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' }
                            r2 (Nat.le_max_right n1' n2') hB
                        have hB'' : applyClauses (max f1 f2) clauses subject r1.env r1.automaton st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some r2 :=
                          applyClauses_mono f2 (max f1 f2) (by omega) clauses subject r1.env r1.automaton st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } r2 hB'
                        refine ⟨Nat.succ (max f1 f2), max n1' n2', ?_⟩
                        simp only [applyClauses, hA'', hB'']
  constructor
  · -- the application of one clause
    intro clause subject env m st r h
    cases clause with
    | mk left right =>
        cases right with
        | sweep clauses =>
            cases h1 : applySweepFiniteWith unboundedEvaluator left clauses env m st with
            | mk res n =>
                cases res with
                | none =>
                    rw [applyClauseFiniteWith_sweep (subject := subject) h1] at h
                    injection h with hres hneed
                    exact absurd hres (by simp)
                | some ru =>
                    rw [applyClauseFiniteWith_sweep (subject := subject) h1] at h
                    injection h with hres hneed
                    have hr : r = ru := (Option.some.inj hres).symm
                    have hk : n + 1 = k := hneed
                    rw [hr]
                    obtain ⟨f, n', hA⟩ := (ih n (by omega)).2.2.1 left clauses env m st ru h1
                    have hA' : applySweep f left clauses env m st
                        { rewriteFuel := Nat.succ f, evalFuel := n' } = some ru :=
                      (eval_fuel_mono f).2.2.1 left clauses env m st
                        { rewriteFuel := f, evalFuel := n' }
                        { rewriteFuel := Nat.succ f, evalFuel := n' }
                        ru (Nat.le_refl n') hA
                    refine ⟨Nat.succ f, n', ?_⟩
                    simp only [applyClause, hA']
        | wildcard =>
            cases h1 : applyRemovalWith unboundedEvaluator left subject env m st with
            | none =>
                rw [applyClauseFiniteWith_wildcard_none h1] at h
                injection h with hres hneed
                exact absurd hres (by simp)
            | some ru =>
                rw [applyClauseFiniteWith_wildcard_some h1] at h
                injection h with hres hneed
                have hr : r = ru := (Option.some.inj hres).symm
                rw [hr]
                obtain ⟨n', hA⟩ := applyRemovalWith_unbounded (f := 1) h1
                refine ⟨1, n', ?_⟩
                simp only [applyClause, hA]
        | rhs expr =>
            cases h1 : applyInsertionWith unboundedEvaluator expr left subject env m st with
            | none =>
                rw [applyClauseFiniteWith_rhs_none h1] at h
                injection h with hres hneed
                exact absurd hres (by simp)
            | some ru =>
                rw [applyClauseFiniteWith_rhs_some h1] at h
                injection h with hres hneed
                have hr : r = ru := (Option.some.inj hres).symm
                rw [hr]
                obtain ⟨n', hA⟩ := applyInsertionWith_unbounded (f := 1) h1
                refine ⟨1, n', ?_⟩
                simp only [applyClause, hA]
        | block clauses =>
            cases h1 : matchTerm left subject env with
            | none =>
                rw [applyClauseFiniteWith_block_none (ev := unboundedEvaluator)
                  (clauses := clauses) (m := m) (st := st) h1] at h
                injection h with hres hneed
                have hr : r = ⟨env, m, []⟩ := (Option.some.inj hres).symm
                subst hr
                refine ⟨1, 0, ?_⟩
                simp only [applyClause, h1]
            | some env2 =>
                cases h2 : applyClausesFiniteWith unboundedEvaluator clauses subject env2 m st with
                | mk res n =>
                    cases res with
                    | none =>
                        rw [applyClauseFiniteWith_block_none2 (ev := unboundedEvaluator)
                          (clauses := clauses) (m := m) (st := st) h1 h2] at h
                        injection h with hres hneed
                        exact absurd hres (by simp)
                    | some r2 =>
                        rw [applyClauseFiniteWith_block_some (ev := unboundedEvaluator)
                          (clauses := clauses) (m := m) (st := st) h1 h2] at h
                        injection h with hres hneed
                        have hr : r = ⟨r2.env, r2.automaton, r2.trace⟩ := (Option.some.inj hres).symm
                        have hk : n + 1 = k := hneed
                        subst hr
                        obtain ⟨f, n', hA⟩ := (ih n (by omega)).1 clauses subject env2 m st r2 h2
                        have hA' : applyClauses f clauses subject env2 m st
                            { rewriteFuel := Nat.succ f, evalFuel := n' } = some r2 :=
                          (eval_fuel_mono f).1 clauses subject env2 m st
                            { rewriteFuel := f, evalFuel := n' }
                            { rewriteFuel := Nat.succ f, evalFuel := n' }
                            r2 (Nat.le_refl n') hA
                        refine ⟨Nat.succ f, n', ?_⟩
                        simp only [applyClause, h1, hA']
  constructor
  · -- the application of a sweep
    intro pattern clauses env m st r h
    cases h1 : sweepFiringsFiniteWith unboundedEvaluator pattern (sweepSetup pattern env m).1
        (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 with
    | mk res n =>
        cases res with
        | none =>
            rw [applySweepFiniteWith_none h1] at h
            injection h with hres hneed
            exact absurd hres (by simp)
        | some ru =>
            rcases ru with ⟨collected, m1, tr⟩
            rw [applySweepFiniteWith_some h1] at h
            injection h with hres hneed
            have hr : r = ⟨env.merge (Env.ofBindings (collected.map fun p => (p.fst, Value.set p.snd))),
                m1, tr⟩ := (Option.some.inj hres).symm
            have hk : n + 1 = k := hneed
            subst hr
            obtain ⟨f, n', hA⟩ := (ih n (by omega)).2.2.2 pattern (sweepSetup pattern env m).1
                (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2
                (collected, m1, tr) h1
            have hA' : sweepFirings f pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1
                clauses env m st (sweepSetup pattern env m).2.2
                { rewriteFuel := Nat.succ f, evalFuel := n' } = some (collected, m1, tr) :=
              (eval_fuel_mono f).2.2.2 pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1
                clauses env m st (sweepSetup pattern env m).2.2
                { rewriteFuel := f, evalFuel := n' }
                { rewriteFuel := Nat.succ f, evalFuel := n' }
                (collected, m1, tr) (Nat.le_refl n') hA
            refine ⟨Nat.succ f, n', ?_⟩
            rw [applySweep_eq']
            simp only [hA']
  · -- the firings of a sweep
    intro pattern firings vars clauses env m st collected r h
    cases firings with
    | nil =>
        have h0 : sweepFiringsFiniteWith unboundedEvaluator pattern [] vars clauses env m st collected =
            ⟨some (collected, m, []), 0⟩ :=
          sweepFiringsFiniteWith.eq_1 unboundedEvaluator pattern vars clauses env m st collected
        rw [h0] at h
        injection h with hres hneed
        have hr : r = (collected, m, []) := (Option.some.inj hres).symm
        subst hr
        refine ⟨1, 0, ?_⟩
        simp only [sweepFirings]
    | cons g firings =>
        rcases g with ⟨firingEnv, term⟩
        cases h1 : applyClausesFiniteWith unboundedEvaluator clauses term
            (sweepFiringSetup vars firingEnv collected env).2 m st with
        | mk res1 n1 =>
            cases res1 with
            | none =>
                rw [sweepFiringsFiniteWith_cons_none h1] at h
                injection h with hres hneed
                exact absurd hres (by simp)
            | some r1 =>
                cases h2 : sweepFiringsFiniteWith unboundedEvaluator pattern firings vars clauses env r1.automaton st
                    (sweepFiringSetup vars firingEnv collected env).1 with
                | mk res2 n2 =>
                    cases res2 with
                    | none =>
                        rw [sweepFiringsFiniteWith_cons_some_none h1 h2] at h
                        injection h with hres hneed
                        exact absurd hres (by simp)
                    | some ru2 =>
                        rcases ru2 with ⟨collected2, m2, tr2⟩
                        rw [sweepFiringsFiniteWith_cons_some h1 h2] at h
                        injection h with hres hneed
                        have hr : r = (collected2, m2, [traceSweep pattern term] ++ r1.trace ++ tr2) :=
                            (Option.some.inj hres).symm
                        have hk : max n1 n2 + 1 = k := hneed
                        subst hr
                        obtain ⟨f1, n1', hA⟩ := (ih n1 (by omega)).1 clauses term
                            (sweepFiringSetup vars firingEnv collected env).2 m st r1 h1
                        obtain ⟨f2, n2', hB⟩ := (ih n2 (by omega)).2.2.2 pattern firings vars clauses env r1.automaton st
                            (sweepFiringSetup vars firingEnv collected env).1 (collected2, m2, tr2) h2
                        have hA' : applyClauses f1 clauses term
                            (sweepFiringSetup vars firingEnv collected env).2 m st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some r1 :=
                          (eval_fuel_mono f1).1 clauses term (sweepFiringSetup vars firingEnv collected env).2 m st
                            { rewriteFuel := f1, evalFuel := n1' }
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' }
                            r1 (Nat.le_max_left n1' n2') hA
                        have hA'' : applyClauses (max f1 f2) clauses term
                            (sweepFiringSetup vars firingEnv collected env).2 m st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some r1 :=
                          applyClauses_mono f1 (max f1 f2) (by omega) clauses term
                            (sweepFiringSetup vars firingEnv collected env).2 m st
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } r1 hA'
                        have hB' : sweepFirings f2 pattern firings vars clauses env r1.automaton st
                            (sweepFiringSetup vars firingEnv collected env).1
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some (collected2, m2, tr2) :=
                          (eval_fuel_mono f2).2.2.2 pattern firings vars clauses env r1.automaton st
                            (sweepFiringSetup vars firingEnv collected env).1
                            { rewriteFuel := f2, evalFuel := n2' }
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' }
                            (collected2, m2, tr2) (Nat.le_max_right n1' n2') hB
                        have hB'' : sweepFirings (max f1 f2) pattern firings vars clauses env r1.automaton st
                            (sweepFiringSetup vars firingEnv collected env).1
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } = some (collected2, m2, tr2) :=
                          sweepFirings_mono f2 (max f1 f2) (by omega) pattern firings vars clauses env r1.automaton st
                            (sweepFiringSetup vars firingEnv collected env).1
                            { rewriteFuel := Nat.succ (max f1 f2), evalFuel := max n1' n2' } (collected2, m2, tr2) hB'
                        refine ⟨Nat.succ (max f1 f2), max n1' n2', ?_⟩
                        rw [sweepFirings_eq_cons']
                        simp only [hA'', hB'']

/-! ## The correspondence between the bounded and the unbounded rewriting -/

/--
The application of the clauses without a fuel succeeds with a result whenever
the bounded application succeeds with the same result.

The bounded application has a fuel of the rewriting and a fuel of the
evaluation; the application without a fuel has neither.
-/
theorem applyClausesFiniteUnbounded_of_bounded {clauses : List Clause} {subject : Value}
    {env : Env} {m : Automaton} {st : String} {r : ClauseResult} {f n : Nat}
    (h : applyClauses f clauses subject env m st { rewriteFuel := f, evalFuel := n } = some r) :
    (applyClausesFiniteWith unboundedEvaluator clauses subject env m st).result = some r :=
  (bounded_to_unbounded f).1 clauses subject env m st { rewriteFuel := f, evalFuel := n } r h

/--
The application of the clauses without a fuel and the bounded application of
the clauses agree: the first succeeds with a result if and only if the second
succeeds with the same result, with a fuel of the rewriting and a fuel of the
evaluation that are large enough.
-/
theorem applyClausesFiniteUnbounded_eq_some_iff {clauses : List Clause} {subject : Value}
    {env : Env} {m : Automaton} {st : String} {r : ClauseResult} :
    (applyClausesFiniteWith unboundedEvaluator clauses subject env m st).result = some r ↔
      ∃ (f : Nat) (n : Nat),
        applyClauses f clauses subject env m st { rewriteFuel := f, evalFuel := n } = some r := by
  constructor
  · intro h
    cases hout : applyClausesFiniteWith unboundedEvaluator clauses subject env m st with
    | mk res n =>
      cases res with
      | none =>
        rw [hout] at h
        simp at h
      | some r' =>
        rw [hout] at h
        have hr : r' = r := Option.some.inj h
        rw [hr] at hout
        obtain ⟨f, n', hb⟩ := (unbounded_to_bounded n).1 clauses subject env m st r hout
        exact ⟨f, n', hb⟩
  · rintro ⟨f, n, hb⟩
    exact applyClausesFiniteUnbounded_of_bounded hb

/--
The application of one clause without a fuel and the bounded application of
the clause agree: the first succeeds with a result if and only if the second
succeeds with the same result.
-/
theorem applyClauseFiniteUnbounded_eq_some_iff {clause : Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {r : ClauseResult} :
    (applyClauseFiniteWith unboundedEvaluator clause subject env m st).result = some r ↔
      ∃ (f : Nat) (n : Nat),
        applyClause f clause subject env m st { rewriteFuel := f, evalFuel := n } = some r := by
  constructor
  · intro h
    cases hout : applyClauseFiniteWith unboundedEvaluator clause subject env m st with
    | mk res n =>
      cases res with
      | none =>
        rw [hout] at h
        simp at h
      | some r' =>
        rw [hout] at h
        have hr : r' = r := Option.some.inj h
        rw [hr] at hout
        obtain ⟨f, n', hb⟩ := (unbounded_to_bounded n).2.1 clause subject env m st r hout
        exact ⟨f, n', hb⟩
  · rintro ⟨f, n, hb⟩
    exact (bounded_to_unbounded f).2.1 clause subject env m st { rewriteFuel := f, evalFuel := n } r hb

/--
The application of a sweep without a fuel and the bounded application of the
sweep agree: the first succeeds with a result if and only if the second
succeeds with the same result.
-/
theorem applySweepFiniteUnbounded_eq_some_iff {pattern : Expr} {clauses : List Clause}
    {env : Env} {m : Automaton} {st : String} {r : ClauseResult} :
    (applySweepFiniteWith unboundedEvaluator pattern clauses env m st).result = some r ↔
      ∃ (f : Nat) (n : Nat),
        applySweep f pattern clauses env m st { rewriteFuel := f, evalFuel := n } = some r := by
  constructor
  · intro h
    cases hout : applySweepFiniteWith unboundedEvaluator pattern clauses env m st with
    | mk res n =>
      cases res with
      | none =>
        rw [hout] at h
        simp at h
      | some r' =>
        rw [hout] at h
        have hr : r' = r := Option.some.inj h
        rw [hr] at hout
        obtain ⟨f, n', hb⟩ := (unbounded_to_bounded n).2.2.1 pattern clauses env m st r hout
        exact ⟨f, n', hb⟩
  · rintro ⟨f, n, hb⟩
    exact (bounded_to_unbounded f).2.2.1 pattern clauses env m st { rewriteFuel := f, evalFuel := n } r hb

/--
The firings of a sweep without a fuel and the bounded firings of the sweep
agree: the first succeed with a result if and only if the second succeed with
the same result.
-/
theorem sweepFiringsFiniteUnbounded_eq_some_iff {pattern : Expr}
    {firings : List (Env × Value)} {vars : List (String × String)} {clauses : List Clause}
    {env : Env} {m : Automaton} {st : String} {collected : List (String × List Value)}
    {r : List (String × List Value) × Automaton × Trace} :
    (sweepFiringsFiniteWith unboundedEvaluator pattern firings vars clauses env m st collected).result =
        some r ↔
      ∃ (f : Nat) (n : Nat),
        sweepFirings f pattern firings vars clauses env m st collected
          { rewriteFuel := f, evalFuel := n } = some r := by
  constructor
  · intro h
    cases hout : sweepFiringsFiniteWith unboundedEvaluator pattern firings vars clauses env m st collected with
    | mk res n =>
      cases res with
      | none =>
        rw [hout] at h
        simp at h
      | some r' =>
        rw [hout] at h
        have hr : r' = r := Option.some.inj h
        rw [hr] at hout
        obtain ⟨f, n', hb⟩ :=
          (unbounded_to_bounded n).2.2.2 pattern firings vars clauses env m st collected r hout
        exact ⟨f, n', hb⟩
  · rintro ⟨f, n, hb⟩
    exact (bounded_to_unbounded f).2.2.2 pattern firings vars clauses env m st collected
      { rewriteFuel := f, evalFuel := n } r hb

/--
The application of the clauses without a fuel fails if and only if the bounded
application fails at every fuel of the rewriting and at every fuel of the
evaluation.

This is the exact gap between the two models: the application without a fuel
fails when the terms of the clauses diverge, and it fails for no other reason.
-/
theorem applyClausesFiniteUnbounded_none_iff {clauses : List Clause} {subject : Value}
    {env : Env} {m : Automaton} {st : String} :
    (applyClausesFiniteWith unboundedEvaluator clauses subject env m st).result = none ↔
      ∀ (f : Nat) (n : Nat),
        applyClauses f clauses subject env m st { rewriteFuel := f, evalFuel := n } = none := by
  constructor
  · intro h f n
    cases hb : applyClauses f clauses subject env m st { rewriteFuel := f, evalFuel := n } with
    | none =>
        rfl
    | some r =>
        have hu := applyClausesFiniteUnbounded_of_bounded hb
        rw [h] at hu
        exact absurd hu (by simp)
  · intro h
    cases hout : applyClausesFiniteWith unboundedEvaluator clauses subject env m st with
    | mk res n =>
      cases res with
      | none =>
        rfl
      | some r' =>
        obtain ⟨f, n', hb⟩ := (unbounded_to_bounded n).1 clauses subject env m st r' hout
        have hn := h f n'
        rw [hn] at hb
        exact absurd hb (by simp)
end

end

end Quiver
