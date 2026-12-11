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
public import Quiver.Match
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.RewriteMono

public import Mathlib.Data.Nat.Init

/-!
# The rewriting of a step is always finite

The interpreter bounds the number of steps of a run, and it does not bound the
rewriting of a step: a sweep fires once per matching transition, so the
rewriting of a step is always finite.  The formalisation is a bounded model,
and it bounds the application of the clauses with a fuel of its own, the
`rewriteFuel` of the record `Budget`.

This module removes that bound from the picture.  It gives the rewriting of a
step *without* a fuel, as a well-founded recursion over the tree of the
clauses, and it proves that the bounded rewriting agrees with it as soon as
the fuel is large enough.  The rewriting of a step is therefore finite: the
unbounded application always ends, and the bounded application reaches its
final result after a finite number of fuel units.

The recursion is well-founded because the tree of the clauses is finite, and
because the firings of a sweep are collected before the first firing, so
their number is the number of the transitions of the automaton when the sweep
starts.  The measure of the recursion is the size of the tree of the clauses,
and the number of the firings that are left.

## The fuel of the unbounded application

The outcome of an unbounded application carries the fuel that the application
needs: the application of the clauses succeeds with a fuel of `f` if and only
if the unbounded application succeeds and `f` is greater than the fuel it
needs.  The fuel of the rewriting bounds the depth of the application, and the
number of the firings of every sweep, and the unbounded application measures
both.
-/

namespace Quiver

@[expose] public section

/-! ## The size of the tree of the clauses -/

mutual

/--
The size of the tree of the clauses of a clause: the number of the clauses of
the tree, the clause itself included.

A clause that is a block or a sweep has the clauses of its body in its tree.
-/
def clauseTreeSize : Clause → Nat
  | .mk _ .wildcard => 1
  | .mk _ (.rhs _) => 1
  | .mk _ (.block clauses) => 1 + clauseTreeSizeList clauses
  | .mk _ (.sweep clauses) => 1 + clauseTreeSizeList clauses

/--
The size of the tree of a list of clauses: the number of the clauses of the
tree, the list itself included.
-/
def clauseTreeSizeList : List Clause → Nat
  | [] => 1
  | c :: cs => 1 + clauseTreeSize c + clauseTreeSizeList cs

end

/-- The tree of a clause has at least one clause. -/
theorem clauseTreeSize_pos (c : Clause) : 0 < clauseTreeSize c := by
  cases c with
  | mk left right =>
      cases right with
      | wildcard => simp [clauseTreeSize]
      | rhs expr => simp [clauseTreeSize]
      | block clauses => simp [clauseTreeSize]; omega
      | sweep clauses => simp [clauseTreeSize]; omega

/-- The tree of a list of clauses has at least one clause. -/
theorem clauseTreeSizeList_pos (cs : List Clause) : 0 < clauseTreeSizeList cs := by
  cases cs with
  | nil => simp [clauseTreeSizeList]
  | cons c cs =>
      simp [clauseTreeSizeList]
      omega

/-! ## The outcome of an application without a fuel -/

/--
The outcome of an application of clauses without a fuel: the result of the
application, when it succeeds, and the fuel that the application needs.
-/
structure UnboundedOutcome (X : Type) where
  /-- The result of the application, when it succeeds. -/
  result : Option X
  /--
  The fuel that the application needs, the first unit of the fuel excluded.

  The fuel is the fuel of the rewriting of the record `Budget`: it bounds the
  depth of the application, and the number of the firings of every sweep.  The
  application succeeds with every fuel `f` such that `need < f`, and it fails
  with every fuel that is not greater than `need`.
  -/
  need : Nat

/-! ## The setup of a sweep -/

/--
The setup of a sweep: the firings of the sweep, the variables of its pattern,
and the initial collection of the values of its set variables.

The firings are collected before the first firing, so the sweep sees the
automaton as it was when it started.
-/
def sweepSetup (pattern : Expr) (env : Env) (m : Automaton) :
    List (Env × Value) × List (String × String) × List (String × List Value) :=
  let (rewritten, vars) := rewriteSetVariables pattern env []
  let firings := m.transitions.filterMap fun t =>
    match matchTerm rewritten (subject t) env with
    | some firingEnv => some (firingEnv, subject t)
    | none => none
  let collected0 := vars.map fun p => (p.fst, ([] : List Value))
  (firings, vars, collected0)

/--
The setup of a firing of a sweep: the collection of the values of the set
variables after the firing, and the scope of the firing.

The scope is the environment of the enclosing clause, extended with the
bindings of the pattern of the sweep, and with the environment of the firing.
-/
def sweepFiringSetup (vars : List (String × String)) (firingEnv : Env)
    (collected : List (String × List Value)) (env : Env) : List (String × List Value) × Env :=
  let collected1 := collectVars vars firingEnv collected
  let firingScope :=
    (env.merge (Env.ofBindings (collected1.map fun p => (p.fst, Value.set p.snd)))).merge firingEnv
  (collected1, firingScope)

/-! ## The rewriting without a fuel -/

mutual

/--
The application of a list of clauses, without a fuel.

The application is a well-founded recursion over the tree of the clauses: the
tree is finite, and the recursion goes down it.
-/
def applyClausesFinite : List Clause → Value → Env → Automaton → String →
    optParam Budget defaultBudget → UnboundedOutcome ClauseResult
  | [], _, env, m, _, _ => ⟨some ⟨env, m, []⟩, 0⟩
  | c :: cs, subject, env, m, st, b =>
      match applyClauseFinite c subject env m st b with
      | ⟨none, n1⟩ => ⟨none, n1 + 1⟩
      | ⟨some r1, n1⟩ =>
          match applyClausesFinite cs subject r1.env r1.automaton st b with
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
The application of one clause, without a fuel.

The application of a clause that is a block runs the clauses of the block, and
the application of a clause that is a sweep runs the firings of the sweep;
both go down the tree of the clauses.
-/
def applyClauseFinite : Clause → Value → Env → Automaton → String →
    optParam Budget defaultBudget → UnboundedOutcome ClauseResult
  | .mk left right, subject, env, m, st, b =>
      match right with
      | .sweep clauses =>
          match applySweepFinite left clauses env m st b with
          | ⟨res, n⟩ => ⟨res, n + 1⟩
      | .wildcard =>
          match applyRemoval left subject env m st b with
          | none => ⟨none, 0⟩
          | some r => ⟨some r, 0⟩
      | .rhs expr =>
          match applyInsertion expr left subject env m st b with
          | none => ⟨none, 0⟩
          | some r => ⟨some r, 0⟩
      | .block clauses =>
          match matchTerm left subject env with
          | none => ⟨some ⟨env, m, []⟩, 0⟩
          | some env2 =>
              match applyClausesFinite clauses subject env2 m st b with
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
The application of a sweep, without a fuel.

The firings of the sweep are collected before the first firing, so their
number is the number of the transitions of the automaton when the sweep
starts, and the recursion over the firings is finite.
-/
def applySweepFinite : Expr → List Clause → Env → Automaton → String →
    optParam Budget defaultBudget → UnboundedOutcome ClauseResult
  | pattern, clauses, env, m, st, b =>
      let setup := sweepSetup pattern env m
      match sweepFiringsFinite pattern setup.1 setup.2.1 clauses env m st setup.2.2 b with
      | ⟨none, n⟩ => ⟨none, n + 1⟩
      | ⟨some (collected, m1, tr), n⟩ =>
          let bindings := collected.map fun p => (p.fst, Value.set p.snd)
          ⟨some ⟨env.merge (Env.ofBindings bindings), m1, tr⟩, n + 1⟩
termination_by _pattern clauses => (clauseTreeSizeList clauses + 1, 0)
decreasing_by
  exact Prod.Lex.left _ _ (by omega)

/-- The firings of a sweep, without a fuel. -/
def sweepFiringsFinite : Expr → List (Env × Value) → List (String × String) → List Clause → Env →
    Automaton → String → List (String × List Value) → optParam Budget defaultBudget →
    UnboundedOutcome (List (String × List Value) × Automaton × Trace)
  | _pattern, [], _vars, _clauses, _env, m, _st, collected, _b => ⟨some (collected, m, []), 0⟩
  | pattern, (firingEnv, term) :: firings, vars, clauses, env, m, st, collected, b =>
      let setup := sweepFiringSetup vars firingEnv collected env
      match applyClausesFinite clauses term setup.2 m st b with
      | ⟨none, n1⟩ => ⟨none, n1 + 1⟩
      | ⟨some r, n1⟩ =>
          match sweepFiringsFinite pattern firings vars clauses env r.automaton st setup.1 b with
          | ⟨none, n2⟩ => ⟨none, max n1 n2 + 1⟩
          | ⟨some (collected2, m2, tr2), n2⟩ =>
              ⟨some (collected2, m2, [traceSweep pattern term] ++ r.trace ++ tr2), max n1 n2 + 1⟩
termination_by _pattern firings _vars clauses _env _m _st _collected _b =>
  (clauseTreeSizeList clauses, firings.length)
decreasing_by
  all_goals
    simp only [List.length_cons]
    exact Prod.Lex.right _ (by omega)

end

/-! ## The equations of the unbounded application -/

/--
The application of a list of clauses whose first clause fails.
-/
theorem applyClausesFinite_cons_none {c : Clause} {cs : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} {n : Nat}
    (h : applyClauseFinite c subject env m st b = ⟨none, n⟩) :
    applyClausesFinite (c :: cs) subject env m st b = ⟨none, n + 1⟩ := by
  simp only [applyClausesFinite.eq_2, h]

/--
The application of a list of clauses whose first clause succeeds and whose
remaining clauses fail.
-/
theorem applyClausesFinite_cons_some_none {c : Clause} {cs : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} {r1 : ClauseResult} {n1 : Nat}
    (h1 : applyClauseFinite c subject env m st b = ⟨some r1, n1⟩)
    {n2 : Nat}
    (h2 : applyClausesFinite cs subject r1.env r1.automaton st b = ⟨none, n2⟩) :
    applyClausesFinite (c :: cs) subject env m st b = ⟨none, max n1 n2 + 1⟩ := by
  simp only [applyClausesFinite.eq_2, h1, h2]

/--
The application of a list of clauses that succeeds.
-/
theorem applyClausesFinite_cons_some {c : Clause} {cs : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} {r1 : ClauseResult} {n1 : Nat}
    (h1 : applyClauseFinite c subject env m st b = ⟨some r1, n1⟩)
    {r2 : ClauseResult} {n2 : Nat}
    (h2 : applyClausesFinite cs subject r1.env r1.automaton st b = ⟨some r2, n2⟩) :
    applyClausesFinite (c :: cs) subject env m st b =
      ⟨some ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩, max n1 n2 + 1⟩ := by
  simp only [applyClausesFinite.eq_2, h1, h2]

/-- The application of a clause that is a sweep. -/
theorem applyClauseFinite_sweep {left : Expr} {clauses : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} {res : Option ClauseResult} {n : Nat}
    (h : applySweepFinite left clauses env m st b = ⟨res, n⟩) :
    applyClauseFinite (Clause.mk left (ClauseRight.sweep clauses)) subject env m st b = ⟨res, n + 1⟩ := by
  simp only [applyClauseFinite.eq_1, h]

/-- The application of a clause whose action is a removal, when the removal fails. -/
theorem applyClauseFinite_wildcard_none {left : Expr} {subject : Value} {env : Env} {m : Automaton}
    {st : String} {b : Budget} (h : applyRemoval left subject env m st b = none) :
    applyClauseFinite (Clause.mk left ClauseRight.wildcard) subject env m st b = ⟨none, 0⟩ := by
  simp only [applyClauseFinite.eq_2, h]

/-- The application of a clause whose action is a removal, when the removal succeeds. -/
theorem applyClauseFinite_wildcard_some {left : Expr} {subject : Value} {env : Env} {m : Automaton}
    {st : String} {b : Budget} {r : ClauseResult}
    (h : applyRemoval left subject env m st b = some r) :
    applyClauseFinite (Clause.mk left ClauseRight.wildcard) subject env m st b = ⟨some r, 0⟩ := by
  simp only [applyClauseFinite.eq_2, h]

/-- The application of a clause whose action is an insertion, when the insertion fails. -/
theorem applyClauseFinite_rhs_none {left expr : Expr} {subject : Value} {env : Env} {m : Automaton}
    {st : String} {b : Budget} (h : applyInsertion expr left subject env m st b = none) :
    applyClauseFinite (Clause.mk left (ClauseRight.rhs expr)) subject env m st b = ⟨none, 0⟩ := by
  simp only [applyClauseFinite.eq_3, h]

/-- The application of a clause whose action is an insertion, when the insertion succeeds. -/
theorem applyClauseFinite_rhs_some {left expr : Expr} {subject : Value} {env : Env} {m : Automaton}
    {st : String} {b : Budget} {r : ClauseResult}
    (h : applyInsertion expr left subject env m st b = some r) :
    applyClauseFinite (Clause.mk left (ClauseRight.rhs expr)) subject env m st b = ⟨some r, 0⟩ := by
  simp only [applyClauseFinite.eq_3, h]

/-- The application of a clause that is a block, when the pattern does not match. -/
theorem applyClauseFinite_block_none {left : Expr} {clauses : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} (h : matchTerm left subject env = none) :
    applyClauseFinite (Clause.mk left (ClauseRight.block clauses)) subject env m st b =
      ⟨some ⟨env, m, []⟩, 0⟩ := by
  simp only [applyClauseFinite.eq_4, h]

/-- The application of a clause that is a block, when the clauses of the block fail. -/
theorem applyClauseFinite_block_none2 {left : Expr} {clauses : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} {env2 : Env} {n : Nat}
    (h1 : matchTerm left subject env = some env2)
    (h2 : applyClausesFinite clauses subject env2 m st b = ⟨none, n⟩) :
    applyClauseFinite (Clause.mk left (ClauseRight.block clauses)) subject env m st b = ⟨none, n + 1⟩ := by
  simp only [applyClauseFinite.eq_4, h1, h2]

/-- The application of a clause that is a block, when the clauses of the block succeed. -/
theorem applyClauseFinite_block_some {left : Expr} {clauses : List Clause} {subject : Value} {env : Env}
    {m : Automaton} {st : String} {b : Budget} {env2 : Env} {r : ClauseResult} {n : Nat}
    (h1 : matchTerm left subject env = some env2)
    (h2 : applyClausesFinite clauses subject env2 m st b = ⟨some r, n⟩) :
    applyClauseFinite (Clause.mk left (ClauseRight.block clauses)) subject env m st b =
      ⟨some ⟨r.env, r.automaton, r.trace⟩, n + 1⟩ := by
  simp only [applyClauseFinite.eq_4, h1, h2]

/-- The application of a sweep whose firings fail. -/
theorem applySweepFinite_none {pattern : Expr} {clauses : List Clause} {env : Env} {m : Automaton}
    {st : String} {b : Budget} {n : Nat}
    (h : sweepFiringsFinite pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
      (sweepSetup pattern env m).2.2 b = ⟨none, n⟩) :
    applySweepFinite pattern clauses env m st b = ⟨none, n + 1⟩ := by
  simp only [applySweepFinite.eq_1, h]

/-- The application of a sweep whose firings succeed. -/
theorem applySweepFinite_some {pattern : Expr} {clauses : List Clause} {env : Env} {m : Automaton}
    {st : String} {b : Budget} {collected : List (String × List Value)} {m1 : Automaton} {tr : Trace} {n : Nat}
    (h : sweepFiringsFinite pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
      (sweepSetup pattern env m).2.2 b = ⟨some (collected, m1, tr), n⟩) :
    applySweepFinite pattern clauses env m st b =
      ⟨some ⟨env.merge (Env.ofBindings (collected.map fun p => (p.fst, Value.set p.snd))), m1, tr⟩, n + 1⟩ := by
  simp only [applySweepFinite.eq_1, h]

/-- The firings of a sweep, when the sweep has no firing. -/
theorem sweepFiringsFinite_cons_nil {pattern : Expr} {vars : List (String × String)} {clauses : List Clause}
    {env : Env} {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget} :
    sweepFiringsFinite pattern [] vars clauses env m st collected b = ⟨some (collected, m, []), 0⟩ := by
  simp only [sweepFiringsFinite.eq_1]

/-- The firings of a sweep, when the clauses of the firing fail. -/
theorem sweepFiringsFinite_cons_none {pattern : Expr} {firingEnv : Env} {term : Value}
    {firings : List (Env × Value)} {vars : List (String × String)} {clauses : List Clause} {env : Env}
    {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget} {n : Nat}
    (h : applyClausesFinite clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b = ⟨none, n⟩) :
    sweepFiringsFinite pattern ((firingEnv, term) :: firings) vars clauses env m st collected b =
      ⟨none, n + 1⟩ := by
  simp only [sweepFiringsFinite.eq_2, h]

/-- The firings of a sweep, when the clauses of the firing succeed and the next firing fails. -/
theorem sweepFiringsFinite_cons_some_none {pattern : Expr} {firingEnv : Env} {term : Value}
    {firings : List (Env × Value)} {vars : List (String × String)} {clauses : List Clause} {env : Env}
    {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget}
    {r : ClauseResult} {n1 : Nat}
    (h1 : applyClausesFinite clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b = ⟨some r, n1⟩)
    {n2 : Nat}
    (h2 : sweepFiringsFinite pattern firings vars clauses env r.automaton st
      (sweepFiringSetup vars firingEnv collected env).1 b = ⟨none, n2⟩) :
    sweepFiringsFinite pattern ((firingEnv, term) :: firings) vars clauses env m st collected b =
      ⟨none, max n1 n2 + 1⟩ := by
  simp only [sweepFiringsFinite.eq_2, h1, h2]

/-- The firings of a sweep, when the clauses of the firing and the next firing succeed. -/
theorem sweepFiringsFinite_cons_some {pattern : Expr} {firingEnv : Env} {term : Value}
    {firings : List (Env × Value)} {vars : List (String × String)} {clauses : List Clause} {env : Env}
    {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget}
    {r : ClauseResult} {n1 : Nat}
    (h1 : applyClausesFinite clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b = ⟨some r, n1⟩)
    {collected2 : List (String × List Value)} {m2 : Automaton} {tr2 : Trace} {n2 : Nat}
    (h2 : sweepFiringsFinite pattern firings vars clauses env r.automaton st
      (sweepFiringSetup vars firingEnv collected env).1 b = ⟨some (collected2, m2, tr2), n2⟩) :
    sweepFiringsFinite pattern ((firingEnv, term) :: firings) vars clauses env m st collected b =
      ⟨some (collected2, m2, [traceSweep pattern term] ++ r.trace ++ tr2), max n1 n2 + 1⟩ := by
  simp only [sweepFiringsFinite.eq_2, h1, h2]

/-- The bounded application of a sweep, in terms of the firings of the sweep. -/
theorem applySweep_eq {n : Nat} {pattern : Expr} {clauses : List Clause} {env : Env} {m : Automaton}
    {st : String} {b : Budget} :
    applySweep (n+1) pattern clauses env m st b =
      match sweepFirings n pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
          (sweepSetup pattern env m).2.2 b with
      | none => none
      | some (collected, m1, tr) =>
          some ⟨env.merge (Env.ofBindings (collected.map fun p => (p.fst, Value.set p.snd))), m1, tr⟩ := by
  rfl

/-- The bounded firings of a sweep, when the sweep has no firing. -/
theorem sweepFirings_eq_nil {n : Nat} {pattern : Expr} {vars : List (String × String)} {clauses : List Clause}
    {env : Env} {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget} :
    sweepFirings (n+1) pattern [] vars clauses env m st collected b = some (collected, m, []) := by
  rfl

/-- The bounded firings of a sweep, in terms of the clauses of the firing and of the next firing. -/
theorem sweepFirings_eq_cons {n : Nat} {pattern : Expr} {firingEnv : Env} {term : Value}
    {firings : List (Env × Value)} {vars : List (String × String)} {clauses : List Clause} {env : Env}
    {m : Automaton} {st : String} {collected : List (String × List Value)} {b : Budget} :
    sweepFirings (n+1) pattern ((firingEnv, term) :: firings) vars clauses env m st collected b =
      match applyClauses n clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b with
      | none => none
      | some r1 =>
        match sweepFirings n pattern firings vars clauses env r1.automaton st
            (sweepFiringSetup vars firingEnv collected env).1 b with
        | none => none
        | some (collected2, m2, tr2) => some (collected2, m2, [traceSweep pattern term] ++ r1.trace ++ tr2) := by
  rfl

/-! ## The correspondence between the bounded and the unbounded rewriting -/

/--
The correspondence between the bounded and the unbounded rewriting, in its four
halves: the application of a list of clauses, the application of one clause,
the application of a sweep, and the firings of a sweep.

The application with a fuel of `f` succeeds if and only if the unbounded
application succeeds, and the fuel is large enough for it: the two give the
same result, and the fuel `f` is greater than the fuel that the unbounded
application needs.
-/
def FuelCorrespondence (f : Nat) : Prop :=
  (∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (b : Budget) (r : ClauseResult),
      applyClauses f clauses subject env m st b = some r ↔
        (applyClausesFinite clauses subject env m st b).result = some r ∧
        (applyClausesFinite clauses subject env m st b).need < f) ∧
  (∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
      (b : Budget) (r : ClauseResult),
      applyClause f clause subject env m st b = some r ↔
        (applyClauseFinite clause subject env m st b).result = some r ∧
        (applyClauseFinite clause subject env m st b).need < f) ∧
  (∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (b : Budget) (r : ClauseResult),
      applySweep f pattern clauses env m st b = some r ↔
        (applySweepFinite pattern clauses env m st b).result = some r ∧
        (applySweepFinite pattern clauses env m st b).need < f) ∧
  (∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value)) (b : Budget)
      (r : List (String × List Value) × Automaton × Trace),
      sweepFirings f pattern firings vars clauses env m st collected b = some r ↔
        (sweepFiringsFinite pattern firings vars clauses env m st collected b).result = some r ∧
        (sweepFiringsFinite pattern firings vars clauses env m st collected b).need < f)

/--
The bounded rewriting agrees with the unbounded rewriting.

The proof is an induction on the fuel, with a strong induction, and it is
mutual: the application of the clauses of a rule may apply a sweep, a sweep
runs the clauses of its body, and a block of clauses runs clauses.
-/
theorem fuel_correspondence : ∀ f, FuelCorrespondence f := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind f ih =>
    rcases f with (_ | nf)
    · -- the fuel is exhausted
      constructor
      · intro clauses subject env m st b r
        constructor
        · intro h
          simp only [applyClauses] at h
          exact absurd h (by simp)
        · intro h
          omega
      constructor
      · intro clause subject env m st b r
        constructor
        · intro h
          simp only [applyClause] at h
          exact absurd h (by simp)
        · intro h
          omega
      constructor
      · intro pattern clauses env m st b r
        constructor
        · intro h
          simp only [applySweep] at h
          exact absurd h (by simp)
        · intro h
          omega
      · intro pattern firings vars clauses env m st collected b r
        constructor
        · intro h
          simp only [sweepFirings] at h
          exact absurd h (by simp)
        · intro h
          omega
    · -- the fuel is one unit more than the fuel of the children
      constructor
      · -- the application of a list of clauses
        intro clauses subject env m st b r
        constructor
        · intro h
          cases clauses with
          | nil =>
              simp only [applyClauses] at h
              have hr : r = ⟨env, m, []⟩ := Option.some.inj h.symm
              subst hr
              rw [applyClausesFinite.eq_1]
              constructor
              · rfl
              · show (0 : Nat) < nf + 1
                omega
          | cons c cs =>
              simp only [applyClauses] at h
              cases h1 : applyClause nf c subject env m st b with
              | none =>
                  simp only [h1] at h
                  exact absurd h (by simp)
              | some rb1 =>
                  cases h2 : applyClauses nf cs subject rb1.env rb1.automaton st b with
                  | none =>
                      simp only [h1, h2] at h
                      exact absurd h (by simp)
                  | some rb2 =>
                      simp only [h1, h2] at h
                      have hr : r = ⟨rb2.env, rb2.automaton, rb1.trace ++ rb2.trace⟩ :=
                        Option.some.inj h.symm
                      subst hr
                      have hc := (ih nf (by omega)).2.1 c subject env m st b rb1
                      have ht := (ih nf (by omega)).1 cs subject rb1.env rb1.automaton st b rb2
                      have hcv := hc.mp h1
                      have htv := ht.mp h2
                      cases hfc : applyClauseFinite c subject env m st b with
                      | mk res1 k1 =>
                          cases res1 with
                          | none =>
                              have hres1 : (applyClauseFinite c subject env m st b).result = none := by
                                rw [hfc]
                              rw [hres1] at hcv
                              exact absurd hcv.1 (by simp)
                          | some ru1 =>
                              have hres1 : (applyClauseFinite c subject env m st b).result = some ru1 := by
                                rw [hfc]
                              have hru : rb1 = ru1 := Option.some.inj (hcv.1.symm.trans hres1)
                              subst ru1
                              have hk1 : k1 < nf := by
                                have hh := hcv.2
                                rw [hfc] at hh
                                simpa using hh
                              cases hft : applyClausesFinite cs subject rb1.env rb1.automaton st b with
                              | mk res2 k2 =>
                                  cases res2 with
                                  | none =>
                                      have hres2 : (applyClausesFinite cs subject rb1.env rb1.automaton st b).result =
                                          none := by
                                        rw [hft]
                                      rw [hres2] at htv
                                      exact absurd htv.1 (by simp)
                                  | some ru2 =>
                                      have hres2 : (applyClausesFinite cs subject rb1.env rb1.automaton st b).result =
                                          some ru2 := by
                                        rw [hft]
                                      have hru2 : rb2 = ru2 := Option.some.inj (htv.1.symm.trans hres2)
                                      subst ru2
                                      have hk2 : k2 < nf := by
                                        have hh := htv.2
                                        rw [hft] at hh
                                        simpa using hh
                                      rw [applyClausesFinite_cons_some hfc hft]
                                      constructor
                                      · rfl
                                      · show max k1 k2 + 1 < nf + 1
                                        omega
        · intro h
          cases clauses with
          | nil =>
              rw [applyClausesFinite.eq_1] at h
              have hr : r = ⟨env, m, []⟩ := (Option.some.inj h.1).symm
              subst hr
              simp [applyClauses]
          | cons c cs =>
              cases hfc : applyClauseFinite c subject env m st b with
              | mk res1 k1 =>
                  cases res1 with
                  | none =>
                      rw [applyClausesFinite_cons_none hfc] at h
                      exact absurd h.1 (by simp)
                  | some ru1 =>
                      cases hft : applyClausesFinite cs subject ru1.env ru1.automaton st b with
                      | mk res2 k2 =>
                          cases res2 with
                          | none =>
                              rw [applyClausesFinite_cons_some_none hfc hft] at h
                              exact absurd h.1 (by simp)
                          | some ru2 =>
                              rw [applyClausesFinite_cons_some hfc hft] at h
                              have hr : r = ⟨ru2.env, ru2.automaton, ru1.trace ++ ru2.trace⟩ :=
                                (Option.some.inj h.1).symm
                              subst r
                              have hneed : max k1 k2 + 1 < nf + 1 := by simpa using h.2
                              have hk1 : k1 < nf := by omega
                              have hk2 : k2 < nf := by omega
                              have hc := (ih nf (by omega)).2.1 c subject env m st b ru1
                              have ht := (ih nf (by omega)).1 cs subject ru1.env ru1.automaton st b ru2
                              have hres1 : (applyClauseFinite c subject env m st b).result = some ru1 := by
                                rw [hfc]
                              have hn1 : (applyClauseFinite c subject env m st b).need < nf := by
                                rw [hfc]; exact hk1
                              have hres2 : (applyClausesFinite cs subject ru1.env ru1.automaton st b).result =
                                  some ru2 := by
                                rw [hft]
                              have hn2 : (applyClausesFinite cs subject ru1.env ru1.automaton st b).need < nf := by
                                rw [hft]; exact hk2
                              have hcl : applyClause nf c subject env m st b = some ru1 :=
                                hc.mpr ⟨hres1, hn1⟩
                              have hct : applyClauses nf cs subject ru1.env ru1.automaton st b = some ru2 :=
                                ht.mpr ⟨hres2, hn2⟩
                              simp [applyClauses, hcl, hct]
      constructor
      · -- the application of one clause
        intro clause subject env m st b r
        constructor
        · intro h
          cases clause with
          | mk left right =>
              cases right with
              | sweep clauses =>
                  simp only [applyClause] at h
                  have hh := (ih nf (by omega)).2.2.1 left clauses env m st b r
                  have hhv := hh.mp h
                  cases hfc : applySweepFinite left clauses env m st b with
                  | mk res k =>
                      cases res with
                      | none =>
                          have hres : (applySweepFinite left clauses env m st b).result = none := by
                            rw [hfc]
                          rw [hres] at hhv
                          exact absurd hhv.1 (by simp)
                      | some ru =>
                          have hres : (applySweepFinite left clauses env m st b).result = some ru := by
                            rw [hfc]
                          have hru : r = ru := Option.some.inj (hhv.1.symm.trans hres)
                          subst ru
                          have hk : k < nf := by
                            have hh2 := hhv.2
                            rw [hfc] at hh2
                            simpa using hh2
                          rw [applyClauseFinite_sweep hfc]
                          constructor
                          · rfl
                          · show k + 1 < nf + 1
                            omega
              | wildcard =>
                  simp only [applyClause] at h
                  cases hfc : applyRemoval left subject env m st b with
                  | none =>
                      simp only [hfc] at h
                      exact absurd h (by simp)
                  | some ru =>
                      simp only [hfc] at h
                      have hr : r = ru := Option.some.inj h.symm
                      subst ru
                      rw [applyClauseFinite_wildcard_some hfc]
                      constructor
                      · rfl
                      · show (0 : Nat) < nf + 1
                        omega
              | rhs expr =>
                  simp only [applyClause] at h
                  cases hfc : applyInsertion expr left subject env m st b with
                  | none =>
                      simp only [hfc] at h
                      exact absurd h (by simp)
                  | some ru =>
                      simp only [hfc] at h
                      have hr : r = ru := Option.some.inj h.symm
                      subst ru
                      rw [applyClauseFinite_rhs_some hfc]
                      constructor
                      · rfl
                      · show (0 : Nat) < nf + 1
                        omega
              | block clauses =>
                  simp only [applyClause] at h
                  cases hm : matchTerm left subject env with
                  | none =>
                      simp only [hm] at h
                      have hr : r = ⟨env, m, []⟩ := Option.some.inj h.symm
                      subst r
                      rw [applyClauseFinite_block_none hm]
                      constructor
                      · rfl
                      · show (0 : Nat) < nf + 1
                        omega
                  | some env2 =>
                      cases h2 : applyClauses nf clauses subject env2 m st b with
                      | none =>
                          simp only [hm, h2] at h
                          exact absurd h (by simp)
                      | some rb2 =>
                          simp only [hm, h2] at h
                          have hr : r = ⟨rb2.env, rb2.automaton, rb2.trace⟩ := Option.some.inj h.symm
                          subst r
                          have hh := (ih nf (by omega)).1 clauses subject env2 m st b rb2
                          have hhv := hh.mp h2
                          cases hfc : applyClausesFinite clauses subject env2 m st b with
                          | mk res k =>
                              cases res with
                              | none =>
                                  have hres : (applyClausesFinite clauses subject env2 m st b).result = none := by
                                    rw [hfc]
                                  rw [hres] at hhv
                                  exact absurd hhv.1 (by simp)
                              | some ru2 =>
                                  have hres : (applyClausesFinite clauses subject env2 m st b).result = some ru2 := by
                                    rw [hfc]
                                  have hru : rb2 = ru2 := Option.some.inj (hhv.1.symm.trans hres)
                                  subst ru2
                                  have hk : k < nf := by
                                    have hh2 := hhv.2
                                    rw [hfc] at hh2
                                    simpa using hh2
                                  rw [applyClauseFinite_block_some hm hfc]
                                  constructor
                                  · rfl
                                  · show k + 1 < nf + 1
                                    omega
        · intro h
          cases clause with
          | mk left right =>
              cases right with
              | sweep clauses =>
                  cases hfc : applySweepFinite left clauses env m st b with
                  | mk res k =>
                      cases res with
                      | none =>
                          rw [applyClauseFinite_sweep hfc] at h
                          exact absurd h.1 (by simp)
                      | some ru =>
                          rw [applyClauseFinite_sweep hfc] at h
                          have hr : r = ru := (Option.some.inj h.1).symm
                          subst r
                          have hneed : k + 1 < nf + 1 := by simpa using h.2
                          have hk : k < nf := by omega
                          have hh := (ih nf (by omega)).2.2.1 left clauses env m st b ru
                          have hres : (applySweepFinite left clauses env m st b).result = some ru := by
                            rw [hfc]
                          have hn : (applySweepFinite left clauses env m st b).need < nf := by
                            rw [hfc]; exact hk
                          have hsw : applySweep nf left clauses env m st b = some ru := hh.mpr ⟨hres, hn⟩
                          simp [applyClause, hsw]
              | wildcard =>
                  cases hfc : applyRemoval left subject env m st b with
                  | none =>
                      rw [applyClauseFinite_wildcard_none hfc] at h
                      exact absurd h.1 (by simp)
                  | some ru =>
                      rw [applyClauseFinite_wildcard_some hfc] at h
                      have hr : r = ru := (Option.some.inj h.1).symm
                      subst r
                      simp [applyClause, hfc]
              | rhs expr =>
                  cases hfc : applyInsertion expr left subject env m st b with
                  | none =>
                      rw [applyClauseFinite_rhs_none hfc] at h
                      exact absurd h.1 (by simp)
                  | some ru =>
                      rw [applyClauseFinite_rhs_some hfc] at h
                      have hr : r = ru := (Option.some.inj h.1).symm
                      subst r
                      simp [applyClause, hfc]
              | block clauses =>
                  cases hm : matchTerm left subject env with
                  | none =>
                      rw [applyClauseFinite_block_none hm] at h
                      have hr : r = ⟨env, m, []⟩ := (Option.some.inj h.1).symm
                      subst r
                      simp [applyClause, hm]
                  | some env2 =>
                      cases hfc : applyClausesFinite clauses subject env2 m st b with
                      | mk res k =>
                          cases res with
                          | none =>
                              rw [applyClauseFinite_block_none2 hm hfc] at h
                              exact absurd h.1 (by simp)
                          | some ru2 =>
                              rw [applyClauseFinite_block_some hm hfc] at h
                              have hr : r = ⟨ru2.env, ru2.automaton, ru2.trace⟩ :=
                                (Option.some.inj h.1).symm
                              subst r
                              have hneed : k + 1 < nf + 1 := by simpa using h.2
                              have hk : k < nf := by omega
                              have hh := (ih nf (by omega)).1 clauses subject env2 m st b ru2
                              have hres : (applyClausesFinite clauses subject env2 m st b).result = some ru2 := by
                                rw [hfc]
                              have hn : (applyClausesFinite clauses subject env2 m st b).need < nf := by
                                rw [hfc]; exact hk
                              have hcl : applyClauses nf clauses subject env2 m st b = some ru2 :=
                                hh.mpr ⟨hres, hn⟩
                              simp [applyClause, hm, hcl]
      constructor
      · -- the application of a sweep
        intro pattern clauses env m st b r
        constructor
        · intro h
          rw [applySweep_eq] at h
          cases h1 : sweepFirings nf pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses env m st
            (sweepSetup pattern env m).2.2 b with
          | none =>
              simp only [h1] at h
              exact absurd h (by simp)
          | some s =>
              simp only [h1] at h
              have hr : r = ⟨env.merge (Env.ofBindings (s.1.map fun p => (p.fst, Value.set p.snd))), s.2.1, s.2.2⟩ :=
                Option.some.inj h.symm
              subst r
              have hh := (ih nf (by omega)).2.2.2 pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1
                clauses env m st (sweepSetup pattern env m).2.2 b s
              have hhv := hh.mp h1
              cases hfc : sweepFiringsFinite pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses
                env m st (sweepSetup pattern env m).2.2 b with
              | mk res k =>
                  cases res with
                  | none =>
                      have hres : (sweepFiringsFinite pattern (sweepSetup pattern env m).1
                          (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 b).result = none := by
                        rw [hfc]
                      rw [hres] at hhv
                      exact absurd hhv.1 (by simp)
                  | some ru =>
                      have hres : (sweepFiringsFinite pattern (sweepSetup pattern env m).1
                          (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 b).result =
                          some ru := by
                        rw [hfc]
                      have hru : s = ru := Option.some.inj (hhv.1.symm.trans hres)
                      subst ru
                      have hk : k < nf := by
                        have hh2 := hhv.2
                        rw [hfc] at hh2
                        simpa using hh2
                      rw [applySweepFinite_some hfc]
                      constructor
                      · rfl
                      · show k + 1 < nf + 1
                        omega
        · intro h
          cases hfc : sweepFiringsFinite pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses
            env m st (sweepSetup pattern env m).2.2 b with
          | mk res k =>
              cases res with
              | none =>
                  rw [applySweepFinite_none hfc] at h
                  exact absurd h.1 (by simp)
              | some ru =>
                  rw [applySweepFinite_some hfc] at h
                  have hr : r = ⟨env.merge (Env.ofBindings (ru.1.map fun p => (p.fst, Value.set p.snd))), ru.2.1, ru.2.2⟩ :=
                    (Option.some.inj h.1).symm
                  subst r
                  have hneed : k + 1 < nf + 1 := by simpa using h.2
                  have hk : k < nf := by omega
                  have hh := (ih nf (by omega)).2.2.2 pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1
                    clauses env m st (sweepSetup pattern env m).2.2 b ru
                  have hres : (sweepFiringsFinite pattern (sweepSetup pattern env m).1
                      (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 b).result =
                      some ru := by
                    rw [hfc]
                  have hn : (sweepFiringsFinite pattern (sweepSetup pattern env m).1
                      (sweepSetup pattern env m).2.1 clauses env m st (sweepSetup pattern env m).2.2 b).need < nf := by
                    rw [hfc]; exact hk
                  have hsf : sweepFirings nf pattern (sweepSetup pattern env m).1 (sweepSetup pattern env m).2.1 clauses
                      env m st (sweepSetup pattern env m).2.2 b = some ru := hh.mpr ⟨hres, hn⟩
                  rw [applySweep_eq]
                  simp [hsf]
      · -- the firings of a sweep
        intro pattern firings vars clauses env m st collected b r
        constructor
        · intro h
          cases firings with
          | nil =>
              rw [sweepFirings_eq_nil] at h
              have hr : r = (collected, m, []) := Option.some.inj h.symm
              subst r
              rw [sweepFiringsFinite.eq_1]
              constructor
              · rfl
              · show (0 : Nat) < nf + 1
                omega
          | cons f firings =>
              rcases f with ⟨firingEnv, term⟩
              rw [sweepFirings_eq_cons] at h
              cases h1 : applyClauses nf clauses term (sweepFiringSetup vars firingEnv collected env).2 m st b with
              | none =>
                  simp only [h1] at h
                  exact absurd h (by simp)
              | some rb1 =>
                  cases h2 : sweepFirings nf pattern firings vars clauses env rb1.automaton st
                    (sweepFiringSetup vars firingEnv collected env).1 b with
                  | none =>
                      simp only [h1, h2] at h
                      exact absurd h (by simp)
                  | some rb2 =>
                      simp only [h1, h2] at h
                      have hr : r = (rb2.1, rb2.2.1, [traceSweep pattern term] ++ rb1.trace ++ rb2.2.2) :=
                        Option.some.inj h.symm
                      subst r
                      have hac := (ih nf (by omega)).1 clauses term
                        (sweepFiringSetup vars firingEnv collected env).2 m st b rb1
                      have hsf := (ih nf (by omega)).2.2.2 pattern firings vars clauses env rb1.automaton st
                        (sweepFiringSetup vars firingEnv collected env).1 b rb2
                      have hacv := hac.mp h1
                      have hsfv := hsf.mp h2
                      cases hfc : applyClausesFinite clauses term
                        (sweepFiringSetup vars firingEnv collected env).2 m st b with
                      | mk cres k1 =>
                          cases cres with
                          | none =>
                              have hres : (applyClausesFinite clauses term
                                  (sweepFiringSetup vars firingEnv collected env).2 m st b).result = none := by
                                rw [hfc]
                              rw [hres] at hacv
                              exact absurd hacv.1 (by simp)
                          | some ru1 =>
                              have hres : (applyClausesFinite clauses term
                                  (sweepFiringSetup vars firingEnv collected env).2 m st b).result = some ru1 := by
                                rw [hfc]
                              have hru : rb1 = ru1 := Option.some.inj (hacv.1.symm.trans hres)
                              subst ru1
                              have hk1 : k1 < nf := by
                                have hh := hacv.2
                                rw [hfc] at hh
                                simpa using hh
                              cases hft : sweepFiringsFinite pattern firings vars clauses env rb1.automaton st
                                (sweepFiringSetup vars firingEnv collected env).1 b with
                              | mk sres k2 =>
                                  cases sres with
                                  | none =>
                                      have hres2 : (sweepFiringsFinite pattern firings vars clauses env rb1.automaton st
                                          (sweepFiringSetup vars firingEnv collected env).1 b).result = none := by
                                        rw [hft]
                                      rw [hres2] at hsfv
                                      exact absurd hsfv.1 (by simp)
                                  | some ru2 =>
                                      have hres2 : (sweepFiringsFinite pattern firings vars clauses env rb1.automaton st
                                          (sweepFiringSetup vars firingEnv collected env).1 b).result = some ru2 := by
                                        rw [hft]
                                      have hru2 : rb2 = ru2 := Option.some.inj (hsfv.1.symm.trans hres2)
                                      subst ru2
                                      have hk2 : k2 < nf := by
                                        have hh := hsfv.2
                                        rw [hft] at hh
                                        simpa using hh
                                      rw [sweepFiringsFinite_cons_some hfc hft]
                                      constructor
                                      · rfl
                                      · show max k1 k2 + 1 < nf + 1
                                        omega
        · intro h
          cases firings with
          | nil =>
              rw [sweepFiringsFinite.eq_1] at h
              have hr : r = (collected, m, []) := (Option.some.inj h.1).symm
              subst r
              simp [sweepFirings_eq_nil]
          | cons f firings =>
              rcases f with ⟨firingEnv, term⟩
              cases hfc : applyClausesFinite clauses term
                (sweepFiringSetup vars firingEnv collected env).2 m st b with
              | mk cres k1 =>
                  cases cres with
                  | none =>
                      rw [sweepFiringsFinite_cons_none hfc] at h
                      exact absurd h.1 (by simp)
                  | some ru1 =>
                      cases hft : sweepFiringsFinite pattern firings vars clauses env ru1.automaton st
                        (sweepFiringSetup vars firingEnv collected env).1 b with
                      | mk sres k2 =>
                          cases sres with
                          | none =>
                              rw [sweepFiringsFinite_cons_some_none hfc hft] at h
                              exact absurd h.1 (by simp)
                          | some ru2 =>
                              rw [sweepFiringsFinite_cons_some hfc hft] at h
                              have hr : r = (ru2.1, ru2.2.1, [traceSweep pattern term] ++ ru1.trace ++ ru2.2.2) :=
                                (Option.some.inj h.1).symm
                              subst r
                              have hneed : max k1 k2 + 1 < nf + 1 := by simpa using h.2
                              have hk1 : k1 < nf := by omega
                              have hk2 : k2 < nf := by omega
                              have hac := (ih nf (by omega)).1 clauses term
                                (sweepFiringSetup vars firingEnv collected env).2 m st b ru1
                              have hsf := (ih nf (by omega)).2.2.2 pattern firings vars clauses env ru1.automaton st
                                (sweepFiringSetup vars firingEnv collected env).1 b ru2
                              have hres1 : (applyClausesFinite clauses term
                                  (sweepFiringSetup vars firingEnv collected env).2 m st b).result = some ru1 := by
                                rw [hfc]
                              have hn1 : (applyClausesFinite clauses term
                                  (sweepFiringSetup vars firingEnv collected env).2 m st b).need < nf := by
                                rw [hfc]; exact hk1
                              have hres2 : (sweepFiringsFinite pattern firings vars clauses env ru1.automaton st
                                  (sweepFiringSetup vars firingEnv collected env).1 b).result = some ru2 := by
                                rw [hft]
                              have hn2 : (sweepFiringsFinite pattern firings vars clauses env ru1.automaton st
                                  (sweepFiringSetup vars firingEnv collected env).1 b).need < nf := by
                                rw [hft]; exact hk2
                              have hcl : applyClauses nf clauses term
                                (sweepFiringSetup vars firingEnv collected env).2 m st b = some ru1 :=
                                hac.mpr ⟨hres1, hn1⟩
                              have hsf' : sweepFirings nf pattern firings vars clauses env ru1.automaton st
                                (sweepFiringSetup vars firingEnv collected env).1 b = some ru2 :=
                                hsf.mpr ⟨hres2, hn2⟩
                              rw [sweepFirings_eq_cons]
                              simp [hcl, hsf']

/-! ## The rewriting is always finite -/

/--
The application of a list of clauses is always finite.

The bounded application reaches the result of the unbounded application after
a finite number of fuel units, and it stays there: the fuel of the rewriting
is an artefact of the formalisation, and the rewriting of a step always ends.
-/
theorem applyClauses_finite (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton)
    (st : String) (b : Budget) :
    ∃ f, ∀ f' ≥ f, applyClauses f' clauses subject env m st b =
      (applyClausesFinite clauses subject env m st b).result := by
  generalize hout : applyClausesFinite clauses subject env m st b = out
  cases out with
  | mk res need =>
      cases res with
      | none =>
          refine ⟨0, ?_⟩
          intro f' hf'
          cases h : applyClauses f' clauses subject env m st b with
          | none => rfl
          | some r =>
              have hh := (fuel_correspondence f').1 clauses subject env m st b r
              rw [h] at hh
              rw [hout] at hh
              exact absurd hh.1 (by simp)
      | some r =>
          refine ⟨need + 1, ?_⟩
          intro f' hf'
          have hh := (fuel_correspondence f').1 clauses subject env m st b r
          have hres : (applyClausesFinite clauses subject env m st b).result = some r := by
            rw [hout]
          have hneed : (applyClausesFinite clauses subject env m st b).need < f' := by
            rw [hout]
            show need < f'
            omega
          have hok : applyClauses f' clauses subject env m st b = some r := hh.mpr ⟨hres, hneed⟩
          exact hok

/--
The application of one clause is always finite.

The bounded application reaches the result of the unbounded application after
a finite number of fuel units, and it stays there.
-/
theorem applyClause_finite (clause : Clause) (subject : Value) (env : Env) (m : Automaton)
    (st : String) (b : Budget) :
    ∃ f, ∀ f' ≥ f, applyClause f' clause subject env m st b =
      (applyClauseFinite clause subject env m st b).result := by
  generalize hout : applyClauseFinite clause subject env m st b = out
  cases out with
  | mk res need =>
      cases res with
      | none =>
          refine ⟨0, ?_⟩
          intro f' hf'
          cases h : applyClause f' clause subject env m st b with
          | none => rfl
          | some r =>
              have hh := (fuel_correspondence f').2.1 clause subject env m st b r
              rw [h] at hh
              rw [hout] at hh
              exact absurd hh.1 (by simp)
      | some r =>
          refine ⟨need + 1, ?_⟩
          intro f' hf'
          have hh := (fuel_correspondence f').2.1 clause subject env m st b r
          have hres : (applyClauseFinite clause subject env m st b).result = some r := by
            rw [hout]
          have hneed : (applyClauseFinite clause subject env m st b).need < f' := by
            rw [hout]
            show need < f'
            omega
          have hok : applyClause f' clause subject env m st b = some r := hh.mpr ⟨hres, hneed⟩
          exact hok

/--
The application of a sweep is always finite.

The bounded application reaches the result of the unbounded application after
a finite number of fuel units, and it stays there.
-/
theorem applySweep_finite (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton)
    (st : String) (b : Budget) :
    ∃ f, ∀ f' ≥ f, applySweep f' pattern clauses env m st b =
      (applySweepFinite pattern clauses env m st b).result := by
  generalize hout : applySweepFinite pattern clauses env m st b = out
  cases out with
  | mk res need =>
      cases res with
      | none =>
          refine ⟨0, ?_⟩
          intro f' hf'
          cases h : applySweep f' pattern clauses env m st b with
          | none => rfl
          | some r =>
              have hh := (fuel_correspondence f').2.2.1 pattern clauses env m st b r
              rw [h] at hh
              rw [hout] at hh
              exact absurd hh.1 (by simp)
      | some r =>
          refine ⟨need + 1, ?_⟩
          intro f' hf'
          have hh := (fuel_correspondence f').2.2.1 pattern clauses env m st b r
          have hres : (applySweepFinite pattern clauses env m st b).result = some r := by
            rw [hout]
          have hneed : (applySweepFinite pattern clauses env m st b).need < f' := by
            rw [hout]
            show need < f'
            omega
          have hok : applySweep f' pattern clauses env m st b = some r := hh.mpr ⟨hres, hneed⟩
          exact hok

/--
The firings of a sweep are always finite.

The bounded application reaches the result of the unbounded application after
a finite number of fuel units, and it stays there.
-/
theorem sweepFirings_finite (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
    (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
    (collected : List (String × List Value)) (b : Budget) :
    ∃ f, ∀ f' ≥ f, sweepFirings f' pattern firings vars clauses env m st collected b =
      (sweepFiringsFinite pattern firings vars clauses env m st collected b).result := by
  generalize hout : sweepFiringsFinite pattern firings vars clauses env m st collected b = out
  cases out with
  | mk res need =>
      cases res with
      | none =>
          refine ⟨0, ?_⟩
          intro f' hf'
          cases h : sweepFirings f' pattern firings vars clauses env m st collected b with
          | none => rfl
          | some r =>
              have hh := (fuel_correspondence f').2.2.2 pattern firings vars clauses env m st collected b r
              rw [h] at hh
              rw [hout] at hh
              exact absurd hh.1 (by simp)
      | some r =>
          refine ⟨need + 1, ?_⟩
          intro f' hf'
          have hh := (fuel_correspondence f').2.2.2 pattern firings vars clauses env m st collected b r
          have hres : (sweepFiringsFinite pattern firings vars clauses env m st collected b).result = some r := by
            rw [hout]
          have hneed : (sweepFiringsFinite pattern firings vars clauses env m st collected b).need < f' := by
            rw [hout]
            show need < f'
            omega
          have hok : sweepFirings f' pattern firings vars clauses env m st collected b = some r :=
            hh.mpr ⟨hres, hneed⟩
          exact hok

/--
The rewriting of a rule is always finite.

The clauses of a rule are applied with a fuel, and the fuel is an artefact of
the formalisation: the application of the clauses of the rule reaches the
result of the unbounded application after a finite number of fuel units, and
it stays there.  This is the theorem that makes the rewriting of a step finite.
-/
theorem rule_clauses_finite (rule : Rule) (subject : Value) (env : Env) (m : Automaton)
    (st : String) (b : Budget) :
    ∃ f, ∀ f' ≥ f, applyClauses f' rule.clauses subject env m st b =
      (applyClausesFinite rule.clauses subject env m st b).result :=
  applyClauses_finite rule.clauses subject env m st b

end

end Quiver
