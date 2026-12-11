/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax

/-!
# The budget of a run

The interpreter of the reference implementation has no budget: every run of a
program terminates, and the cost of the run is bounded by the size of the
program.  The formalisation is a *bounded* model: the evaluator of a term, the
application of the clauses of the rules, and the run itself carry a budget,
and a run whose budget runs out stops.

The budget is an artefact of the model, and not a property of the language,
and this module makes it explicit: the three budgets of a run are the fields
of the record `Budget`, and every function of the semantics that spends a
budget takes the record and spends the field it needs.

The record is a *parameter* of the semantics, and not a constant of it: the
theorems of the formalisation hold for every budget, and the bounds the
theorems ask for are bounds *relative to the budget*.  The default budget is
the one the distribution uses, and it is large enough for every program of the
distribution.
-/

namespace Quiver

@[expose] public section

/-- The default fuel of an evaluation: the number of evaluation steps a term
may take. -/
def defaultEvalFuel : Nat := 10000

/-- The default fuel of a clause application, in clauses and firings. -/
def defaultRewriteFuel : Nat := 10000

/--
The budget of a run: the fuel of the evaluation of a term, the fuel of the
application of the clauses of the rules, and the number of transitions the
run may follow.
-/
structure Budget where
  /-- The fuel of the evaluation of a term: the number of evaluation steps it
  may take. -/
  evalFuel : Nat := defaultEvalFuel
  /-- The fuel of the application of the clauses of the rules: the number of
  clauses and firings it may spend. -/
  rewriteFuel : Nat := defaultRewriteFuel
  /-- The number of transitions the run may follow. -/
  maxSteps : Nat := defaultMaxSteps
  deriving Repr, DecidableEq

/-- The default budget of a run: the budget the distribution uses. -/
def defaultBudget : Budget := { }

/--
The budget of a run with another number of steps: the budget `b` with the
number of transitions of the run replaced by `F`.
-/
def Budget.withMaxSteps (b : Budget) (F : Nat) : Budget :=
  { b with maxSteps := F }

end

end Quiver
