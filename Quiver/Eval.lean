/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Render
public import Quiver.Budget

/-!
# The evaluation of the terms of Quiver

This module gives the evaluator of the language reference: the fourteen
primitive calls, the arithmetic, the closures, and the truth value of the
guard.

The evaluator returns the value of the expression *and* the automaton after
the evaluation, because the generator of fresh states grows the automaton as
it evaluates.  A failed evaluation — a type error in the reference
implementation — yields nothing.

The evaluator also returns the trace of the evaluation, because `emit`
prints the value it evaluates.

## The budget of an evaluation

The evaluator is not structurally recursive: the application of a closure
evaluates the body of the closure, and that body is an arbitrary expression,
unrelated to the expression that applies it.  The evaluator therefore carries
a budget, and every recursive evaluation consumes one unit of it.

The reference implementation has no such budget — the evaluation of a term
always terminates — but the budget is a harmless restriction: it is large
enough for every program of the distribution, and the interpreter of
`Quiver.Recognize` charges it against the fuel of the run.
-/

namespace Quiver

@[expose] public section

/-- The result of an evaluation: a value, the automaton after it, and the
trace of the evaluation. -/
abbrev EvalResult := Option (Value × Automaton × Trace)

/-- The integer a value denotes, when it is an integer. -/
def Value.asInt : Value → Option Int
  | .int n => some n
  | _ => none

/-- The elements of the set a value denotes, when it is a set. -/
def Value.asSet : Value → Option (List Value)
  | .set items => some items
  | _ => none

/-- The name of the symbol a value denotes, when it denotes one. -/
def Value.symbolName : Value → Option String
  | .symbol l => some l.text
  | _ => none

/-- Removes the repetitions of a list of values, keeping the first
occurrence of each one. -/
def dedup : List Value → List Value
  | [] => []
  | v :: vs => if memValue v vs then dedup vs else v :: dedup vs

mutual

/--
Evaluates an expression in an environment.

Arithmetic and variable references are resolved here; the adaptive primitives
consult the automaton that is being rewritten.  The first argument is the
budget of the evaluation.
-/
def evalExpr : Nat → Expr → Env → String → Automaton → EvalResult
  | 0, _, _, _, _ => none
  | _+1, .sym name, env, _, m => do
      let v ← match env.lookup name with
        | some v => some v
        | none => some (.symbolOf name)
      some (v, m, [])
  | _+1, .epsilon, _, _, m => some (.symbol (.internal), m, [])
  | n+1, .pair l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      some (Value.pair vl vr, m2, tr1 ++ tr2)
  | n+1, .seq items, env, st, m => do
      let (vs, m1, tr) ← evalSeqItems n items env st m
      some (Value.seq vs, m1, tr)
  | n+1, .arrow l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      some (Value.pair vl vr, m2, tr1 ++ tr2)
  | n+1, .plus l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      let n1 ← vl.asInt
      let n2 ← vr.asInt
      some (.int (n1 + n2), m2, tr1 ++ tr2)
  | n+1, .minus l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      let n1 ← vl.asInt
      let n2 ← vr.asInt
      some (.int (n1 - n2), m2, tr1 ++ tr2)
  | _+1, .int k, _, _, m => some (.int k, m, [])
  | _+1, .bool c, _, _, m => some (.bool c, m, [])
  | _+1, .lam params body, env, _, m => some (.func params body env, m, [])
  | n+1, .app fn arg, env, st, m => do
      let (vf, m1, _) ← evalExpr n fn env st m
      let (va, m2, _) ← evalExpr n arg env st m1
      match vf with
      | .func params body cenv =>
          let callEnv := cenv.merge (Env.ofBindings (params.zip [va]))
          evalExpr n body callEnv st m2
      | _ => none
  | n+1, .emit e, env, st, m => do
      let (v, m1, tr) ← evalExpr n e env st m
      some (v, m1, tr ++ [traceEmit v])
  | _+1, .wildcard, _, _, m => some ((.symbolOf "_"), m, [])
  | _+1, .bind _ _, _, _, _ => none
  | _+1, .stateRef, _, st, m => some (.symbolOf st, m, [])
  | n+1, .transitionsFrom s, env, st, m => do
      let (v, m1, tr) ← evalExpr n s env st m
      let name ← v.symbolName
      some (Value.seq (transitionsFromValue m1 name), m1, tr)
  | n+1, .targetsFrom s, env, st, m => do
      let (v, m1, tr) ← evalExpr n s env st m
      let name ← v.symbolName
      some (Value.seq (targetsFromValue m1 name), m1, tr)
  | n+1, .symbolsFrom s, env, st, m => do
      let (v, m1, tr) ← evalExpr n s env st m
      let name ← v.symbolName
      some (Value.seq (symbolsFromValue m1 name), m1, tr)
  | n+1, .isEmpty e, env, st, m => do
      let (v, m1, tr) ← evalExpr n e env st m
      let empty ← match v with
        | .seq items => some items.isEmpty
        | .set items => some items.isEmpty
        | _ => none
      some (.bool empty, m1, tr)
  | n+1, .size e, env, st, m => do
      let (v, m1, tr) ← evalExpr n e env st m
      let count ← match v with
        | .seq items => some items.length
        | .set items => some items.length
        | _ => none
      some (.int (Int.ofNat count), m1, tr)
  | n+1, .setOf e, env, st, m => do
      let (v, m1, tr) ← evalExpr n e env st m
      match v with
      | .set items => some (Value.set items, m1, tr)
      | .seq items => some (Value.set (dedup items), m1, tr)
      | _ => none
  | n+1, .union l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      let sl ← vl.asSet
      let sr ← vr.asSet
      some (Value.set (unionSet sl sr), m2, tr1 ++ tr2)
  | n+1, .intersection l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      let sl ← vl.asSet
      let sr ← vr.asSet
      some (Value.set (intersectionSet sl sr), m2, tr1 ++ tr2)
  | n+1, .difference l r, env, st, m => do
      let (vl, m1, tr1) ← evalExpr n l env st m
      let (vr, m2, tr2) ← evalExpr n r env st m1
      let sl ← vl.asSet
      let sr ← vr.asSet
      some (Value.set (differenceSet sl sr), m2, tr1 ++ tr2)
  | n+1, .contains s e, env, st, m => do
      let (vs, m1, tr1) ← evalExpr n s env st m
      let (ve, m2, tr2) ← evalExpr n e env st m1
      let sl ← vs.asSet
      some (.bool (memValue ve sl), m2, tr1 ++ tr2)
  | _+1, .cloneAutomaton, _, _, m => some (.automaton m.clone, m, [])
  | _+1, .freshState, _, _, m => do
      let (name, m1) := m.freshState
      some (.symbolOf name, m1, [])

/-- Evaluates the items of a sequence literal, in order. -/
def evalSeqItems : Nat → List Expr → Env → String → Automaton → Option (List Value × Automaton × Trace)
  | 0, _, _, _, _ => none
  | _+1, [], _, _, m => some ([], m, [])
  | n+1, e :: es, env, st, m => do
      let (v, m1, tr1) ← evalExpr n e env st m
      let (vs, m2, tr2) ← evalSeqItems n es env st m1
      some (v :: vs, m2, tr1 ++ tr2)

end

/--
Evaluates an expression with the given budget.

The budget is the fuel of the evaluation: the module `Quiver/Budget.lean`
gives the record that carries it.  The budget of the evaluation is the fuel
of the evaluation, and not the fuel of the run: the run charges its own fuel
against the transitions it follows.
-/
def eval (e : Expr) (env : Env) (currentState : String) (m : Automaton)
    (b : optParam Budget defaultBudget) : EvalResult :=
  evalExpr b.evalFuel e env currentState m

/--
The truth value of a term, Definition "the guard".

The value is false when it is the boolean false or the integer zero, false
when it is an empty sequence or an empty set, and true otherwise.
-/
def truthValue : Value → Bool
  | .bool b => b
  | .int n => n != 0
  | .seq items => !items.isEmpty
  | .set items => !items.isEmpty
  | _ => true

end

end Quiver
