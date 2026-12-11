/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax

/-!
# Equality and rendering of the values of Quiver

The types of `Quiver.Syntax` are nested and mutually recursive inductives, so
Lean's `deriving` handlers do not apply to them; the equality and the
rendering are written by hand here.

Two notions of equality are needed, and they differ on sets:

* `valueEq` is the *structural* equality: it compares the elements of a set in
  the order they are kept in.
* `valueEqFull` is the equality of the reference implementation: it compares
  two sets irrespective of their order, and it is the equality the occurs
  check of the matching uses.

The membership test of a set uses `valueEq`, so a set of sets is compared
element-wise in order; the reference implementation compares the inner sets
irrespective of their order.  The difference is observable only for a set
whose elements are themselves sets.
-/

namespace Quiver

@[expose] public section

/-! ## Equality of the expressions -/

mutual

/-- The structural equality of two expressions. -/
def exprEq : Expr → Expr → Bool
  | .sym a, .sym b => a == b
  | .epsilon, .epsilon => true
  | .pair a₁ a₂, .pair b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .seq xs, .seq ys => listExprEq xs ys
  | .arrow a₁ a₂, .arrow b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .plus a₁ a₂, .plus b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .minus a₁ a₂, .minus b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .int a, .int b => a == b
  | .bind n₁ e₁, .bind n₂ e₂ => n₁ == n₂ && exprEq e₁ e₂
  | .wildcard, .wildcard => true
  | .bool a, .bool b => a == b
  | .lam p₁ b₁, .lam p₂ b₂ => p₁ == p₂ && exprEq b₁ b₂
  | .app f₁ a₁, .app f₂ a₂ => exprEq f₁ f₂ && exprEq a₁ a₂
  | .emit e₁, .emit e₂ => exprEq e₁ e₂
  | .stateRef, .stateRef => true
  | .transitionsFrom s₁, .transitionsFrom s₂ => exprEq s₁ s₂
  | .targetsFrom s₁, .targetsFrom s₂ => exprEq s₁ s₂
  | .symbolsFrom s₁, .symbolsFrom s₂ => exprEq s₁ s₂
  | .isEmpty e₁, .isEmpty e₂ => exprEq e₁ e₂
  | .size e₁, .size e₂ => exprEq e₁ e₂
  | .setOf e₁, .setOf e₂ => exprEq e₁ e₂
  | .union a₁ a₂, .union b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .intersection a₁ a₂, .intersection b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .difference a₁ a₂, .difference b₁ b₂ => exprEq a₁ b₁ && exprEq a₂ b₂
  | .contains s₁ e₁, .contains s₂ e₂ => exprEq s₁ s₂ && exprEq e₁ e₂
  | .cloneAutomaton, .cloneAutomaton => true
  | .freshState, .freshState => true
  | _, _ => false

/-- The structural equality of two lists of expressions. -/
def listExprEq : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => exprEq x y && listExprEq xs ys
  | _, _ => false

end

/-! ## Equality of the values -/

/-- True when a name occurs in a list of names. -/
def memString (x : String) : List String → Bool
  | [] => false
  | y :: ys => x == y || memString x ys

/-- True when two lists of names hold the same names, in any order. -/
def setEqString (xs ys : List String) : Bool :=
  xs.all (fun x => memString x ys) && ys.all (fun y => memString y xs)

mutual

/--
The structural equality of two values.

A set is compared as the list of its elements, in the order the elements were
added; `valueEqFull` is the equality that ignores that order.
-/
def valueEq : Value → Value → Bool
  | .symbol l₁, .symbol l₂ => l₁ == l₂
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .pair a₁ a₂, .pair b₁ b₂ => valueEq a₁ b₁ && valueEq a₂ b₂
  | .seq xs, .seq ys => listValueEq xs ys
  | .func p₁ b₁ e₁, .func p₂ b₂ e₂ => p₁ == p₂ && exprEq b₁ b₂ && envEq e₁ e₂
  | .automaton m₁, .automaton m₂ => automEq m₁ m₂
  | .set xs, .set ys => listValueEq xs ys
  | _, _ => false

/-- The structural equality of two lists of values. -/
def listValueEq : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => valueEq x y && listValueEq xs ys
  | _, _ => false

/-- The equality of two environments: the bindings are compared in order. -/
def envEq : Env → Env → Bool
  | .nil, .nil => true
  | .cons n₁ v₁ e₁, .cons n₂ v₂ e₂ => n₁ == n₂ && valueEq v₁ v₂ && envEq e₁ e₂
  | _, _ => false

/-- The equality of two transitions. -/
def transEq : Transition → Transition → Bool
  | .mk s₁ l₁ t₁ v₁, .mk s₂ l₂ t₂ v₂ =>
      s₁ == s₂ && l₁ == l₂ && t₁ == t₂ && valueEq v₁ v₂

/-- The equality of two lists of transitions. -/
def listTransEq : List Transition → List Transition → Bool
  | [], [] => true
  | x :: xs, y :: ys => transEq x y && listTransEq xs ys
  | _, _ => false

/--
The equality of two automata.

The states and the accepting states are sets, and are compared irrespective of
their order; the transitions are a list, and are compared in order.
-/
def automEq : Automaton → Automaton → Bool
  | .mk s₁ st₁ ac₁ tr₁ c₁, .mk s₂ st₂ ac₂ tr₂ c₂ =>
      s₁ == s₂ && setEqString st₁ st₂ && setEqString ac₁ ac₂ && listTransEq tr₁ tr₂ && c₁ == c₂

end

/-! ## Membership and sets -/

/-- True when a value is an element of a list of values. -/
def memValue (x : Value) : List Value → Bool
  | [] => false
  | y :: ys => valueEq x y || memValue x ys

/-- True when two lists of values hold the same values, in any order. -/
def setEqValue (xs ys : List Value) : Bool :=
  xs.all (fun x => memValue x ys) && ys.all (fun y => memValue y xs)

/--
The equality of two values, with the equality of the sets taken irrespective
of their order.

This is the equality of the reference implementation, and it is the one the
occurs check of the matching uses.
-/
def valueEqFull (a b : Value) : Bool :=
  match a, b with
  | .set xs, .set ys => setEqValue xs ys
  | _, _ => valueEq a b

/--
Adds a value to a set that keeps no repetition and preserves the order the
elements were added in.
-/
def addToSet (xs : List Value) (x : Value) : List Value :=
  if memValue x xs then xs else xs ++ [x]

/-- The union of two sets: the elements of the first one, then the new
elements of the second one. -/
def unionSet (xs ys : List Value) : List Value := ys.foldl (fun acc y => addToSet acc y) xs

/-- The intersection of two sets: the elements of the first one that the
second one holds. -/
def intersectionSet (xs ys : List Value) : List Value := xs.filter (fun x => memValue x ys)

/-- The difference of two sets: the elements of the first one that the second
one does not hold. -/
def differenceSet (xs ys : List Value) : List Value := xs.filter (fun x => !memValue x ys)

/-! ## Equality of the rules -/

mutual

/-- The equality of the right-hand sides of the clauses. -/
def clauseRightEq : ClauseRight → ClauseRight → Bool
  | .rhs a, .rhs b => exprEq a b
  | .wildcard, .wildcard => true
  | .block as, .block bs => listClauseEq as bs
  | .sweep as, .sweep bs => listClauseEq as bs
  | _, _ => false

/-- The equality of the clauses. -/
def clauseEq : Clause → Clause → Bool
  | .mk a b, .mk c d => exprEq a c && clauseRightEq b d

/-- The equality of the lists of clauses. -/
def listClauseEq : List Clause → List Clause → Bool
  | [], [] => true
  | x :: xs, y :: ys => clauseEq x y && listClauseEq xs ys
  | _, _ => false

end

/-- The equality of the guards of the rules. -/
def guardEq : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => exprEq a b
  | _, _ => false

/-- The equality of the rules. -/
def ruleEq : Rule → Rule → Bool
  | r₁, r₂ =>
      exprEq r₁.pattern r₂.pattern && guardEq r₁.guard r₂.guard &&
        listClauseEq r₁.clauses r₂.clauses

/-- The equality of the lists of rules. -/
def listRuleEq : List Rule → List Rule → Bool
  | [], [] => true
  | x :: xs, y :: ys => ruleEq x y && listRuleEq xs ys
  | _, _ => false

/-- The equality of the strategies. -/
def strategyEq : Strategy → Strategy → Bool
  | s₁, s₂ =>
      s₁.label == s₂.label && s₁.kind == s₂.kind && s₁.maxIterations == s₂.maxIterations &&
        listRuleEq s₁.rules s₂.rules

/-- The equality of the lists of strategies. -/
def listStrategyEq : List Strategy → List Strategy → Bool
  | [], [] => true
  | x :: xs, y :: ys => strategyEq x y && listStrategyEq xs ys
  | _, _ => false

end

end Quiver
