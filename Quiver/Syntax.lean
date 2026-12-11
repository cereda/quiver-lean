/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Int.Basic

/-!
# The syntax and the values of Quiver

This module gives the abstract syntax of the Quiver language and the data
types its interpreter manipulates.  It is a faithful transcription of the
reference implementation (`QuiverModel.kt` of the Quiver distribution), and
every definition carries a docstring that names the part of the paper it
comes from.

The main types are:

* `Label` — the label of a transition: a symbol of the alphabet, or the
  internal marker `epsilon` (Definition "the Quiver automaton").
* `Expr` — the expressions of the language (Definition "terms").
* `Value` — the values the interpreter manipulates.
* `Transition` — a transition `(p, a, q, v)` of the automaton.
* `Automaton` — the Quiver automaton `(Q, Σ, Λ, q₀, F)`.
* `Rule`, `Clause`, `Strategy` — the rewrite rules and the strategies
  (Definitions "a clause" and "strategy").

## A note on the recursion

`Value` mentions `Automaton` (through `clone-automaton()`) and `Automaton`
mentions `Value` (through the payload of a transition), and a closure mentions
the environment it captured, which mentions values.  The four types are
therefore declared in one mutual block.

The lists inside the block (`List Expr`, `List Value`, `List Transition`)
make the types *nested* inductives.  Lean compiles those, but its `deriving`
handlers do not, so the equality and the rendering of the types are written by
hand, in `Quiver.Equality` and `Quiver.Render`.
-/

namespace Quiver

@[expose] public section

/-! ## Labels -/

/--
The label of a transition: the symbol the transition reacts to, or the
internal marker.

The internal marker is *not* a symbol of the alphabet: the alphabet holds the
symbols the automaton reads, and the internal transition reads nothing.  A
program that wants a symbol named `epsilon` writes it as a quoted string, and
the two never collide.
-/
inductive Label where
  | symbol (name : String)
  | internal
  deriving DecidableEq, BEq, Repr, ReflBEq, LawfulBEq

namespace Label

/-- The name the internal marker is written with, and rendered with. -/
def internalName : String := "epsilon"

/-- The text of a label: the name of the symbol, or the name the internal
marker is written with. -/
def text : Label → String
  | .symbol n => n
  | .internal => internalName

/--
True when the name of a symbol is written bare in a program.

A plain name starts with a letter and continues with letters, digits and
underscores; the name of the internal marker is not plain, because the bare
word `epsilon` is the marker itself.
-/
def isPlainName (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun c => c.isAlphanum || c == '_') && name != internalName

/-- The rendering of a label, as the trace and the output of `emit` show it. -/
def render : Label → String
  | .internal => internalName
  | .symbol n => if isPlainName n then n else "\"" ++ n ++ "\""

end Label

/-! ## Expressions -/

/--
An expression of the Quiver language.

Expressions are the terms that are matched, rewritten or evaluated.  The
constructors follow the reference implementation one for one; the primitive
calls are the fourteen constructs of the language reference.
-/
inductive Expr where
  /-- A symbol reference: a literal name, a variable (`$x`), or `_`. -/
  | sym (name : String)
  /-- The internal marker, written `epsilon`. -/
  | epsilon
  /-- A binary tuple `(left, right)`. -/
  | pair (left right : Expr)
  /-- A sequence literal `[a, b, c]`. -/
  | seq (items : List Expr)
  /-- A transition arrow `(a, b) -> (c, d)`. -/
  | arrow (left right : Expr)
  /-- Integer addition, `y + 1`. -/
  | plus (left right : Expr)
  /-- Integer subtraction, `y - 1`. -/
  | minus (left right : Expr)
  /-- An integer literal. -/
  | int (n : Int)
  /-- A binding `x <- y`. -/
  | bind (varName : String) (expr : Expr)
  /-- The wildcard `_`. -/
  | wildcard
  /-- A boolean literal. -/
  | bool (b : Bool)
  /-- A function abstraction, `fn p1, p2 => body`. -/
  | lam (params : List String) (body : Expr)
  /-- A function application, `fn(arg)`. -/
  | app (fn arg : Expr)
  /-- Output: `emit(expr)`. -/
  | emit (expr : Expr)
  /-- The current state of the run, `$state`. -/
  | stateRef
  /-- `transitions-from(state)`. -/
  | transitionsFrom (state : Expr)
  /-- `targets-from(state)`. -/
  | targetsFrom (state : Expr)
  /-- `symbols-from(state)`. -/
  | symbolsFrom (state : Expr)
  /-- `is-empty(expr)`. -/
  | isEmpty (expr : Expr)
  /-- `size(expr)`. -/
  | size (expr : Expr)
  /-- `set(expr)`. -/
  | setOf (expr : Expr)
  /-- `union(left, right)`. -/
  | union (left right : Expr)
  /-- `intersection(left, right)`. -/
  | intersection (left right : Expr)
  /-- `difference(left, right)`. -/
  | difference (left right : Expr)
  /-- `contains(set, element)`. -/
  | contains (set element : Expr)
  /-- `clone-automaton()`. -/
  | cloneAutomaton
  /-- `fresh-state()`, the generator of fresh states. -/
  | freshState

namespace Expr

/-- True when the name is the name of a set variable, that is, a name that
begins with `%`. -/
def isSetVarName (name : String) : Bool := name.startsWith "%"

/-- True when the name is the name of a variable, that is, a name that begins
with `$`. -/
def isVarName (name : String) : Bool := name.startsWith "$"

/-- The name a binding introduces in the environment.

Variables are the `$`-prefixed names and the set variables are the `%`-prefixed
ones, so the binding `x <- t` (as well as the explicit `$x <- t`) introduces
the variable `$x`, and the binding `%x <- t` introduces the set variable `%x`.
-/
def bindingKey (varName : String) : String :=
  if varName.startsWith "$" || varName.startsWith "%" then varName else "$" ++ varName

end Expr

/-! ## Values, environments, transitions and automata -/

mutual

/--
The runtime environment of the interpreter: a mapping from variable names to
values.

The reference implementation uses an insertion-ordered map; this list has the
same behaviour, and `Env.insert` replaces a binding in place, exactly as the
`+` operator of a Kotlin map does.
-/
inductive Env where
  | nil : Env
  | cons (name : String) (value : Value) (rest : Env)

/--
A value manipulated by the Quiver interpreter.

The constructors follow the reference implementation.  Two of them are
recursive in a way that needs the mutual block: a closure captures the
environment it was defined in, and `clone-automaton()` hands over a copy of
the automaton, whose transitions carry values.
-/
inductive Value where
  /-- An atomic symbol; its label is a symbol of the alphabet or the internal
  marker. -/
  | symbol (label : Label)
  /-- An integer; the counters a program carries are unbounded. -/
  | int (n : Int)
  /-- A boolean. -/
  | bool (b : Bool)
  /-- A binary tuple. -/
  | pair (left right : Value)
  /-- A sequence of values. -/
  | seq (items : List Value)
  /-- A closure: parameters, body, and the environment captured at definition. -/
  | func (params : List String) (body : Expr) (env : Env)
  /-- A clone of the automaton, produced by `clone-automaton()`. -/
  | automaton (automaton : Automaton)
  /-- A set of values.  The elements keep the order they were added in, and
  the set has no repetitions. -/
  | set (items : List Value)

/-- A transition `(source, label) -> (target, value)`. -/
inductive Transition where
  | mk (source : String) (label : Label) (target : String) (value : Value)

/--
The adaptive automaton: the set of states, the final states, the transitions
and the counter that names the next fresh state.

The transitions are stored as a flat list, in insertion order; several
transitions may share a `(source, label)` key, which makes the automaton
non-deterministic.  The states and the accepting states are sets, represented
here by duplicate-free lists.
-/
inductive Automaton where
  | mk (start : String) (states : List String) (accepting : List String)
      (transitions : List Transition) (freshCounter : Nat)

end

/-! ## Environments -/

/-- The value of a symbol of the alphabet. -/
def Value.symbolOf (name : String) : Value := .symbol (.symbol name)

namespace Env

/-- The value bound to a name, if any.  The first binding of a name wins,
which is what an insertion-ordered map does. -/
def lookup : Env → String → Option Value
  | .nil, _ => none
  | .cons n v r, name => if n == name then some v else r.lookup name

/--
Binds a value to a name.

A name that is already bound keeps its position and changes its value, which
is what the `+` operator of a Kotlin map does.
-/
def insert : Env → String → Value → Env
  | .nil, name, value => .cons name value .nil
  | .cons n v r, name, value =>
      if n == name then .cons n value r else .cons n v (r.insert name value)

/-- Merges two environments: the bindings of the second one win. -/
def merge (left right : Env) : Env :=
  match right with
  | .nil => left
  | .cons n v r => (left.insert n v).merge r

/-- The environment that binds the given pairs; the last binding of a name
wins, as a map built from a list of pairs does. -/
def ofBindings (bindings : List (String × Value)) : Env :=
  bindings.foldl (fun env b => match b with | (n, v) => env.insert n v) .nil

/-- True when the environment binds nothing. -/
def isEmpty : Env → Bool
  | .nil => true
  | .cons _ _ _ => false

end Env

/-! ## Rules, clauses and strategies -/

mutual

/--
The action performed on the right of a clause.

* `rhs` — a term, whose value denotes the transition to insert.
* `wildcard` — the wildcard `_`, which removes the transition the left-hand
  side denotes.
* `block` — a nested block of clauses, run in order.
* `sweep` — a block of clauses run once per matching transition.
-/
inductive ClauseRight where
  | rhs (expr : Expr)
  | wildcard
  | block (clauses : List Clause)
  | sweep (clauses : List Clause)

/-- A single clause `left => right` inside a rule body or a nested block. -/
inductive Clause where
  | mk (left : Expr) (right : ClauseRight)

end

/--
A Quiver rule: `pattern [when guard] => { clauses }`.

The pattern is matched against the current subject.  On a successful match the
variables introduced in the pattern are bound; if a guard is present it is
evaluated with those bindings, and the rule fires only when the guard
evaluates to true.  The clauses are executed in order.
-/
structure Rule where
  /-- The pattern matched against the subject of the step. -/
  pattern : Expr
  /-- The optional `when` guard, evaluated after a successful match. -/
  guard : Option Expr
  /-- The clauses executed in order when the rule fires. -/
  clauses : List Clause

/--
The kind of rewriting strategy used to select which rule fires on a subject.

* `first` — try the rules in source order; the first match fires once (the
  default).
* `all` — fire every rule whose pattern matches the subject.
* `repeat` — keep re-applying the first matching rule until no rule matches
  or the iteration limit is reached.
-/
inductive StrategyKind where
  | first
  | all
  | repeat
  deriving DecidableEq, BEq, Repr

/--
A named group of rewrite rules with an associated strategy kind:
`strategy <label> <kind> [max <n>] => { rule1 rule2 ... }`.
-/
structure Strategy where
  /-- The name of the strategy, referenced by the header of the program. -/
  label : String
  /-- The kind of the strategy. -/
  kind : StrategyKind
  /-- The iteration cap used by the `repeat` kind. -/
  maxIterations : Nat
  /-- The rules of the strategy, in source order. -/
  rules : List Rule

/-- The default iteration cap of a `repeat` strategy. -/
def defaultMaxIterations : Nat := 100

/-- The default fuel budget of a run, in steps. -/
def defaultMaxSteps : Nat := 10000

end

end Quiver
