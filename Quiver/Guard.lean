/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton

/-!
# The cycle guard

A cycle among the internal transitions of the automaton is a state from which
the run never comes to rest: the closure of a state on the cycle never ends.
When the rules of the program cannot break such a cycle, the interpreter
refuses the program when it is loaded, and names the cycle it found.

This module gives the analysis of the rules, the search for the cycle, and the
guard itself.

## The analysis

The analysis is syntactic, and it is conservative in one direction: a rule
whose clauses may insert or remove an internal transition may break the
cycle, and so the program is accepted.  The reserved word `epsilon` is such a
thing, and so are a variable, a set variable, the wildcard, and every other
form of expression the analysis does not understand.  A binding is followed
into, and what counts is the expression the binding carries.  A literal symbol
is not one of them, since it rules the internal marker out.

## The search

The closure of a state follows the *first* internal transition that leaves the
state, so the search for the cycle follows the same transition: the cycle the
guard reports is a cycle the closure follows.  The search starts at the start
state and follows the internal transitions only, for the closure of the start
state is the first thing a run does.  A cycle in a part of the automaton that
the internal closure of the start state does not reach is harmless, for the
run may never come to it.

## The corrections

The analysis of this module is the *corrected* one.  The reference
implementation analyses the clauses in a way that misses three cases in which
a rule may break a cycle — a removal whose left-hand side is a variable, an
insertion whose right-hand side is a pair of pairs, and a variable in the key
position of a transition — and so it refuses programs that the rules may
break.  It also rules the set variables out, which is unsound: a set variable
may hold the internal marker among its elements.  The corrected analysis is
the one of `Quiver/GuardSound.lean`, and the theorems of that module show
that it is sound: a program it refuses never accepts.

The search is corrected as well.  The reference implementation looks for the
cycle among all the states the automaton reaches, through any transition, and
it follows *every* internal transition that leaves a state, and not only the
first one.  A cycle it finds is a cycle the closure of the run need not
follow, and the program it refuses may well accept.  The search of this module
follows the first internal transition only, and starts at the start state, so
that the cycle it reports is one the closure of the run follows for ever.
-/

namespace Quiver

@[expose] public section

/-! ## The analysis of the rules -/

/--
True when the expression in the symbol position of a transition may denote
the internal marker.

The reserved word `epsilon` denotes the internal marker; a literal symbol
rules it out; a variable and the wildcard may be bound to the internal marker,
and so may the result of any other form of expression, which the analysis does
not understand.

A set variable is treated like a variable: the set it stands for may hold the
internal marker among its elements, and so the analysis does not rule it out.
A binding is followed into, and what counts is the expression the binding
carries: the evaluation of a binding in a value position fails, and so the
clause does nothing at all.
-/
def mayBeInternalSymbol : Expr → Bool
  | .sym name => name.startsWith "$" || name.startsWith "%"
  | .bind _ e => mayBeInternalSymbol e
  | _ => true

/--
True when the expression in the key position of a transition may denote a
transition whose label is the internal marker.

The key of a transition is a pair, and its second half is the symbol.  An
expression that is not a pair denotes no key at all, unless it is a variable:
a variable may be bound to a pair, and so the analysis does not rule it out.
A literal symbol and the wildcard denote a symbol, and never a pair.
-/
def mayBeInternalKey : Expr → Bool
  | .pair _ labels => mayBeInternalSymbol labels
  | .sym name => name.startsWith "$" || name.startsWith "%"
  | .wildcard => false
  | .epsilon => false
  | .bind _ e => mayBeInternalKey e
  | _ => true

/--
True when the expression, read as a term, may denote the key of a transition
whose labels include the internal marker.

The value of a removal clause, and the value of an insertion clause, are pairs
of pairs: the first half is the key of the transition, and the second half
the target and the payload.  The key is the pair of the source and the labels,
so the labels are the second half of the first half of the value.

A variable may be bound to any value, and so it may denote such a key; a
literal symbol denotes a symbol, and not a key; the wildcard denotes the
symbol `_`, and not a key either.
-/
def mayBeInternalKeyValue : Expr → Bool
  | .arrow key _ => mayBeInternalKey key
  | .pair key _ => mayBeInternalKey key
  | .sym name => mayBeInternalSymbol (.sym name)
  | .wildcard => false
  | .bind _ e => mayBeInternalKeyValue e
  | _ => true

/--
True when a clause may insert or remove an internal transition.

The action of a clause is what changes the automaton: a removal removes the
transitions of the key its left-hand side denotes, and an insertion inserts
the transitions its right-hand side denotes.  A nested block and a sweep run
clauses, and so they may act on an internal transition when one of the
clauses they run does.
-/
def clauseTouchesInternal : Clause → Bool
  | .mk left right =>
      match right with
      | .wildcard => mayBeInternalKeyValue left
      | .rhs e => mayBeInternalKeyValue e
      | .block clauses => clauses.any clauseTouchesInternal
      | .sweep clauses => clauses.any clauseTouchesInternal

/--
True when the rules may insert or remove an internal transition, in which
case an internal cycle of the declared automaton proves nothing.

The analysis is conservative: it errs only in the safe direction, so a
program that is rejected is always a program whose cycle cannot be broken.
-/
def mayRewriteInternalTransition : List Rule → Bool :=
  fun rules => rules.any fun r => r.clauses.any clauseTouchesInternal

/-! ## The internal transitions -/

/-- True when the transition carries the internal marker. -/
def isInternalTransition (t : Transition) : Bool :=
  t.label == .internal

/--
The internal transitions of a list of transitions: the ones whose label is the
internal marker, in the order the list keeps them.

The transitions are kept whole, and so the invariant of the rewriting says
that the internal transitions of the automaton are the same ones, with the
same payloads and in the same order.
-/
def internalOf (ts : List Transition) : List Transition :=
  ts.filter isInternalTransition

/--
The internal transitions of the automaton, in the order the automaton keeps
them.
-/
def internalTransitions (m : Automaton) : List Transition :=
  internalOf m.transitions

/--
The state the closure of the state moves to: the target of the *first*
internal transition that leaves it.

The lookup of the closure takes the first transition with the key of the
state and the internal marker, and so the closure follows the transition this
function names.
-/
def internalTarget (m : Automaton) (state : String) : Option String :=
  match (internalTransitions m).find? fun t => t.source == state with
  | some t => some t.target
  | none => none

/-! ## The search for the cycle -/

/-- The index of the first occurrence of the name in the list. -/
def indexOfName : List String → String → Option Nat
  | [], _ => none
  | x :: xs, name =>
      if x == name then some 0 else (indexOfName xs name).map Nat.succ

/--
Searches for a cycle of the internal transitions, starting at the state.

The path is the list of the states that were visited *before* the state, the
most recent first; the state and the path together are the list of the states
that were visited, the most recent first.  The cycle that is found runs from a
state of that list back to it, and it is returned as the list of the states
that form it, in the order the closure follows them, with the first state
repeated at the end.  The fuel bounds the search: a state that is visited
twice ends the search, and the path never grows beyond the number of
transitions of the automaton.
-/
def findCycleFrom : Nat → Automaton → String → List String → Option (List String)
  | 0, _, _, _ => none
  | fuel + 1, m, state, path =>
      match internalTarget m state with
      | none => none
      | some next =>
          match indexOfName (state :: path) next with
          | some idx => some (((state :: path).take (idx + 1)).reverse ++ [next])
          | none => findCycleFrom fuel m next (state :: path)

/--
The fuel of the search for the cycle: one unit for every state that is
visited, and the states that are visited are the states the automaton reaches.
-/
def cycleSearchFuel (m : Automaton) : Nat :=
  m.states.length + m.transitions.length + 2

/--
Finds a cycle among the internal transitions of the automaton, if there is
one.

The search starts at the start state and follows the internal transitions
only: the closure of the start state is the first thing a run does, and it is
the closure that never ends when the internal transitions form a cycle.  The
cycle is returned as the list of the states that form it, with the first state
repeated at the end.
-/
def findEpsilonCycle (m : Automaton) : Option (List String) :=
  findCycleFrom (cycleSearchFuel m) m m.start []

/--
The message the interpreter reports when it refuses a program whose internal
transitions contain a cycle.
-/
def epsilonCycleMessage (cycle : List String) : String :=
  "Epsilon cycle detected: " ++ String.intercalate " -> " cycle

/--
The cycle that makes the program invalid, when there is one.

The program is valid when the rules may insert or remove an internal
transition, for a cycle proves nothing then; and it is valid when the
internal transitions of the automaton are acyclic.
-/
def checkEpsilonCycles (m : Automaton) (rules : List Rule) : Option (List String) :=
  if mayRewriteInternalTransition rules then none else findEpsilonCycle m

end

end Quiver
