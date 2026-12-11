/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Guard
public import Quiver.Loader
public import Quiver.Parser
public import Quiver.GuardCycle
public import Quiver.GuardNondet

public meta import Quiver.Guard
public meta import Quiver.Loader
public meta import Quiver.Parser
public meta import Quiver.GuardCycle
public meta import Quiver.GuardNondet

/-!
# The examples of the cycle guard

This module exercises the cycle guard of `Quiver.Guard` on concrete programs.

The programs are the ones the reference implementation refuses, the ones it
accepts, and the three in which the analysis of the reference implementation
is wrong: a removal whose left-hand side is a variable, an insertion whose
right-hand side is a pair of pairs, and an automaton with two internal
transitions that share a key.
-/

namespace Quiver

@[expose] public section

/-- The loader of the language, with no file system and no canonicalisation. -/
def guardLoader : Loader :=
  Loader.mk parseSource [] id

/-- The text of a program whose internal transitions form a cycle. -/
def cycleText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}"

/-- The text of the same program, with a rule whose symbol position holds a
variable: the rule may break the cycle, and the program is accepted. -/
def cycleVarText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

(q0, epsilon) -> ($t, $v) => {
  _ => (q0, $s) -> ($t, $v)
}"

/-- The text of the same program, with a rule whose symbol position holds a
literal symbol: the rule cannot break the cycle, and the program is
refused. -/
def cycleLiteralText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

(q0, epsilon) -> ($t, $v) => {
  _ => (q0, a) -> ($t, $v)
}"

/-- The text of the same program, with a rule whose symbol position holds a
set variable: a set variable may hold the internal marker among its elements,
and so the rule may break the cycle, and the program is accepted. -/
def cycleSetText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

(q0, epsilon) -> ($t, $v) => {
  _ => (q0, %s) -> ($t, $v)
}"

/-- The text of the same program, with a rule whose symbol position holds a
binding of a variable: the binding is followed into, and the program is
accepted. -/
def cycleBindVarText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

(q0, epsilon) -> ($t, $v) => {
  _ => (q0, x <- $s) -> ($t, $v)
}"

/-- The text of the same program, with a rule whose symbol position holds a
binding of a literal symbol: the binding is followed into, and the program is
refused. -/
def cycleBindLiteralText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

(q0, epsilon) -> ($t, $v) => {
  _ => (q0, x <- \"a\") -> ($t, $v)
}"

/-- The text of the same program, with a rule that *removes* the internal
transition: the left-hand side of the removal is a variable, and so it
denotes the key of the transition the subject is.  The reference
implementation misses this case and refuses the program. -/
def cycleVarRemovalText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

($s, $t) -> ($u, $v) => {
  $s => _
}"

/-- The text of the same program, with a rule that *inserts* an internal
transition: the right-hand side of the insertion is a pair of pairs, and not
an arrow.  The reference implementation misses this case and refuses the
program. -/
def cyclePairInsertionText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q1, epsilon) -> (q0, 0)
  }
}

($s, $t) -> ($u, $v) => {
  _ => (($s, epsilon), ($u, $v))
}"

/-- The text of a program whose automaton has two internal transitions that
share the key of the start state: the closure follows the first one, and it
comes to rest.  The reference implementation reports the cycle of the second
one and refuses the program. -/
def cycleDupKeyText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, epsilon) -> (q1, 0)
    (q0, epsilon) -> (q2, 0)
    (q2, epsilon) -> (q0, 0)
  }
}"

/-- The text of a program whose cycle is in a part of the automaton that the
start state does not reach: the program is accepted. -/
def cycleUnreachableText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, a) -> (q1, 0)
    (q2, epsilon) -> (q3, 0)
    (q3, epsilon) -> (q2, 0)
  }
}"

/-- The text of a program with no cycle among its internal transitions: the
non-deterministic recognition accepts it. -/
def noCycleText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, a) -> (q1, 0)
  }
}"

/-! ## The analysis of the rules -/

/-- The reserved word `epsilon` may denote the internal marker. -/
example : mayBeInternalSymbol .epsilon = true := by native_decide

/-- A variable may denote the internal marker. -/
example : mayBeInternalSymbol (.sym "$s") = true := by native_decide

/-- A literal symbol rules the internal marker out. -/
example : mayBeInternalSymbol (.sym "a") = false := by native_decide

/-- A set variable may denote the internal marker: the set it stands for may
hold the marker among its elements. -/
example : mayBeInternalSymbol (.sym "%s") = true := by native_decide

/-- The wildcard may denote the internal marker. -/
example : mayBeInternalSymbol .wildcard = true := by native_decide

/-- A form of expression the analysis does not understand may denote the
internal marker. -/
example : mayBeInternalSymbol (.plus (.sym "a") (.int 1)) = true := by native_decide

/-- A binding is followed into: what counts is the expression it carries. -/
example : mayBeInternalSymbol (.bind "x" (.sym "$s")) = true := by
  native_decide

example : mayBeInternalSymbol (.bind "x" (.sym "a")) = false := by
  native_decide

/-- The symbol position of a transition key is the second half of the pair. -/
example : mayBeInternalKey (.pair (.sym "q0") (.sym "$s")) = true := by
  native_decide

example : mayBeInternalKey (.pair (.sym "q0") (.sym "a")) = false := by
  native_decide

/-- An expression denotes the key of a transition when it is a pair, and the
key of an arrow is its left half. -/
example : mayBeInternalKeyValue (.arrow (.pair (.sym "q0") (.sym "$s")) (.sym "x")) = true := by
  native_decide

example : mayBeInternalKeyValue (.pair (.pair (.sym "q0") (.sym "$s")) (.sym "x")) = true := by
  native_decide

example : mayBeInternalKeyValue (.pair (.pair (.sym "q0") (.sym "a")) (.sym "x")) = false := by
  native_decide

/-- A variable may denote the key of a transition; a literal symbol does not. -/
example : mayBeInternalKeyValue (.sym "$s") = true := by native_decide

example : mayBeInternalKeyValue (.sym "a") = false := by native_decide

/-- The rules of the program with a variable in the symbol position may
rewrite an internal transition. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleVarText)) = true := by
  native_decide

/-- The rules of the program with a literal symbol in the symbol position may
not. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleLiteralText)) = false := by
  native_decide

/-- The rules of the program with a set variable in the symbol position may
rewrite an internal transition, for the set may hold the internal marker. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleSetText)) = true := by
  native_decide

/-- The rules of the program with a binding of a variable may. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleBindVarText)) = true := by
  native_decide

/-- The rules of the program with a binding of a literal symbol may not. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleBindLiteralText)) = false := by
  native_decide

/-- A program with no rules may not rewrite an internal transition. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleText)) = false := by
  native_decide

/-- The rules that remove the internal transition may rewrite it, even though
the left-hand side of the removal is a variable. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cycleVarRemovalText)) = true := by
  native_decide

/-- The rules that insert an internal transition may rewrite it, even though
the right-hand side of the insertion is a pair of pairs. -/
example : mayRewriteInternalTransition (rulesOf (parseSource cyclePairInsertionText)) = true := by
  native_decide

/-! ## The search for the cycle -/

/-- The cycle among the internal transitions of the program, as the
interpreter names it. -/
example : findEpsilonCycle (automatonOf (parseSource cycleText)) =
    some ["q0", "q1", "q0"] := by native_decide

/-- A program whose cycle is in a part that the start state does not reach
has no cycle among the reachable states. -/
example : findEpsilonCycle (automatonOf (parseSource cycleUnreachableText)) = none := by
  native_decide

/-- The closure follows the *first* internal transition that leaves the
state, so the automaton with two internal transitions that share a key has no
cycle the closure may follow. -/
example : findEpsilonCycle (automatonOf (parseSource cycleDupKeyText)) = none := by
  native_decide

example : internalTarget (automatonOf (parseSource cycleDupKeyText)) "q0" = some "q1" := by
  native_decide

/-- The message the interpreter reports when it refuses the program. -/
example : epsilonCycleMessage ["q0", "q1", "q0"] = "Epsilon cycle detected: q0 -> q1 -> q0" := by
  native_decide

/-! ## The guard -/

/-- The guard refuses the program whose internal transitions form a cycle. -/
example : checkEpsilonCycles (automatonOf (parseSource cycleText))
    (rulesOf (parseSource cycleText)) = some ["q0", "q1", "q0"] := by
  native_decide

/-- The guard accepts the program whose rules may break the cycle. -/
example : checkEpsilonCycles (automatonOf (parseSource cycleVarText))
    (rulesOf (parseSource cycleVarText)) = none := by
  native_decide

/-- The guard refuses the program whose rules cannot break the cycle. -/
example : checkEpsilonCycles (automatonOf (parseSource cycleLiteralText))
    (rulesOf (parseSource cycleLiteralText)) = some ["q0", "q1", "q0"] := by
  native_decide

/-- The guard accepts the program whose rule removes the internal transition. -/
example : checkEpsilonCycles (automatonOf (parseSource cycleVarRemovalText))
    (rulesOf (parseSource cycleVarRemovalText)) = none := by
  native_decide

/-- The guard accepts the program whose rule inserts an internal transition. -/
example : checkEpsilonCycles (automatonOf (parseSource cyclePairInsertionText))
    (rulesOf (parseSource cyclePairInsertionText)) = none := by
  native_decide

/-- The guard accepts the program whose cycle the closure never follows. -/
example : checkEpsilonCycles (automatonOf (parseSource cycleDupKeyText))
    (rulesOf (parseSource cycleDupKeyText)) = none := by
  native_decide

/-! ## The loader -/

/--
The program the guard refuses never accepts: this is the theorem of
`Quiver.GuardCycle`, applied to the program.
-/
example : recognize ["a"] (automatonOf (parseSource cycleText)) none = none := by
  exact recognize_none_of_cycle ["a"] (automatonOf (parseSource cycleText)) none
    ["q0", "q1", "q0"] (by native_decide)

/--
The program the guard refuses never accepts in the non-deterministic mode
either: this is the theorem of `Quiver.GuardNondet`, applied to the program.
-/
example : recognizeNondet ["a"] (automatonOf (parseSource cycleText)) none = none := by
  exact recognizeNondet_none_of_cycle ["a"] (automatonOf (parseSource cycleText)) none
    ["q0", "q1", "q0"] (by native_decide)

/-- The same, with an input of no symbols at all: the closure of the start
state never ends, and so the recognition never ends. -/
example : recognizeNondet [] (automatonOf (parseSource cycleText)) none = none := by
  exact recognizeNondet_none_of_cycle [] (automatonOf (parseSource cycleText)) none
    ["q0", "q1", "q0"] (by native_decide)

/-- The computation agrees: the non-deterministic recognition of the program
the guard refuses returns nothing, and the budget of the run runs out. -/
example : recognizeNondet ["a"] (automatonOf (parseSource cycleText)) none = none := by
  native_decide

/-- A program with no cycle among its internal transitions is accepted by the
non-deterministic recognition. -/
example : (recognizeNondet ["a"] (automatonOf (parseSource noCycleText)) none).map Prod.fst =
    some true := by
  native_decide

/-- The loader refuses the program whose internal transitions form a cycle. -/
example : guardLoader.load "cycle.quiver" cycleText "." = none := by
  native_decide

/-- The loader accepts the program whose rules may break the cycle. -/
example : (guardLoader.load "cycle.quiver" cycleVarText ".").isSome = true := by
  native_decide

/-- The loader refuses the program whose rules cannot break the cycle. -/
example : guardLoader.load "cycle.quiver" cycleLiteralText "." = none := by
  native_decide

/-- The loader accepts the program whose set variable may break the cycle:
the analysis does not rule the internal marker out, and the program is
accepted. -/
example : (guardLoader.load "cycle.quiver" cycleSetText ".").isSome = true := by
  native_decide

/-- The loader accepts the program whose binding of a variable may break the
cycle. -/
example : (guardLoader.load "cycle.quiver" cycleBindVarText ".").isSome = true := by
  native_decide

/-- The loader refuses the program whose binding of a literal symbol cannot
break the cycle. -/
example : guardLoader.load "cycle.quiver" cycleBindLiteralText "." = none := by
  native_decide

/-- The loader accepts the program whose rule removes the internal
transition. -/
example : (guardLoader.load "cycle.quiver" cycleVarRemovalText ".").isSome = true := by
  native_decide

/-- The loader accepts the program whose rule inserts an internal
transition. -/
example : (guardLoader.load "cycle.quiver" cyclePairInsertionText ".").isSome = true := by
  native_decide

/-- The loader accepts the program whose cycle the closure never follows. -/
example : (guardLoader.load "cycle.quiver" cycleDupKeyText ".").isSome = true := by
  native_decide

/-- The loader accepts the program whose cycle is in a part of the automaton
that the start state does not reach. -/
example : (guardLoader.load "cycle.quiver" cycleUnreachableText ".").isSome = true := by
  native_decide

end

end Quiver
