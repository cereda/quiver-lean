/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Match
public import Quiver.Eval
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.Recognize
public import Quiver.Programs
public import Quiver.Counter
public import Quiver.RichCounter

/-!
# The literal scheme of the paper

The proof of the theorem of Turing-completeness of the paper describes a
scheme for encoding a counter machine in a Quiver program:

* the states of the automaton are the instructions of the machine, plus a
  state for the halt;
* the value of the internal transition carries the configuration of the
  machine, that is, the tuple of its counters;
* each instruction gives one rule per case, and the rules are written so that
  the case that applies comes first, since the strategy of the program fires
  the first rule that matches;
* the rule of a case rewrites the internal transition of the instruction and
  materialises the internal transition of the next instruction.

This module is the mechanisation of that scheme.  The module
`Quiver.RichCounter` gives the machine the scheme encodes, and this module
gives the program: the automaton of the mapping, the rules of the program,
and the strategy that fires them.

The input of the program is a word of `a`s followed by the marker `z`: the
`a`s are counted in the first counter of the machine, and the marker starts
it.  The word is therefore read in unary, and the machine reads the length of
the word.
-/

namespace Quiver

@[expose] public section

/-- The state the loading phase of the literal scheme starts at. -/
def qloadName : String := "q0"

/-- The counters of the loading phase: all of them zero. -/
def qzeroCounters (k : Nat) : List Int := List.replicate k 0

/-- The pattern of the value of the counters in the loading phase: every
counter is a variable of the pattern. -/
def qloadPattern (k : Nat) : Expr := qcounterVarsPatternFrom k 0

/--
The expression of the value of the counters in the loading phase, after one
more symbol has been read: the first counter is one greater.
-/
def qloadValueExpr (k : Nat) : Expr :=
  qcounterValueExprFrom k 0 [⟨0, 1⟩] none .other

/--
The automaton of the loading phase: the transition that reads a symbol of the
word, and the transition that reads the marker.

The counters of the loading phase are the ones the machine starts with: the
length of the word in the first counter, and zero in the others.

The states of the automaton are the loading state, the accepting state, and the
state the machine starts at: they are the states the two transitions mention.
-/
def qloadAutomaton (M : QMachine) (cs : List Int) : Automaton :=
  .mk qloadName [qloadName, acceptName, M.start] [acceptName]
    [ trans qloadName loadSymbol qloadName (qcounterValue cs)
    , trans qloadName markerName M.start (qcounterValue cs) ] 0

/--
The automaton of the mapping of the encoded program: the loading state, the
transition that reads a symbol of the word, and the transition that reads the
marker and starts the machine.
-/
def literalAutomaton (M : QMachine) : Automaton :=
  qloadAutomaton M (qzeroCounters M.counterCount)

/--
The rule of the loading phase: every symbol of the word adds one to the
first counter, and keeps the transition of the marker in step with it.
-/
def qloadRule (M : QMachine) : Rule :=
  rule (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))
    [ insertion (ins qloadName loadSymbol "$to" (qloadValueExpr M.counterCount))
    , insertion (ins qloadName markerName M.start (qloadValueExpr M.counterCount)) ]

/--
The rule of the marker: the internal transition that starts the machine
carries the counters of the loading phase.
-/
def qmarkerRule (M : QMachine) : Rule :=
  rule (patLit qloadName markerName "to" (qloadPattern M.counterCount))
    [ insertion (insInternal M.start "$to" (qloadPattern M.counterCount)) ]

/-- The state the machine goes to when the case halts it. -/
def qcaseTarget (c : QCase) : String :=
  match c.action with
  | .halt accepts => if accepts then acceptName else rejectName
  | .goto target _ => target

/-- The changes the case makes on the counters. -/
def qcaseUpdates (c : QCase) : List QUpdate :=
  match c.action with
  | .halt _ => []
  | .goto _ updates => updates

/--
The clauses of the rule of a case of an instruction: the removal of the
internal transition of the instruction, the insertion of the one that leads to
the target of the case, and, when the case goes on, the materialisation of the
internal transition of the target.
-/
def qcaseClauses (M : QMachine) (i : QInstr) (c : QCase) : List Clause :=
  let pat := patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test)
  let val := qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c)
  let target := qcaseTarget c
  match c.action with
  | .halt _ => [removal pat, insertion (insInternal i.name target val)]
  | .goto _ _ => [removal pat, insertion (insInternal i.name target val),
                 insertion (insInternal target target val)]

/--
The rule of a case of an instruction: the rule matches the internal
transition of the instruction when the case applies, rewrites it so that it
leads to the next state, and materialises the internal transition of that
next state.
-/
def qcaseRule (M : QMachine) (i : QInstr) (c : QCase) : Rule :=
  let pat := patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test)
  rule pat (qcaseClauses M i c)

/-- The rules of the cases of an instruction, in order. -/
def qinstrRules (M : QMachine) (i : QInstr) : List Rule :=
  i.cases.map (fun c => qcaseRule M i c)

/-- The rules of the instructions of the machine, in order. -/
def qmachineRules (M : QMachine) : List Rule :=
  M.instrs.flatMap (fun i => qinstrRules M i)

/--
The rules of the encoded program: the rules of the loading phase, and then
the rules of the cases of the instructions of the machine, in order.
-/
def literalRules (M : QMachine) : List Rule :=
  [qloadRule M, qmarkerRule M] ++ qmachineRules M

/-- The strategy of the encoded program: the rules of the program, under the
`first` strategy. -/
def literalStrategy (M : QMachine) : Option Strategy :=
  firstStrategy (literalRules M)

/--
The input of the encoded program: a word of `n` symbols of the word, in
unary, followed by the marker that starts the machine.
-/
def literalInput (n : Nat) : List String :=
  List.replicate n loadSymbol ++ [markerName]

end

end Quiver
