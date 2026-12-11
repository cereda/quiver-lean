/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Literal
public import Quiver.LiteralRun
public import Quiver.Programs

/-!
# The example program of the reference implementation

The program `counter-machine.quiver` of the reference implementation is the
literal scheme applied to the machine that reads a unary number and tells
whether it is even.

This module gives that machine, and checks that the generator of the literal
scheme produces *exactly* the program of the reference implementation: the
automaton, the rules, and the strategy.  The check is by `rfl`, so it is a
check of the program text and not a check of the behaviour.
-/

namespace Quiver

@[expose] public section

/--
The machine of the example is well formed: the cases of `L1` use the first
counter, the cases that go on go to an instruction of the machine, and the
fallback case is the last one.
-/
theorem articleMachine_wellFormedB : QMachine.WellFormedB articleMachine = true := by decide

/-- The machine of the example is well formed. -/
theorem articleMachine_wellFormed : articleMachine.WellFormed :=
  articleMachine_wellFormedB

/--
The automaton the literal scheme gives for the machine of the example is the
automaton of the mapping of `counter-machine.quiver`.
-/
theorem articleMachine_automaton :
    literalAutomaton articleMachine = counterMachineAutomaton := rfl

/--
The rules the literal scheme gives for the machine of the example are the
rules of `counter-machine.quiver`.
-/
theorem articleMachine_rules :
    literalRules articleMachine = counterMachineRules := rfl

/--
The strategy the literal scheme gives for the machine of the example is the
strategy of `counter-machine.quiver`.
-/
theorem articleMachine_strategy :
    literalStrategy articleMachine = firstStrategy counterMachineRules := rfl

/--
The names of the instructions of the machine of the example are named after
the scheme: they are plain names, they are all different, and none of them is
the name of the loading state or of the halting states.
-/
theorem articleMachine_namesOkB : QMachine.NamesOkB articleMachine = true := by
  simp [QMachine.NamesOkB, QMachine.states, qdistinctNamesB, qplainNameB,
    articleMachine, qloadName, acceptName, rejectName]

/--
The machine of the example is well formed for the literal scheme: its
instructions are named after the scheme, and none of them is the name of the
loading state or of the halting states.
-/
theorem articleMachine_literalWellFormedB : QMachine.LiteralWellFormedB articleMachine = true := by
  simp [QMachine.LiteralWellFormedB, articleMachine_wellFormedB, articleMachine_namesOkB]

/-- The machine of the example is well formed for the literal scheme. -/
theorem articleMachine_literalWellFormed : articleMachine.LiteralWellFormed :=
  articleMachine_literalWellFormedB

/--
The program of the reference implementation accepts the word when the machine
of the example accepts it: the run of `counter-machine.quiver` follows the
computation of the machine.
-/
theorem articleMachine_acceptedResult (n : Nat) (accepts : Bool) (σs : List QConfig)
    (hcomp : QComputation articleMachine accepts (articleMachine.initialConfig n) σs)
    (F : Nat) (hF : n + σs.length + 2 ≤ F) :
    acceptedResult (literalInput n) counterMachineAutomaton (firstStrategy counterMachineRules)
      (articleMachine.budget F) = some accepts := by
  rw [← articleMachine_strategy, ← articleMachine_automaton]
  exact acceptedResult_qcomputation articleMachine articleMachine_literalWellFormed n accepts σs
    hcomp F hF

end

end Quiver
