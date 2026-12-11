/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Turing

public import Quiver.TuringFaithful

public meta import Quiver.Turing

/-!
# A worked example of the simulation of a counter machine

This module checks the simulation of a counter machine on a concrete machine:
the machine that accepts the words of even length.

The results are computations: the encoded program is really run, and the
result of the run is compared with the result the machine gives.

The runs of the examples have their own budget: the budget of the distribution,
with a thousand steps.  The budget is a parameter of the semantics, and the
examples show that the theorems hold for it.
-/

namespace Quiver

@[expose] public section

/--
The budget of the runs of the examples: the budget of the distribution, with a
thousand steps.
-/
def exampleBudget : Budget := defaultBudget.withMaxSteps 1000

/--
The machine that accepts the words of even length.

The first counter holds the length of the word.  The machine takes one off it
at a time, and puts one on its second counter; when the first counter is zero
it checks the parity of the second one, and accepts or rejects.
-/
def parityMachine : CounterMachine :=
  { instrs := [ .dec 0 2 1
              , .inc 1 0
              , .dec 1 4 3
              , .dec 1 5 2
              , .halt true
              , .halt false ]
  , start := 0
  , counterCount := 2 }

/-- The machine of even length is well formed. -/
theorem parityMachine_wellFormed : parityMachine.WellFormed := by
  refine ⟨?_, ?_⟩
  · simp [parityMachine]
  · simp [parityMachine, allWellFormed, Instr.WellFormed]

/-- The counters of the machine of even length fit in the budget of the
evaluator. -/
theorem parityMachine_fitsBudget : parityMachine.FitsBudget defaultBudget := by
  simp [parityMachine, CounterMachine.FitsBudget, defaultBudget, defaultEvalFuel,
    defaultRewriteFuel]

/-- The machine of even length can be encoded in the bounded model. -/
theorem parityMachine_encodable : parityMachine.Encodable defaultBudget :=
  ⟨parityMachine_wellFormed, parityMachine_fitsBudget⟩

/-- The encoded program of the machine of even length accepts the empty word,
which has even length. -/
theorem parity_accepts_0 :
    acceptedResult (encodeInput []) (loadAutomaton parityMachine) (encodeStrategy parityMachine)
      exampleBudget = some true := by native_decide

/-- The encoded program of the machine of even length rejects the word of one
symbol, which has odd length. -/
theorem parity_rejects_1 :
    acceptedResult (encodeInput (List.replicate 1 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some false := by native_decide

/-- The encoded program of the machine of even length accepts the word of two
symbols, which has even length. -/
theorem parity_accepts_2 :
    acceptedResult (encodeInput (List.replicate 2 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some true := by native_decide

/-- The encoded program of the machine of even length rejects the word of
three symbols, which has odd length. -/
theorem parity_rejects_3 :
    acceptedResult (encodeInput (List.replicate 3 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some false := by native_decide

/-- The encoded program of the machine of even length accepts the word of
four symbols, which has even length. -/
theorem parity_accepts_4 :
    acceptedResult (encodeInput (List.replicate 4 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some true := by native_decide

/-- The machine of even length halts, accepting, on the word of two symbols:
it takes eight instructions and then halts. -/
theorem parity_runTo_2 :
    parityMachine.runTo 100 (loadedConfig parityMachine 2) = some ⟨true, 9, ⟨4, [0, 0]⟩⟩ := by
  rfl

/--
The simulation theorem, applied to the machine of even length and to the word
of two symbols: the encoded program accepts the encoded word.
-/
theorem parity_simulation_2 :
    acceptedResult (encodeInput (List.replicate 2 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some true := by
  exact acceptedResult_of_runTo parityMachine parityMachine_encodable 2 100
    ⟨true, 9, ⟨4, [0, 0]⟩⟩ parity_runTo_2 1000 (by decide)

/--
The machine of even length rejects the word of one symbol: it takes five
instructions and then halts, rejecting.

The chain of the configurations is the list the computation carries; it starts
at the configuration that follows the first instruction, and it ends at the
configuration the machine halts in.
-/
theorem parity_machine_rejects_1 :
    parityMachine.rejects (List.replicate 1 loadSymbol) := by
  refine ⟨[⟨1, [0, 0]⟩, ⟨0, [0, 1]⟩, ⟨2, [0, 1]⟩, ⟨3, [0, 0]⟩, ⟨5, [0, 0]⟩, ⟨5, [0, 0]⟩], ?_⟩
  simp only [List.length_replicate]
  exact Computation.step (by rfl) (Computation.step (by rfl) (Computation.step (by rfl)
    (Computation.step (by rfl) (Computation.step (by rfl) (Computation.halt (by rfl))))))

/--
The converse of the simulation theorem, applied to the machine of even length
and to the word of one symbol: the encoded program rejects the encoded word,
so the machine rejects the word.
-/
theorem parity_machine_rejects_1_of_program :
    parityMachine.rejects (List.replicate 1 loadSymbol) := by
  apply rejects_of_acceptedResult parityMachine parityMachine_encodable _ 1000
  exact parity_rejects_1

/--
The theorem of Turing-completeness in full, applied to the machine of even
length and to the word of one symbol: the outcome of the encoded program is
the outcome of the machine.
-/
theorem parity_rejects_1_iff :
    acceptedResult (encodeInput (List.replicate 1 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some false
      ↔ ∃ σs, Computation parityMachine false (loadedConfig parityMachine 1) σs
          ∧ 1 + σs.length + 2 ≤ 1000 := by
  exact acceptedResult_eq_some_iff parityMachine parityMachine_encodable
    (List.replicate 1 loadSymbol) 1000 false

/--
The theorem of Turing-completeness in full, applied to the machine of even
length and to the word of two symbols: the outcome of the encoded program is
the outcome of the machine.
-/
theorem parity_accepts_2_iff :
    acceptedResult (encodeInput (List.replicate 2 loadSymbol)) (loadAutomaton parityMachine)
      (encodeStrategy parityMachine) exampleBudget = some true
      ↔ ∃ σs, Computation parityMachine true (loadedConfig parityMachine 2) σs
          ∧ 2 + σs.length + 2 ≤ 1000 := by
  exact acceptedResult_eq_some_iff parityMachine parityMachine_encodable
    (List.replicate 2 loadSymbol) 1000 true

end

end Quiver
