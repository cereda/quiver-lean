/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Counter
public import Quiver.Recognize
public import Quiver.Turing
public import Quiver.TuringFaithful
public import Quiver.Unbounded

/-!
# The budget is an artefact: the acceptance of the encoded program does not
# depend on it

The budget of a run has three fields: the fuel of the evaluation of a term,
the fuel of the application of the clauses of the rules, and the number of
transitions the run may follow.  The module `Quiver/Unbounded.lean` shows that
the *termination* of the unbounded computation of the encoded program of a
counter machine does not depend on the budget the run is given.  This module
goes one step further, and shows that the *answer* of that run does not depend
on it either: two budgets in which the machine is encodable give the same
answer, and the answer is the outcome of the computation of the machine.

The module also contrasts the bounded and the unbounded questions.  The
question of whether a run accepts with a given budget is decidable, since the
semantics of the language is executable and the budget is part of its
argument; the question of whether it accepts with *any* number of transitions
is not, for the reduction of the halting problem applies to it as well.
-/

namespace Quiver

@[expose] public section

variable {b b' : Budget}

/-! ## The acceptance of the encoded program does not depend on the budget -/

/--
The encoded program accepts the encoded word with the same answer under every
budget in which the machine is encodable.

The budget is an artefact of the bounded model: the answer of the run of the
encoded program of a machine is the outcome of the computation of the machine,
and not a property of the budget the run is given.  The statement leaves every
field of the budget free, and the answer does not depend on any of them.
-/
theorem CounterMachine.accepts_budgetIndependent (M : CounterMachine)
    (hwf : M.Encodable b) (hb' : M.Encodable b') (w : List String) (r : Bool) :
    (∃ F, acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some r)
      ↔
    (∃ F', acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b'.withMaxSteps F') = some r) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨σs, hcomp, _⟩ := (acceptedResult_eq_some_iff M hwf w F r).mp hF
    refine ⟨w.length + σs.length + 2, ?_⟩
    exact (acceptedResult_eq_some_iff M hb' w (w.length + σs.length + 2) r).mpr
      ⟨σs, hcomp, by omega⟩
  · rintro ⟨F, hF⟩
    obtain ⟨σs, hcomp, _⟩ := (acceptedResult_eq_some_iff M hb' w F r).mp hF
    refine ⟨w.length + σs.length + 2, ?_⟩
    exact (acceptedResult_eq_some_iff M hwf w (w.length + σs.length + 2) r).mpr
      ⟨σs, hcomp, by omega⟩

/--
The encoded program accepts the encoded word exactly when the machine accepts
the word it reads, whatever the budget the run is given.

The budget is a parameter of the statement, and the answer does not depend on
it: the theorem holds of every budget in which the machine is encodable.
-/
theorem CounterMachine.accepts_of_budget (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) :
    (∃ F, acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some true) ↔ M.accepts w := by
  constructor
  · rintro ⟨F, hF⟩
    exact accepts_of_acceptedResult M hwf w F hF
  · rintro ⟨σs, hcomp⟩
    refine ⟨w.length + σs.length + 2, ?_⟩
    exact acceptedResult_of_accepts M hwf w σs hcomp (w.length + σs.length + 2) (by omega)

/--
The encoded program rejects the encoded word exactly when the machine rejects
the word it reads, whatever the budget the run is given.
-/
theorem CounterMachine.rejects_of_budget (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) :
    (∃ F, acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some false) ↔ M.rejects w := by
  constructor
  · rintro ⟨F, hF⟩
    exact rejects_of_acceptedResult M hwf w F hF
  · rintro ⟨σs, hcomp⟩
    refine ⟨w.length + σs.length + 2, ?_⟩
    exact acceptedResult_of_rejects M hwf w σs hcomp (w.length + σs.length + 2) (by omega)

/--
The answer of the run of the encoded program is the outcome of the computation
of the machine: the run answers `true` exactly when the machine accepts, and
`false` exactly when the machine rejects.

The two cases are exclusive, since the machine halts with one outcome or the
other.
-/
theorem CounterMachine.answer_of_budget (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat) (r : Bool)
    (h : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some r) :
    (r = true ∧ M.accepts w) ∨ (r = false ∧ M.rejects w) := by
  obtain ⟨σs, hcomp, _⟩ := (acceptedResult_eq_some_iff M hwf w F r).mp h
  cases r with
  | false => exact Or.inr ⟨rfl, ⟨σs, hcomp⟩⟩
  | true => exact Or.inl ⟨rfl, ⟨σs, hcomp⟩⟩

/-! ## The bounded question is decidable -/

/--
The question of whether the run of a program accepts with a given budget is
decidable.

The semantics of the language is executable, and the budget is part of the
argument of the recognition, so the question is a computation.
-/
def acceptedResult_decidable (input : List String) (m : Automaton)
    (s : Option Strategy) (b : Budget) (r : Bool) :
    Decidable (acceptedResult input m s b = some r) := inferInstance

/-- The decision procedure of the bounded question. -/
def boundedDecide (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (r : Bool) : Bool :=
  decide (acceptedResult input m s b = some r)

/--
The decision procedure of the bounded question is correct: it says exactly
when the run of the program accepts with the given budget.
-/
theorem boundedDecide_correct (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (r : Bool) :
    boundedDecide input m s b r = true ↔ acceptedResult input m s b = some r := by
  simp [boundedDecide]

/-! ## The unbounded question is not decidable -/

/--
A procedure that decides whether the unbounded computation of a program
terminates.

The budget the procedure is given is the budget of the program, with the
number of transitions it may follow left free: the procedure says whether the
run terminates with some choice of that number.
-/
structure UnboundedDecider where
  /-- The procedure: it says whether the unbounded computation of a program
  terminates. -/
  decide : List String → Automaton → Option Strategy → Budget → Bool
  /-- The procedure is sound and complete: it says exactly when the unbounded
  computation of the program terminates. -/
  correct : ∀ (input : List String) (m : Automaton) (s : Option Strategy) (b : Budget),
    decide input m s b = true ↔ UnboundedTerminates b input m s

/--
The procedure the decision procedure of the unbounded termination gives for
the halting problem for counter machines.
-/
def UnboundedDecider.haltingDecide (d : UnboundedDecider) : CounterMachine → Nat → Bool :=
  fun M n =>
    d.decide (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M) (encodeStrategy M)
      (M.budget 0)

/--
A decision procedure for the unbounded termination decides the halting problem
for counter machines.

The budget the procedure is given is the budget the encoding of the machine
needs, and the machine is well formed, so the theorem of the simulation
applies.
-/
theorem UnboundedDecider.decidesHalting (d : UnboundedDecider) :
    DecidesHalting d.haltingDecide := by
  intro M hwf n
  have h := d.correct (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M)
    (encodeStrategy M) (M.budget 0)
  have h' := unbounded_simulation M (M.budget 0)
    (CounterMachine.encodableBudget hwf 0) (List.replicate n loadSymbol)
  have hlen : (List.replicate n loadSymbol).length = n := by simp
  rw [hlen] at h'
  exact h.trans h'

/--
The unbounded termination of a program is undecidable, provided the halting
problem for counter machines is undecidable.

The question is the one of the predicate `UnboundedTerminates`: whether the
run of the program terminates with some number of transitions.  It is the
question the paper asks, and it is undecidable even when the number of
transitions is the only part of the budget that is left free.
-/
theorem no_unbounded_decider
    (hcounter : ∀ d : CounterMachine → Nat → Bool, ¬ DecidesHalting d) :
    ¬ ∃ d : UnboundedDecider, DecidesHalting d.haltingDecide := by
  rintro ⟨d, hd⟩
  exact hcounter d.haltingDecide hd

end

end Quiver
