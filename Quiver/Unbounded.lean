/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Automaton
public import Quiver.Recognize
public import Quiver.Counter
public import Quiver.Turing
public import Quiver.TuringFaithful

/-!
# The unbounded computation of a program, and the undecidability of its
termination

The interpreter is a bounded model of the language: the budget of the section
"Fuel" of the language reference bounds every run.  The bound is an artifact of
the implementation, and not a property of the language, and this module makes
that explicit.

The module gives the termination of the *unbounded* computation of a program,
the reduction of the halting problem for counter machines to the termination
problem for Quiver programs, and the consequence: a decision procedure for
the termination of Quiver programs would decide the halting problem for
counter machines.

The last step of the argument is the classical theorem of Minsky, that the
halting problem for counter machines is undecidable.  The formalisation does
not reprove that theorem; it takes it as a hypothesis, and it shows that the
termination problem for Quiver programs is at least as hard as it.

The hypothesis is stated for the *well formed* machines: the machines that
have at least one counter, and whose instructions use only the counters they
have.  That form of the theorem of Minsky follows from the usual one, for
every counter machine is simulated by a machine with a bounded number of
counters.

The theorems of the module have no condition on the budget of the run: the
budget of the bounded model is an artefact of the formalisation, and the
theorem of Turing-completeness is stated for the budget the encoding of the
machine needs, which the module `Quiver/Counter.lean` names
`CounterMachine.budget`.  The termination of the *unbounded* computation is
the definition `Terminates`, and it says that the run terminates with every
budget whose fuels are above the thresholds that the program needs; the
thresholds are a condition on the program, and not on the machine it encodes.
-/

namespace Quiver

@[expose] public section

/--
The unbounded computation of a program on an input terminates when some
bounded computation of it terminates.

The budget of the interpreter is an artifact of the implementation: the
unbounded computation of a program terminates exactly when a computation of it
fits in a budget.  The definition below is the one the formalisation uses;
the correspondence with the termination of the machine is the theorem
`unbounded_simulation`.

The budget is a parameter: the run is given the budget of the program, with
the number of transitions it may follow left free, and the definition says
that some choice of that number makes the run terminate.
-/
def UnboundedTerminates (b : Budget) (input : List String) (m : Automaton)
    (s : Option Strategy) : Prop :=
  ∃ (F : Nat) (r : Bool), acceptedResult input m s (b.withMaxSteps F) = some r

/--
The unbounded computation of a program on an input terminates when the run
terminates with every budget whose fuels are above the thresholds that the
program needs.

This is the notion of the termination of the paper: the budget of the
interpreter is an artifact, and the computation of the program terminates or
it does not, independently of the budget it is given.  The definition says
that there are two thresholds — one for the fuel of the evaluation and one for
the fuel of the rewriting — beyond which the run terminates, whatever the
number of transitions it may follow.

The definition cannot say that *every* budget makes the run terminate: a
budget whose fuel of the rewriting is too small keeps the rules of the program
from firing, and the run of a program whose rules do not fire may well not
terminate.  The thresholds are what the artefact of the model costs, and they
are a condition on the program, and not on the machine it encodes.
-/
def Terminates (input : List String) (m : Automaton) (s : Option Strategy) : Prop :=
  ∃ (E R : Nat), ∀ (b : Budget), b.evalFuel ≥ E → b.rewriteFuel ≥ R →
    ∃ (F : Nat) (r : Bool), acceptedResult input m s (b.withMaxSteps F) = some r

/-- The machine halts on the word of `n` symbols when it reaches a halting
configuration, accepting or rejecting. -/
def CounterMachine.halts (M : CounterMachine) (n : Nat) : Prop :=
  ∃ (b : Bool) (σs : List Config), Computation M b (loadedConfig M n) σs

/--
The unbounded computation of the encoded program terminates exactly when the
machine halts.

This is the reduction of the halting problem for counter machines to the
termination problem for Quiver programs: the program of the theorem is the
encoding of the machine, and the word of the theorem is the word the machine
reads, in unary, followed by the marker.

The machine has to be *encodable*: its counters have to fit in the budget of
the evaluator of the model.  This is a condition of the model, and not of the
machine; the module `Quiver/Counter.lean` names it
`CounterMachine.FitsBudget`.

The budget is a parameter of the theorem: the theorem holds for every budget
in which the machine is encodable.  The theorem `turing_completeness` is the
same statement without a condition on the budget of the run: the budget the
encoding of the machine needs is enough, and it is the budget the theorem
uses.
-/
theorem unbounded_simulation (M : CounterMachine) (b : Budget) (hwf : M.Encodable b)
    (w : List String) :
    UnboundedTerminates b (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      ↔ M.halts w.length := by
  constructor
  · rintro ⟨F, r, h⟩
    obtain ⟨σs, hcomp, _⟩ := acceptedResult_some_imp_computation M hwf w F r h
    exact ⟨r, σs, hcomp⟩
  · rintro ⟨r, σs, hcomp⟩
    have henc : encodeInput (List.replicate w.length loadSymbol) = encodeInput w := by
      simp [encodeInput]
    refine ⟨w.length + σs.length + 2, r, ?_⟩
    rw [← henc]
    exact acceptedResult_of_computation M hwf w.length r σs hcomp
      (w.length + σs.length + 2) (by omega)

/--
The unbounded computation of the encoded program terminates exactly when the
machine halts, and the statement has no condition on the budget of the run.

This is the theorem of Turing-completeness of the paper, in the form that the
formalisation gives it: the program is the encoding of the machine, the word
is the word the machine reads, in unary, followed by the marker, and the
computation of the program terminates exactly when the machine halts.

The budget of the run is not a hypothesis of the theorem: it is the budget the
encoding of the machine needs, `CounterMachine.budget`, and the only part of
it that the theorem leaves free is the number of transitions the run may
follow.  The thresholds of the definition of `Terminates` are the fuels of
that budget.
-/
theorem turing_completeness (M : CounterMachine) (hwf : M.WellFormed)
    (w : List String) :
    Terminates (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      ↔ M.halts w.length := by
  constructor
  · rintro ⟨E, R, h⟩
    -- the budget of the machine is large enough for the thresholds
    let b : Budget := { evalFuel := max E (M.counterCount + 8)
                        rewriteFuel := max R 4
                        maxSteps := 0 }
    have hE : b.evalFuel ≥ E := by simp [b]; omega
    have hR : b.rewriteFuel ≥ R := by simp [b]; omega
    obtain ⟨F, r, hF⟩ := h b hE hR
    have hsim : UnboundedTerminates b (encodeInput w) (loadAutomaton M)
        (encodeStrategy M) ↔ M.halts w.length :=
      unbounded_simulation M b ⟨hwf, ⟨by simp [b]; omega, by simp [b]; omega⟩⟩ w
    exact hsim.mp ⟨F, r, hF⟩
  · rintro ⟨r, σs, hcomp⟩
    refine ⟨M.counterCount + 8, 4, ?_⟩
    intro b he hr
    have hsim : UnboundedTerminates b (encodeInput w) (loadAutomaton M)
        (encodeStrategy M) ↔ M.halts w.length :=
      unbounded_simulation M b ⟨hwf, ⟨he, hr⟩⟩ w
    have hterm : UnboundedTerminates b (encodeInput w) (loadAutomaton M)
        (encodeStrategy M) := hsim.mpr ⟨r, σs, hcomp⟩
    obtain ⟨F, r', hF⟩ := hterm
    exact ⟨F, r', hF⟩

/--
The encoded program accepts the encoded word exactly when the machine accepts
the word it reads.

This is the theorem of Turing-completeness of the paper, in its form about
the acceptance of the word: the machine reads the word in unary.
-/
theorem turing_completeness_accepts (M : CounterMachine) (hwf : M.WellFormed) (w : List String) :
    (∃ (F : Nat), acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (M.budget F) = some true) ↔ M.accepts w := by
  constructor
  · rintro ⟨F, h⟩
    have hmax : (M.budget 0).withMaxSteps F = M.budget F := M.budget_withMaxSteps F
    rw [← hmax] at h
    exact accepts_of_acceptedResult M (CounterMachine.encodableBudget hwf 0) w F h
  · rintro ⟨σs, hcomp⟩
    refine ⟨w.length + σs.length + 2, ?_⟩
    have hmax : (M.budget 0).withMaxSteps (w.length + σs.length + 2)
        = M.budget (w.length + σs.length + 2) := M.budget_withMaxSteps _
    rw [← hmax]
    exact acceptedResult_of_accepts M (CounterMachine.encodableBudget hwf 0) w σs hcomp
      (w.length + σs.length + 2) (by omega)

/--
A decision procedure for the termination of the unbounded computation of a
Quiver program.
-/
structure TerminationDecider where
  /-- The procedure: it says whether the unbounded computation of a program
  terminates. -/
  decide : List String → Automaton → Option Strategy → Bool
  /-- The procedure is sound and complete: it says exactly when the unbounded
  computation of the program terminates. -/
  correct : ∀ (input : List String) (m : Automaton) (s : Option Strategy),
    decide input m s = true ↔ Terminates input m s

/-- The procedure the decision procedure of the termination gives for the
halting problem for counter machines. -/
def TerminationDecider.haltingDecide (d : TerminationDecider) : CounterMachine → Nat → Bool :=
  fun M n =>
    d.decide (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M) (encodeStrategy M)

/--
A procedure decides the halting problem for counter machines when it says
exactly when the machine halts.  The machines are the well formed ones: they
have at least one counter, and their instructions use only the counters they
have.

The restriction to the well formed machines is not a restriction on the
problem: every counter machine is simulated by a well formed machine with a
bounded number of counters, so a procedure that decided the halting of the
well formed machines would decide the halting of every machine.
-/
def DecidesHalting (d : CounterMachine → Nat → Bool) : Prop :=
  ∀ (M : CounterMachine) (_hwf : M.WellFormed) (n : Nat),
    d M n = true ↔ M.halts n

/--
A decision procedure for the termination of Quiver programs decides the
halting problem for counter machines.
-/
theorem TerminationDecider.decidesHalting (d : TerminationDecider) :
    DecidesHalting d.haltingDecide := by
  intro M hwf n
  have h := d.correct (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M)
    (encodeStrategy M)
  have h' := turing_completeness M hwf (List.replicate n loadSymbol)
  have hlen : (List.replicate n loadSymbol).length = n := by simp
  rw [hlen] at h'
  exact h.trans h'

/--
The termination problem for Quiver programs is undecidable, provided the
halting problem for counter machines is undecidable.

The hypothesis is the classical theorem of Minsky, in the form that the
halting problem is undecidable for the well formed machines: the machines that
have at least one counter, and whose instructions use only the counters they
have.  That form of the theorem follows from Minsky's: every counter machine
is simulated by a machine with a bounded number of counters, so a decider for
the halting of the well formed machines would decide the halting of every
machine.

The formalisation shows that the termination problem for Quiver programs is
at least as hard as the halting problem for counter machines: a decision
procedure for the former gives one for the latter.
-/
theorem termination_undecidable
    (hcounter : ∀ d : CounterMachine → Nat → Bool, ¬ DecidesHalting d) :
    ¬ ∃ d : TerminationDecider, DecidesHalting d.haltingDecide := by
  rintro ⟨d, hd⟩
  exact hcounter d.haltingDecide hd

end

end Quiver
