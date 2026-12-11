/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Counter
public import Quiver.Recognize
public import Quiver.Turing
public import Quiver.TuringFaithful

/-!
# The number of transitions the run of the encoded program needs

The simulation of a counter machine is not merely correct: it is *efficient*.
The run of the encoded program of a machine follows one transition per symbol
of the word, one transition for the marker that starts the machine, and one
internal transition per instruction of the machine, and two more besides.

This module states the two halves of that bound.  The first says that the run
of the encoded program accepts the encoded word when it is allowed that many
transitions; the second says that a run that accepts within a given number of
transitions yields a computation of the machine that fits in that number.
-/

namespace Quiver

@[expose] public section

variable {b : Budget}

/-! ## The number of transitions the run needs -/

/--
The run of the encoded program of a machine accepts the encoded word when it
is allowed one transition per symbol of the word, one for the marker, and one
per instruction of the computation.

The computation of the machine is the chain of its configurations, and the
number of transitions the run needs is the length of that chain, plus the
length of the word, plus two.
-/
theorem CounterMachine.steps_suffice (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (σs : List Config)
    (hcomp : Computation M true (loadedConfig M w.length) σs) :
    acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      (b.withMaxSteps (w.length + σs.length + 2)) = some true := by
  refine (acceptedResult_eq_some_iff M hwf w (w.length + σs.length + 2) true).mpr
    ⟨σs, hcomp, by omega⟩

/--
The run of the encoded program of a machine rejects the encoded word when it
is allowed one transition per symbol of the word, one for the marker, and one
per instruction of the computation.
-/
theorem CounterMachine.steps_suffice_reject (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (σs : List Config)
    (hcomp : Computation M false (loadedConfig M w.length) σs) :
    acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      (b.withMaxSteps (w.length + σs.length + 2)) = some false := by
  refine (acceptedResult_eq_some_iff M hwf w (w.length + σs.length + 2) false).mpr
    ⟨σs, hcomp, by omega⟩

/--
A run of the encoded program that accepts within a given number of
transitions yields a computation of the machine that fits in that number.

The converse of `CounterMachine.steps_suffice`: the number of transitions the
run needs is the length of the computation of the machine, plus the length of
the word, plus two.
-/
theorem CounterMachine.steps_needed (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat) (accepts : Bool)
    (h : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some accepts) :
    ∃ (σs : List Config),
      Computation M accepts (loadedConfig M w.length) σs ∧
      w.length + σs.length + 2 ≤ F :=
  acceptedResult_some_imp_computation M hwf w F accepts h

/--
The number of transitions the run of the encoded program needs is the length
of the computation of the machine, plus the length of the word, plus two.

The theorem is the conjunction of the two halves: the run needs that many
transitions, and it does not need more, for the computation it follows.
-/
theorem CounterMachine.steps_bound (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (σs : List Config)
    (hcomp : Computation M true (loadedConfig M w.length) σs) :
    (acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps (w.length + σs.length + 2)) = some true)
      ∧
    (∀ (F : Nat) (σs' : List Config),
      Computation M true (loadedConfig M w.length) σs' →
      w.length + σs'.length + 2 ≤ F →
      acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some true) := by
  refine ⟨CounterMachine.steps_suffice M hwf w σs hcomp, ?_⟩
  intro F σs' hcomp' hF
  exact (acceptedResult_eq_some_iff M hwf w F true).mpr ⟨σs', hcomp', hF⟩

end

end Quiver
