/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Nondet
public import Quiver.Turing
public import Quiver.TuringFaithful
public import Quiver.Unbounded

/-!
# The adequacy of the non-deterministic mode

The reference implementation has two modes of recognition, and the
non-deterministic one follows every transition that leaves the state the run
is at, and not only the first one.  The module `Quiver/Nondet.lean` shows
that the two modes agree when the automaton of the run is *functional*, that
is, when at most one of its transitions leaves the state the run is at.

This module applies that theorem to the encoded program of a counter machine.
The automaton of the encoded program has three transitions, and they leave
three different states: the loading state leaves two transitions, on two
different labels, and the state of the machine leaves one.  The automaton is
therefore functional at every state the run of the encoded program reaches,
and the two modes agree.

The invariant of the run is the predicate `EncodedRun`: it says that the run
is either in the loading phase, or in the phase of the machine, and that the
automaton of the run is the one of the encoded program at the configuration
the run is at.

The theorem of the module is `acceptedResultNondet_eq_some_iff`: the
non-deterministic recognition of the encoded program accepts the encoded word
exactly when the machine accepts the word it reads.
-/

namespace Quiver

@[expose] public section

variable {b : Budget}

/-! ## The names of the states of the encoded program -/

/-- The name of the loading state is not the name of the state of the
machine. -/
theorem loadName_ne_machineName : loadName ≠ machineName := by
  simp [loadName, machineName]

/-- The name of the state of the machine is not the name of the loading
state. -/
theorem machineName_ne_loadName : machineName ≠ loadName := by
  simp [machineName, loadName]

/-- The name of the loading state is not the name of the accepting state. -/
theorem loadName_ne_acceptName : loadName ≠ acceptName := by
  simp [loadName, acceptName]

/-- The name of the state of the machine is not the name of the accepting
state. -/
theorem machineName_ne_acceptName : machineName ≠ acceptName := by
  simp [machineName, acceptName]

/-- The name of the loading state is not the name of the rejecting state. -/
theorem loadName_ne_rejectName : loadName ≠ rejectName := by
  simp [loadName, rejectName]

/-- The name of the state of the machine is not the name of the rejecting
state. -/
theorem machineName_ne_rejectName : machineName ≠ rejectName := by
  simp [machineName, rejectName]

/-- The marker is not the symbol of the loading phase. -/
theorem markerName_ne_loadSymbol : markerName ≠ loadSymbol := by
  simp [markerName, loadSymbol]

/-! ## The lookups of the automaton of the encoded program -/

/--
The lookup of the automaton of the encoded program finds nothing at a state
that is neither the loading state nor the state of the machine.
-/
theorem lookup_runShape_none (σbase σ : Config) (dst : String) (x : String) (label : Label)
    (hx1 : loadName ≠ x) (hx2 : machineName ≠ x) :
    lookup (runShape σbase σ dst) x label = none := by
  simp [runShape, encodedAutomaton, lookup, Automaton.transitions, machineTransition, hx1, hx2]

/--
The lookup of the automaton of the encoded program finds nothing at the state
of the machine, on a symbol: the only transition that leaves the state of the
machine is the internal one.
-/
theorem lookup_runShape_machine_none (σbase σ : Config) (dst : String) (l : String) :
    lookup (runShape σbase σ dst) machineName (.symbol l) = none := by
  simp [runShape, encodedAutomaton, lookup, Automaton.transitions, machineTransition,
    loadName_ne_machineName]

/--
The lookup of the automaton of the loading phase finds nothing on a symbol
that is neither the symbol of the loading phase nor the marker.
-/
theorem lookup_loadAutomatonOf_none (M : CounterMachine) (cs : List Nat) (l : String)
    (h1 : loadSymbol ≠ l) (h2 : markerName ≠ l) :
    lookup (loadAutomatonOf M cs) loadName (.symbol l) = none := by
  simp [loadAutomatonOf, runShape, encodedAutomaton, lookup, Automaton.transitions,
    machineTransition, machineName_ne_loadName, h1, h2]

/-! ## The functional automaton of the encoded program -/

/-- The automaton of the encoded program is functional at the loading state:
the two transitions that leave it carry two different labels. -/
theorem functionalAt_runShape_load (σbase σ : Config) (dst : String) :
    Automaton.functionalAt (runShape σbase σ dst) loadName := by
  intro label
  cases label with
  | internal => simp [runShape_eq, Automaton.transitions, machineName_ne_loadName]
  | symbol l =>
      by_cases hl : loadSymbol = l
      · subst hl
        simp [runShape_eq, Automaton.transitions, machineName_ne_loadName,
          markerName_ne_loadSymbol]
      · by_cases hm : markerName = l
        · subst hm
          simp [runShape_eq, Automaton.transitions, machineName_ne_loadName, hl]
        · simp [runShape_eq, Automaton.transitions, machineName_ne_loadName, hl, hm]

/-- The automaton of the encoded program is functional at the state of the
machine: the only transition that leaves it is the internal one. -/
theorem functionalAt_runShape_machine (σbase σ : Config) (dst : String) :
    Automaton.functionalAt (runShape σbase σ dst) machineName := by
  intro label
  cases label with
  | internal => simp [runShape_eq, Automaton.transitions, loadName_ne_machineName]
  | symbol l => simp [runShape_eq, Automaton.transitions, loadName_ne_machineName]

/-- The automaton of the encoded program is functional at the accepting state:
no transition leaves it. -/
theorem functionalAt_runShape_accept (σbase σ : Config) (dst : String) :
    Automaton.functionalAt (runShape σbase σ dst) acceptName := by
  intro label
  simp [runShape_eq, Automaton.transitions, loadName_ne_acceptName, machineName_ne_acceptName]

/-- The automaton of the encoded program is functional at the rejecting state:
no transition leaves it. -/
theorem functionalAt_runShape_reject (σbase σ : Config) (dst : String) :
    Automaton.functionalAt (runShape σbase σ dst) rejectName := by
  intro label
  simp [runShape_eq, Automaton.transitions, loadName_ne_rejectName, machineName_ne_rejectName]

/-! ## The invariant of the run -/

/--
The invariant of the run of the encoded program: the run is either in the
loading phase, or in the phase of the machine.

In the loading phase, the run is at the loading state, and the automaton of
the run is the one of the loading phase, at the counters it has read.

In the phase of the machine, the automaton of the run is the one of the
encoded program, at the configuration the machine is at, the target of the
internal transition is one of the three states of the machine, and the run is
at one of them.
-/
def EncodedRun (M : CounterMachine) (st : String) (m : Automaton) : Prop :=
  (∃ (cs : List Nat), cs.length = M.counterCount ∧ st = loadName ∧
      m = loadAutomatonOf M cs)
  ∨ (∃ (σbase σ : Config) (dst : String),
      σ.counters.length = M.counterCount ∧ m = runShape σbase σ dst ∧
      (dst = machineName ∨ dst = acceptName ∨ dst = rejectName) ∧
      (st = machineName ∨ st = acceptName ∨ st = rejectName))

/-- The automaton of the run of the encoded program is functional at the state
the run is at. -/
theorem encodedRun_functional (M : CounterMachine) :
    ∀ (st : String) (m : Automaton), EncodedRun M st m → Automaton.functionalAt m st := by
  intro st m h
  rcases h with hload | h
  · obtain ⟨cs, hlen, hst, hm⟩ := hload
    subst hst
    subst hm
    exact functionalAt_runShape_load ⟨M.start, cs⟩ ⟨M.start, cs⟩ machineName
  · obtain ⟨σbase, σ, dst, hlen, hm, hdst, hst⟩ := h
    subst hm
    rcases hst with hst | hst | hst
    · subst hst
      exact functionalAt_runShape_machine σbase σ dst
    · subst hst
      exact functionalAt_runShape_accept σbase σ dst
    · subst hst
      exact functionalAt_runShape_reject σbase σ dst

/-- The state the run of the encoded program reaches when the machine
executes the given instruction is one of the three states of the machine. -/
theorem instrSuccState_mem (instr : Instr) :
    instrSuccState instr = machineName ∨ instrSuccState instr = acceptName ∨
      instrSuccState instr = rejectName := by
  cases instr with
  | inc c target => exact Or.inl rfl
  | dec c zeroTarget nonzeroTarget => exact Or.inl rfl
  | halt accepts =>
      cases accepts with
      | false => exact Or.inr (Or.inr rfl)
      | true => exact Or.inr (Or.inl rfl)

/--
The step of the run of the encoded program keeps the invariant: the run
follows the transition it finds, and the automaton it has after the step is
the one of the encoded program at the configuration the run is at.
-/
theorem encodedRun_preserved (M : CounterMachine) (hwf : M.Encodable b) :
    ∀ (st : String) (m : Automaton) (label : Label) (t : Transition),
      EncodedRun M st m → lookup m st label = some t →
      ∃ (next : String) (m' : Automaton) (tr : Trace),
        EncodedRun M next m' ∧ step st label m (encodeStrategy M) b = ⟨some next, m', tr⟩ := by
  intro st m label t hrun hlook
  rcases hrun with hload | h
  · -- the run is in the loading phase
    obtain ⟨cs, hlen, hst, hm⟩ := hload
    subst hst
    subst hm
    cases label with
    | internal =>
        -- the loading state has no internal transition
        have hn : lookup (loadAutomatonOf M cs) loadName .internal = none := by
          rw [loadAutomatonOf]
          exact lookup_runShape_internal_none ⟨M.start, cs⟩ ⟨M.start, cs⟩ machineName loadName
            (by simp [loadName, machineName])
        rw [hn] at hlook
        simp at hlook
    | symbol l =>
        by_cases hl : loadSymbol = l
        · -- the run reads a symbol of the input
          subst hl
          obtain ⟨tr, hstep⟩ := step_load M hwf cs hlen
          refine ⟨loadName, loadAutomatonOf M (loadCounters cs), tr, ?_, hstep⟩
          refine Or.inl ⟨loadCounters cs, ?_, rfl, rfl⟩
          rw [loadCounters, counterSet_length cs 0 (counterAt cs 0 + 1)]
          exact hlen
        · by_cases hm : markerName = l
          · -- the marker starts the machine
            subst hm
            obtain ⟨tr, hstep⟩ := step_marker M cs
            refine ⟨machineName, loadAutomatonOf M cs, tr, ?_, hstep⟩
            refine Or.inr ⟨⟨M.start, cs⟩, ⟨M.start, cs⟩, machineName, ?_, rfl, ?_, ?_⟩
            · exact hlen
            · exact Or.inl rfl
            · exact Or.inl rfl
          · -- there is no other symbol
            have hn : lookup (loadAutomatonOf M cs) loadName (.symbol l) = none :=
              lookup_loadAutomatonOf_none M cs l hl hm
            rw [hn] at hlook
            simp at hlook
  · -- the run is in the phase of the machine
    obtain ⟨σbase, σ, dst, hlen, hm, hdst, hst⟩ := h
    subst hm
    rcases hst with hst | hst | hst
    · -- the run is at the state of the machine
      subst hst
      cases label with
      | internal =>
          cases hn : nth M.instrs σ.state with
          | none =>
              -- the machine is at an instruction it does not have
              obtain ⟨tr, hstep⟩ := step_machine_none M σbase σ dst hlen hn
              refine ⟨dst, runShape σbase σ dst, tr, ?_, hstep⟩
              refine Or.inr ⟨σbase, σ, dst, hlen, rfl, hdst, hdst⟩
          | some instr =>
              -- the machine executes the instruction it is at
              obtain ⟨tr, hstep⟩ := step_machine M σbase σ dst hwf hlen hn
              refine ⟨instrSuccState instr,
                runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), tr, ?_, hstep⟩
              refine Or.inr ⟨σbase, instrSuccConfig instr σ, instrSuccState instr, ?_, rfl, ?_, ?_⟩
              · exact (instrSuccConfig_counters_length instr σ).trans hlen
              · exact instrSuccState_mem instr
              · exact instrSuccState_mem instr
      | symbol l =>
          -- the state of the machine has no transition on a symbol
          have hn : lookup (runShape σbase σ dst) machineName (.symbol l) = none :=
            lookup_runShape_machine_none σbase σ dst l
          rw [hn] at hlook
          simp at hlook
    · -- the run is at the accepting state
      subst hst
      have hn : lookup (runShape σbase σ dst) acceptName label = none :=
        lookup_runShape_none σbase σ dst acceptName label loadName_ne_acceptName
          machineName_ne_acceptName
      rw [hn] at hlook
      simp at hlook
    · -- the run is at the rejecting state
      subst hst
      have hn : lookup (runShape σbase σ dst) rejectName label = none :=
        lookup_runShape_none σbase σ dst rejectName label loadName_ne_rejectName
          machineName_ne_rejectName
      rw [hn] at hlook
      simp at hlook

/-- The invariant of the run of the encoded program holds along the run. -/
theorem encodedRun_invariant (M : CounterMachine) (hwf : M.Encodable b) :
    RunInvariant (EncodedRun M) (encodeStrategy M) b :=
  { functional := encodedRun_functional M
    preserved := encodedRun_preserved M hwf }

/-! ## The beginning of the run -/

/-- The automaton of the encoded program is the automaton of the loading phase
with the counters the machine starts at. -/
theorem loadAutomaton_eq_loadAutomatonOf (M : CounterMachine) :
    loadAutomaton M = loadAutomatonOf M (List.replicate M.counterCount 0) := rfl

/-- The invariant of the run holds at the beginning of the run of the encoded
program: the run is in the loading phase, and the automaton it has is the
automaton of the encoded program. -/
theorem encodedRun_initial (M : CounterMachine) :
    EncodedRun M (loadAutomaton M).start (loadAutomaton M) := by
  refine Or.inl ⟨List.replicate M.counterCount 0, ?_, ?_, ?_⟩
  · simp
  · rfl
  · rw [loadAutomaton_eq_loadAutomatonOf]

/-! ## The result of the non-deterministic recognition -/

/--
The result of the non-deterministic recognition of an input, without the trace.

It is the counterpart of `acceptedResult`, for the non-deterministic mode of
the interpreter.
-/
def acceptedResultNondet (input : List String) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : Option Bool :=
  (recognizeNondet input m s b).map Prod.fst

/--
The two modes of the interpreter agree on the encoded program: the
non-deterministic recognition of the encoded program is the deterministic
recognition of it, trace included.

The automaton of the encoded program is functional at every state the run
reaches, and that is what the invariant `EncodedRun` says.
-/
theorem acceptedResultNondet_eq_recognize (M : CounterMachine) (hwf : M.Encodable b)
    (input : List String) (F : Nat) :
    acceptedResultNondet input (loadAutomaton M) (encodeStrategy M) (b.withMaxSteps F)
      = acceptedResult input (loadAutomaton M) (encodeStrategy M) (b.withMaxSteps F) := by
  have hinv : RunInvariant (EncodedRun M) (encodeStrategy M) (b.withMaxSteps F) :=
    encodedRun_invariant M (CounterMachine.Encodable.withMaxSteps F hwf)
  have hrec : recognizeNondet input (loadAutomaton M) (encodeStrategy M) (b.withMaxSteps F)
      = recognize input (loadAutomaton M) (encodeStrategy M) (b.withMaxSteps F) :=
    recognizeNondet_eq_recognize hinv input (loadAutomaton M) (encodedRun_initial M)
  unfold acceptedResultNondet acceptedResult
  rw [hrec]

/-! ## The adequacy of the non-deterministic mode -/

/--
The non-deterministic recognition of the encoded program accepts the encoded
word exactly when the machine accepts the word it reads.

This is the theorem of Turing-completeness of the paper, in the
non-deterministic mode of the interpreter.
-/
theorem acceptedResultNondet_eq_some_iff (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat) (accepts : Bool) :
    acceptedResultNondet (encodeInput w) (loadAutomaton M) (encodeStrategy M) (b.withMaxSteps F)
        = some accepts
      ↔ ∃ (σs : List Config),
          Computation M accepts (loadedConfig M w.length) σs ∧
          w.length + σs.length + 2 ≤ F := by
  rw [acceptedResultNondet_eq_recognize M hwf (encodeInput w) F]
  exact acceptedResult_eq_some_iff M hwf w F accepts

/--
The unbounded computation of the encoded program terminates in the
non-deterministic mode exactly when the machine halts.
-/
def UnboundedTerminatesNondet (b : Budget) (input : List String) (m : Automaton)
    (s : Option Strategy) : Prop :=
  ∃ (F : Nat) (r : Bool), acceptedResultNondet input m s (b.withMaxSteps F) = some r

/--
The unbounded computation of the encoded program terminates in the
non-deterministic mode exactly when the machine halts.

The two modes of the interpreter agree on the encoded program, and the module
`Quiver/Unbounded.lean` shows that the termination of the encoded program is
the halting of the machine.
-/
theorem unbounded_simulation_nondet (M : CounterMachine) (b : Budget) (hwf : M.Encodable b)
    (w : List String) :
    UnboundedTerminatesNondet b (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      ↔ M.halts w.length := by
  constructor
  · rintro ⟨F, r, h⟩
    have h' : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some r := by
      rw [← acceptedResultNondet_eq_recognize M hwf (encodeInput w) F]
      exact h
    obtain ⟨σs, hcomp, _⟩ := acceptedResult_some_imp_computation M hwf w F r h'
    exact ⟨r, σs, hcomp⟩
  · rintro ⟨r, σs, hcomp⟩
    have henc : encodeInput (List.replicate w.length loadSymbol) = encodeInput w := by
      simp [encodeInput]
    refine ⟨w.length + σs.length + 2, r, ?_⟩
    rw [← henc]
    rw [acceptedResultNondet_eq_recognize M hwf (encodeInput (List.replicate w.length loadSymbol))
      (w.length + σs.length + 2)]
    exact acceptedResult_of_computation M hwf w.length r σs hcomp
      (w.length + σs.length + 2) (by omega)

/--
The unbounded computation of a program terminates in the non-deterministic
mode when the run terminates with every budget whose fuels are above the
thresholds that the program needs.
-/
def TerminatesNondet (input : List String) (m : Automaton) (s : Option Strategy) : Prop :=
  ∃ (E R : Nat), ∀ (b : Budget), b.evalFuel ≥ E → b.rewriteFuel ≥ R →
    ∃ (F : Nat) (r : Bool), acceptedResultNondet input m s (b.withMaxSteps F) = some r

/--
The unbounded computation of the encoded program terminates in the
non-deterministic mode exactly when the machine halts, and the statement has
no condition on the budget of the run.

This is the theorem of Turing-completeness of the paper, in the
non-deterministic mode of the interpreter.
-/
theorem turing_completeness_nondet (M : CounterMachine) (hwf : M.WellFormed)
    (w : List String) :
    TerminatesNondet (encodeInput w) (loadAutomaton M) (encodeStrategy M)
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
    have hsim : UnboundedTerminatesNondet b (encodeInput w) (loadAutomaton M)
        (encodeStrategy M) ↔ M.halts w.length :=
      unbounded_simulation_nondet M b ⟨hwf, ⟨by simp [b]; omega, by simp [b]; omega⟩⟩ w
    exact hsim.mp ⟨F, r, hF⟩
  · rintro ⟨r, σs, hcomp⟩
    refine ⟨M.counterCount + 8, 4, ?_⟩
    intro b he hr
    have hsim : UnboundedTerminatesNondet b (encodeInput w) (loadAutomaton M)
        (encodeStrategy M) ↔ M.halts w.length :=
      unbounded_simulation_nondet M b ⟨hwf, ⟨he, hr⟩⟩ w
    have hterm : UnboundedTerminatesNondet b (encodeInput w) (loadAutomaton M)
        (encodeStrategy M) := hsim.mpr ⟨r, σs, hcomp⟩
    obtain ⟨F, r', hF⟩ := hterm
    exact ⟨F, r', hF⟩

/--
The encoded program accepts the encoded word in the non-deterministic mode
exactly when the machine accepts the word it reads.

This is the theorem of Turing-completeness of the paper, in its form about
the acceptance of the word, and in the non-deterministic mode of the
interpreter.
-/
theorem turing_completeness_accepts_nondet (M : CounterMachine) (hwf : M.WellFormed)
    (w : List String) :
    (∃ (F : Nat), acceptedResultNondet (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (M.budget F) = some true) ↔ M.accepts w := by
  constructor
  · rintro ⟨F, h⟩
    have hmax : (M.budget 0).withMaxSteps F = M.budget F := M.budget_withMaxSteps F
    have h' : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (M.budget F) = some true := by
      have h2 := acceptedResultNondet_eq_recognize M (CounterMachine.encodableBudget hwf 0)
        (encodeInput w) F
      rw [← hmax]
      rw [← h2]
      exact h
    exact accepts_of_acceptedResult M (CounterMachine.encodableBudget hwf 0) w F h'
  · rintro ⟨σs, hcomp⟩
    refine ⟨w.length + σs.length + 2, ?_⟩
    have hmax : (M.budget 0).withMaxSteps (w.length + σs.length + 2)
        = M.budget (w.length + σs.length + 2) := M.budget_withMaxSteps _
    rw [← hmax]
    have h2 := acceptedResultNondet_eq_recognize M (CounterMachine.encodableBudget hwf 0)
      (encodeInput w) (w.length + σs.length + 2)
    rw [h2]
    exact acceptedResult_of_accepts M (CounterMachine.encodableBudget hwf 0) w σs hcomp
      (w.length + σs.length + 2) (by omega)

end

end Quiver
