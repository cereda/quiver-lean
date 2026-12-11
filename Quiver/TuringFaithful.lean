/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Turing

/-!
# The converse of the simulation theorem

This module proves the converse of the theorem of Turing-completeness of the
paper: the outcome of the encoded program is the outcome of the machine.

The forward half is in `Quiver.Turing`; this module mirrors it.  The proof
follows the run of the encoded program backwards: the loading phase is forced,
the marker is forced, the machine phase is forced, and the chain of the
configurations the machine goes through is the chain the run reads off the
automaton.

The module also gives the semantics of a counter machine on a word: the
machine reads a word in unary, and the length of the word is the number it
reads in its first counter.
-/

namespace Quiver

@[expose] public section

/-
The budget of the run.

The theorems of this module hold for every budget: the budget is a parameter
of the simulation, and not a constant of it.
-/
variable {b : Budget}

/-! ## Small helpers -/

/-- A pair is the pair of its components. -/
theorem pair_eta {α : Type _} {β : Type _} (p : α × β) : p = (p.1, p.2) := by
  cases p; rfl

/-- A pair of pairs is the pair of the components of its components. -/
theorem pair_eta4 {α : Type _} {β : Type _} {γ : Type _} {δ : Type _}
    (p : α × β × γ × δ) : p = (p.1, p.2.1, p.2.2.1, p.2.2.2) := by
  cases p with
  | mk a rest =>
      cases rest with
      | mk b rest2 =>
          cases rest2 with
          | mk c d => rfl

/-! ## The word a counter machine reads -/

/--
The machine accepts the word when it halts accepting after reading it.

The word is read in unary: the length of the word is the number the machine
reads in its first counter.
-/
def CounterMachine.accepts (M : CounterMachine) (w : List String) : Prop :=
  ∃ σs, Computation M true (loadedConfig M w.length) σs

/--
The machine rejects the word when it halts rejecting after reading it.
-/
def CounterMachine.rejects (M : CounterMachine) (w : List String) : Prop :=
  ∃ σs, Computation M false (loadedConfig M w.length) σs

/-! ## The rules that do not fire -/

/--
None of the rules of a list of instructions fires when the machine is at an
instruction the list does not have.

The rules of the instruction at the index `i` of the list match the internal
transition of the machine only when the machine carries the instruction `i`,
and the hypothesis says that it carries none of them.
-/
theorem fireOnce_machineRulesFrom_none (M : CounterMachine) (i : Nat) (instrs : List Instr)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : ∀ (j : Nat) (instr : Instr), nth instrs j = some instr → i + j ≠ σ.state) :
    fireOnce (machineRulesFrom M i instrs) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  induction instrs generalizing i with
  | nil =>
      simp only [machineRulesFrom, fireOnce]
  | cons instr₀ rest ih =>
      have h0 : σ.state ≠ i := by
        intro heq
        exact hstate 0 instr₀ rfl (by omega)
      have hnone := instructionRules_none (b := b) M i instr₀ σbase σ dst st hlen h0
      have hrest : ∀ (j : Nat) (instr : Instr), nth rest j = some instr →
          (i + 1) + j ≠ σ.state := by
        intro j instr hj heq
        exact hstate (j + 1) instr (by simp only [nth]; exact hj) (by omega)
      have htail := ih (i + 1) hrest
      rw [machineRulesFrom, fireOnce_append]
      rw [hnone]
      exact htail

/--
None of the rules of the machine fires when the machine is at an instruction
it does not have.
-/
theorem fireOnce_machineRules_none (M : CounterMachine) (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hnone : nth M.instrs σ.state = none) :
    fireOnce (machineRules M) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  have hstate : ∀ (j : Nat) (instr : Instr), nth M.instrs j = some instr → j ≠ σ.state := by
    intro j instr hj heq
    rw [heq] at hj
    rw [hnone] at hj
    cases hj
  have h := fireOnce_machineRulesFrom_none (b := b) M 0 M.instrs σbase σ dst st hlen (by simpa using hstate)
  simpa [machineRules] using h

/-! ## The step of the machine -/

/--
The step of the encoded program at the internal transition of the machine
changes nothing when the machine is at an instruction it does not have: no
rule fires, and the run follows the transition it found.
-/
theorem step_machine_none (M : CounterMachine) (σbase σ : Config) (dst : String)
    (hlen : σ.counters.length = M.counterCount)
    (hnone : nth M.instrs σ.state = none) :
    ∃ (tr : Trace),
      step machineName .internal (runShape σbase σ dst) (encodeStrategy M) b
        = ⟨some dst, runShape σbase σ dst, tr⟩ := by
  have hloadnone := tryFireRule_loadRule_none (b := b) M σ dst machineName σbase
  have hnone' := fireOnce_machineRules_none (b := b) M σbase σ dst machineName hlen hnone
  have henc : fireOnce (encodeRules M) (subject (machineTransition σ dst)) machineName
      (runShape σbase σ dst) b = none := by
    rw [encodeRules, fireOnce_append]
    simp only [fireOnce]
    rw [hloadnone]
    exact hnone'
  have hres : rewriteStep .first defaultMaxIterations (encodeRules M)
      (subject (machineTransition σ dst)) machineName (runShape σbase σ dst) b
      = ⟨runShape σbase σ dst, false, false, []⟩ := by
    simp only [rewriteStep, henc]
  refine ⟨[traceStep machineName .internal (machineTransition σ dst)] ++ [traceNoRule], ?_⟩
  simp only [step]
  rw [lookup_runShape_internal σbase σ dst]
  simp only [encodeStrategy, hres]
  rfl

/--
The machine steps when it is at an instruction that is not a halt.
-/
theorem step_of_instr (M : CounterMachine) (σ : Config) (instr : Instr)
    (hinstr : nth M.instrs σ.state = some instr)
    (hnothalt : ∀ accepts, instr ≠ .halt accepts) :
    M.step σ = some (instrSuccConfig instr σ) := by
  cases instr with
  | inc c target =>
      simp [CounterMachine.step, hinstr, instrSuccConfig]
  | dec c zeroTarget nonzeroTarget =>
      by_cases hzero : counterAt σ.counters c = 0
      · simp [CounterMachine.step, hinstr, instrSuccConfig, hzero]
      · have hpos : 0 < counterAt σ.counters c := by omega
        have hle : 1 ≤ counterAt σ.counters c := by omega
        obtain ⟨n, hn⟩ : ∃ n, n + 1 = counterAt σ.counters c := by
          obtain ⟨n, hn'⟩ := Nat.le.dest hle
          exact ⟨n, by omega⟩
        simp [CounterMachine.step, hinstr, instrSuccConfig, hn.symm]
  | halt accepts => exact absurd rfl (hnothalt accepts)

/--
The machine halts when it is at a halt instruction.
-/
theorem halt_of_instr (M : CounterMachine) (σ : Config) (accepts : Bool)
    (hinstr : nth M.instrs σ.state = some (.halt accepts)) :
    M.halt σ = some accepts := by
  simp [CounterMachine.halt, hinstr]

/-! ## The converse of the simulation of the machine -/

/--
The closure of the state of the machine follows a chain of the configurations
of the machine.

This is the converse of `closeInternally_machine`: when the closure of the
state of the machine ends, the chain of the configurations it followed is the
chain of a computation of the machine, the closure ends in the accepting or in
the rejecting state, according to the outcome of the computation, and the
automaton it leaves behind is the one of the last configuration of the
computation.
-/
theorem closeInternally_machine_converse (M : CounterMachine) (hwf : M.Encodable b)
    (σbase : Config) (σ : Config) (g : Nat)
    (hlen : σ.counters.length = M.counterCount)
    {g' : Nat} {state' : String} {m' : Automaton} {tr' : Trace}
    (h : closeInternally g machineName (runShape σbase σ machineName) (encodeStrategy M) b
        = some (g', state', m', tr')) :
    ∃ (accepts : Bool) (σs : List Config),
      Computation M accepts σ σs ∧
      state' = (if accepts then acceptName else rejectName) ∧
      m' = runShape σbase (lastConfig σs) state' ∧
      σs.length + 1 ≤ g := by
  induction g generalizing σ g' state' m' tr' with
  | zero =>
      simp only [closeInternally] at h
      cases h
  | succ fuel ih =>
      by_cases hinstr : ∃ (instr : Instr), nth M.instrs σ.state = some instr
      · obtain ⟨instr, hinstr'⟩ := hinstr
        by_cases hhalt : ∃ (accepts : Bool), nth M.instrs σ.state = some (.halt accepts)
        · -- the machine is at a halt instruction: it halts
          obtain ⟨accepts, hinstr''⟩ := hhalt
          have hinstrEq : instr = .halt accepts := Option.some.inj (hinstr'.symm.trans hinstr'')
          subst instr
          have hhalt' : M.halt σ = some accepts := halt_of_instr M σ accepts hinstr''
          have hdst : instrSuccState (.halt accepts)
              = if accepts then acceptName else rejectName := by
            simp [instrSuccState]
          have hsucc : instrSuccConfig (.halt accepts) σ = σ := by
            simp [instrSuccConfig]
          obtain ⟨tr0, hstep0⟩ := step_machine M σbase σ machineName hwf hlen hinstr'
          have hstep : step machineName .internal (runShape σbase σ machineName) (encodeStrategy M) b
              = ⟨some (if accepts then acceptName else rejectName),
                  runShape σbase σ (if accepts then acceptName else rejectName), tr0⟩ := by
            rw [hstep0, hsucc, hdst]
          have hne : (if accepts then acceptName else rejectName) ≠ machineName := by
            cases accepts <;> simp [acceptName, rejectName, machineName]
          have hnext : lookup (runShape σbase σ (if accepts then acceptName else rejectName))
              (if accepts then acceptName else rejectName) .internal = none :=
            lookup_runShape_internal_none σbase σ (if accepts then acceptName else rejectName)
              (if accepts then acceptName else rejectName) hne
          rw [closeInternally_unfold fuel machineName (runShape σbase σ machineName)
              (encodeStrategy M) (machineTransition σ machineName)
              (if accepts then acceptName else rejectName)
              (runShape σbase σ (if accepts then acceptName else rejectName)) tr0
              (lookup_runShape_internal σbase σ machineName) hstep] at h
          cases fuel with
          | zero =>
              simp only [closeInternally] at h
              cases h
          | succ fuel' =>
              have hnone := closeInternally_none (b := b) (Nat.succ fuel')
                (if accepts then acceptName else rejectName)
                (runShape σbase σ (if accepts then acceptName else rejectName))
                (encodeStrategy M) hnext (by omega)
              rw [hnone] at h
              simp only at h
              have hval : (Nat.succ fuel', (if accepts then acceptName else rejectName),
                  runShape σbase σ (if accepts then acceptName else rejectName), tr0 ++ [])
                  = (g', state', m', tr') := Option.some.inj h
              have hstateeq : (if accepts then acceptName else rejectName) = state' :=
                congrArg (fun p : Nat × String × Automaton × Trace => p.2.1) hval
              have hmeq : runShape σbase σ (if accepts then acceptName else rejectName) = m' :=
                congrArg (fun p : Nat × String × Automaton × Trace => p.2.2.1) hval
              refine ⟨accepts, [σ], Computation.halt hhalt', ?_, ?_, ?_⟩
              · rw [hstateeq]
              · rw [← hmeq]
                simp only [lastConfig]
                rw [← hstateeq]
              · have hlen1 : ([σ] : List Config).length = 1 := by simp
                omega
        · -- the machine is not at a halt instruction: it steps
          have hnot : ∀ accepts, instr ≠ .halt accepts := by
            intro accepts heq
            refine hhalt ⟨accepts, ?_⟩
            rw [hinstr', heq]
          have hM : M.step σ = some (instrSuccConfig instr σ) :=
            step_of_instr M σ instr hinstr' hnot
          have hst : instrSuccState instr = machineName := by
            cases instr with
            | inc c target => simp [instrSuccState]
            | dec c zeroTarget nonzeroTarget => simp [instrSuccState]
            | halt accepts => exact absurd rfl (hnot accepts)
          obtain ⟨tr0, hstep0⟩ := step_machine M σbase σ machineName hwf hlen hinstr'
          have hstep : step machineName .internal (runShape σbase σ machineName) (encodeStrategy M) b
              = ⟨some machineName, runShape σbase (instrSuccConfig instr σ) machineName, tr0⟩ := by
            rw [hstep0, hst]
          have hlen' : (instrSuccConfig instr σ).counters.length = M.counterCount := by
            exact (instrSuccConfig_counters_length instr σ).trans hlen
          rw [closeInternally_unfold fuel machineName (runShape σbase σ machineName)
              (encodeStrategy M) (machineTransition σ machineName) machineName
              (runShape σbase (instrSuccConfig instr σ) machineName) tr0
              (lookup_runShape_internal σbase σ machineName) hstep] at h
          cases hrec : closeInternally fuel machineName
              (runShape σbase (instrSuccConfig instr σ) machineName) (encodeStrategy M) b with
          | none =>
              simp only [hrec] at h
              cases h
          | some v =>
              simp only [hrec] at h
              have hval : (v.1, v.2.1, v.2.2.1, tr0 ++ v.2.2.2) = (g', state', m', tr') :=
                Option.some.inj h
              have hstateeq : v.2.1 = state' :=
                congrArg (fun p : Nat × String × Automaton × Trace => p.2.1) hval
              have hmeq : v.2.2.1 = m' :=
                congrArg (fun p : Nat × String × Automaton × Trace => p.2.2.1) hval
              have hrec' : closeInternally fuel machineName
                  (runShape σbase (instrSuccConfig instr σ) machineName) (encodeStrategy M) b
                  = some (v.1, v.2.1, v.2.2.1, v.2.2.2) :=
                hrec.trans (congrArg some (pair_eta4 v))
              obtain ⟨accepts, σs, hcomp, hstate'', hm'', hlen''⟩ :=
                ih (instrSuccConfig instr σ) hlen' hrec'
              have hrest : σs ≠ [] := hcomp.ne_nil
              have hlast : lastConfig (instrSuccConfig instr σ :: σs) = lastConfig σs := by
                rw [lastConfig_cons _ σs hrest]
              refine ⟨accepts, instrSuccConfig instr σ :: σs, Computation.step hM hcomp, ?_, ?_, ?_⟩
              · rw [← hstateeq]
                exact hstate''
              · rw [← hmeq, hlast]
                rw [← hstateeq]
                exact hm''
              · have hlen1 : (instrSuccConfig instr σ :: σs).length = σs.length + 1 := by simp
                omega
      · -- the machine is at an instruction it does not have: it does not move
        have hnone : nth M.instrs σ.state = none := by
          cases hn : nth M.instrs σ.state with
          | none => rfl
          | some instr => exact absurd ⟨instr, hn⟩ hinstr
        obtain ⟨tr0, hstep0⟩ := step_machine_none (b := b) M σbase σ machineName hlen hnone
        have hstep : step machineName .internal (runShape σbase σ machineName) (encodeStrategy M) b
            = ⟨some machineName, runShape σbase σ machineName, tr0⟩ := by
          rw [hstep0]
        rw [closeInternally_unfold fuel machineName (runShape σbase σ machineName)
            (encodeStrategy M) (machineTransition σ machineName) machineName
            (runShape σbase σ machineName) tr0
            (lookup_runShape_internal σbase σ machineName) hstep] at h
        cases hrec : closeInternally fuel machineName (runShape σbase σ machineName)
            (encodeStrategy M) b with
        | none =>
            simp only [hrec] at h
            cases h
        | some v =>
            simp only [hrec] at h
            have hrec' : closeInternally fuel machineName (runShape σbase σ machineName)
                (encodeStrategy M) b = some (v.1, v.2.1, v.2.2.1, v.2.2.2) :=
              hrec.trans (congrArg some (pair_eta4 v))
            obtain ⟨accepts, σs, hcomp, hstate'', hm'', hlen''⟩ := ih σ hlen hrec'
            -- the machine cannot move: the computation is impossible
            have hhaltnone : M.halt σ = none := by
              simp [CounterMachine.halt, hnone]
            have hstepnone : M.step σ = none := by
              simp [CounterMachine.step, hnone]
            exfalso
            cases hcomp with
            | halt hh =>
                rw [hhaltnone] at hh
                cases hh
            | step hh _ =>
                rw [hstepnone] at hh
                cases hh

/-! ## The accepting states of the automaton of the run -/

/--
The accepting state of the automaton of the run is the accepting state of the
machine.
-/
theorem memString_runShape_accepting (σbase σ : Config) (dst : String) (x : String) :
    memString x (runShape σbase σ dst).accepting = (x == acceptName) := by
  simp [memString, runShape, encodedAutomaton, Automaton.accepting, acceptName]

/-! ## The converse of the loading phase -/

/-- The length of the counters does not change while the input is read. -/
theorem loadCountersN_length (cs : List Nat) (n : Nat) :
    (loadCountersN n cs).length = cs.length := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
      have h1 : loadCountersN (Nat.succ n) cs = loadCountersN n (loadCounters cs) := rfl
      rw [h1, ih]
      simp [loadCounters, counterSet_length]

/--
The converse of `recognizeLoop_load`: when the run reads a word of loading
symbols, it reads them one at a time, and the first counter of the machine
grows by one at every symbol.

The budget of the run loses one unit at every symbol of the input.
-/
theorem recognizeLoop_load_converse (M : CounterMachine) (hwf : M.Encodable b)
    (n F : Nat) (rest : List String) (cs : List Nat)
    (hlen : cs.length = M.counterCount)
    (accepted : Bool) (tr : Trace)
    (hfin : recognizeLoop F (List.replicate n loadSymbol ++ rest) loadName
        (loadAutomatonOf M cs) (encodeStrategy M) b = some (accepted, tr)) :
    ∃ (tr' : Trace),
      recognizeLoop (F - n) rest loadName
        (loadAutomatonOf M (loadCountersN n cs)) (encodeStrategy M) b = some (accepted, tr') := by
  induction n generalizing F cs accepted tr with
  | zero =>
      have h0 : loadCountersN 0 cs = cs := rfl
      rw [h0]
      simp only [Nat.sub_zero]
      rw [List.replicate_zero, List.nil_append] at hfin
      exact ⟨tr, hfin⟩
  | succ n ih =>
      cases F with
      | zero =>
          simp only [recognizeLoop] at hfin
          cases hfin
      | succ f =>
          have hrep : List.replicate (Nat.succ n) loadSymbol ++ rest
              = loadSymbol :: (List.replicate n loadSymbol ++ rest) := by
            simp [List.replicate_succ, List.cons_append]
          rw [hrep] at hfin
          simp only [recognizeLoop] at hfin
          obtain ⟨tr1, hstep⟩ := step_load M hwf cs hlen
          rw [hstep] at hfin
          simp only at hfin
          cases f with
          | zero =>
              simp only [closeInternally] at hfin
              cases hfin
          | succ f' =>
              have hclose := closeInternally_load (b := b) M (loadCounters cs) (Nat.succ f')
                (encodeStrategy M) (by omega)
              rw [hclose] at hfin
              simp only at hfin
              have hlen1 : (loadCounters cs).length = M.counterCount := by
                rw [loadCounters, counterSet_length cs 0 (counterAt cs 0 + 1)]
                exact hlen
              cases hrec : recognizeLoop (Nat.succ f')
                  (List.replicate n loadSymbol ++ rest) loadName
                  (loadAutomatonOf M (loadCounters cs)) (encodeStrategy M) b with
              | none =>
                  simp only [hrec] at hfin
                  cases hfin
              | some v =>
                  simp only [hrec] at hfin
                  have hval := Option.some.inj hfin
                  have ha : v.1 = accepted := congrArg Prod.fst hval
                  have hrec' : recognizeLoop (Nat.succ f')
                      (List.replicate n loadSymbol ++ rest) loadName
                      (loadAutomatonOf M (loadCounters cs)) (encodeStrategy M) b
                      = some (v.1, v.2) :=
                    hrec.trans (congrArg some (pair_eta v))
                  obtain ⟨tr2, hfin'⟩ := ih (Nat.succ f') (loadCounters cs) hlen1 v.1 v.2 hrec'
                  refine ⟨tr2, ?_⟩
                  have hsub : Nat.succ (Nat.succ f') - Nat.succ n = Nat.succ f' - n := by
                    omega
                  rw [hsub]
                  have hcn : loadCountersN (Nat.succ n) cs = loadCountersN n (loadCounters cs) := rfl
                  rw [hcn]
                  rw [← ha]
                  exact hfin'

/-! ## The converse of the marker -/

/--
The recognition of the empty input: the run comes to rest where it is, and
the input is accepted when that state is accepting.
-/
theorem recognizeLoop_nil_eq (fuel : Nat) (state : String) (m : Automaton)
    (s : Option Strategy) (accepted : Bool) (tr : Trace)
    (h : recognizeLoop fuel [] state m s b = some (accepted, tr)) :
    1 ≤ fuel ∧ accepted = memString state m.accepting := by
  cases fuel with
  | zero =>
      simp only [recognizeLoop] at h
      cases h
  | succ f =>
      refine ⟨by omega, ?_⟩
      simp only [recognizeLoop] at h
      have hval := Option.some.inj h
      have hm : memString state m.accepting = accepted := congrArg Prod.fst hval
      exact hm.symm

/--
The converse of `recognizeLoop_marker`: when the run reads the marker, the
machine runs, and the outcome of the run is the outcome of the machine.

The budget of the run loses one unit at the marker, and the rest of it is the
budget of the machine.
-/
theorem recognizeLoop_marker_converse (M : CounterMachine) (hwf : M.Encodable b)
    (F : Nat) (cs : List Nat) (hlen : cs.length = M.counterCount)
    (accepted : Bool) (tr : Trace)
    (hfin : recognizeLoop F [markerName] loadName (loadAutomatonOf M cs)
        (encodeStrategy M) b = some (accepted, tr)) :
    ∃ (accepts : Bool) (σs : List Config),
      Computation M accepts ⟨M.start, cs⟩ σs ∧
      accepted = accepts ∧
      σs.length + 1 ≤ F - 1 := by
  cases F with
  | zero =>
      simp only [recognizeLoop] at hfin
      cases hfin
  | succ f =>
      simp only [recognizeLoop] at hfin
      obtain ⟨trm, hstep⟩ := step_marker (b := b) M cs
      rw [hstep] at hfin
      simp only at hfin
      cases f with
      | zero =>
          simp only [closeInternally] at hfin
          cases hfin
      | succ f' =>
          cases hrec : closeInternally (Nat.succ f') machineName (loadAutomatonOf M cs)
              (encodeStrategy M) b with
          | none =>
              simp only [hrec] at hfin
              cases hfin
          | some v =>
              simp only [hrec] at hfin
              cases hrec2 : recognizeLoop v.1 [] v.2.1 v.2.2.1 (encodeStrategy M) b with
              | none =>
                  simp only [hrec2] at hfin
                  cases hfin
              | some w =>
                  simp only [hrec2] at hfin
                  have hval := Option.some.inj hfin
                  have ha : w.1 = accepted := congrArg Prod.fst hval
                  have hrec2' : recognizeLoop v.1 [] v.2.1 v.2.2.1 (encodeStrategy M) b
                      = some (w.1, w.2) :=
                    hrec2.trans (congrArg some (pair_eta w))
                  have hnil := recognizeLoop_nil_eq v.1 v.2.1 v.2.2.1 (encodeStrategy M)
                    w.1 w.2 hrec2'
                  have hrec' : closeInternally (Nat.succ f') machineName (loadAutomatonOf M cs)
                      (encodeStrategy M) b = some (v.1, v.2.1, v.2.2.1, v.2.2.2) :=
                    hrec.trans (congrArg some (pair_eta4 v))
                  have hconv := closeInternally_machine_converse M hwf ⟨M.start, cs⟩ ⟨M.start, cs⟩
                    (Nat.succ f') hlen hrec'
                  obtain ⟨accepts, σs, hcomp, hstate', hm', hlen'⟩ := hconv
                  have hmem : memString v.2.1 v.2.2.1.accepting = accepts := by
                    rw [hstate', hm']
                    cases accepts <;>
                      simp [memString_runShape_accepting, acceptName, rejectName]
                  refine ⟨accepts, σs, hcomp, ?_, ?_⟩
                  · rw [← ha, hnil.2]
                    exact hmem
                  · omega

/-! ## The converse of the theorem of Turing-completeness -/

/--
The converse of the theorem of Turing-completeness: the outcome of the encoded
program is the outcome of the machine.

The encoded program reads the word in unary, so the machine it runs is the
machine that reads the length of the word.
-/
theorem acceptedResult_some_imp_computation (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat) (accepts : Bool)
    (h : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some accepts) :
    ∃ (σs : List Config),
      Computation M accepts (loadedConfig M w.length) σs ∧
      w.length + σs.length + 2 ≤ F := by
  unfold acceptedResult at h
  have hmax : (b.withMaxSteps F).maxSteps = F := rfl
  cases F with
  | zero =>
      unfold recognize at h
      rw [hmax] at h
      simp only [recognizeAux] at h
      cases h
  | succ f =>
      have hwfF : M.Encodable (b.withMaxSteps (Nat.succ f)) := hwf.withMaxSteps _
      have hrec : ∃ (tr : Trace),
          recognize (encodeInput w) (loadAutomaton M) (encodeStrategy M)
              (b.withMaxSteps (Nat.succ f))
            = some (accepts, tr) := by
        cases hrec : recognize (encodeInput w) (loadAutomaton M) (encodeStrategy M)
            (b.withMaxSteps (Nat.succ f)) with
        | none =>
            rw [hrec] at h
            unfold Option.map at h
            simp at h
        | some v =>
            rw [hrec] at h
            unfold Option.map at h
            have ha : v.1 = accepts := by
              simpa only [Option.some.injEq] using h
            have hrec' : recognize (encodeInput w) (loadAutomaton M) (encodeStrategy M)
                (b.withMaxSteps (Nat.succ f)) = some (v.1, v.2) :=
              hrec.trans (congrArg some (pair_eta v))
            refine ⟨v.2, ?_⟩
            rw [← ha]
      obtain ⟨tr, hrec⟩ := hrec
      have hlen : (List.replicate M.counterCount 0).length = M.counterCount := by simp
      have hauto : loadAutomaton M = loadAutomatonOf M (List.replicate M.counterCount 0) := rfl
      have hstart : (loadAutomaton M).start = loadName := by
        rw [hauto, loadAutomatonOf, runShape_eq]
        rfl
      unfold recognize at hrec
      rw [hmax] at hrec
      rw [hstart] at hrec
      simp only [recognizeAux] at hrec
      rw [hauto] at hrec
      rw [closeInternally_load (b := b.withMaxSteps (Nat.succ f)) M
        (List.replicate M.counterCount 0) (Nat.succ f)
        (encodeStrategy M) (by omega)] at hrec
      simp only at hrec
      rw [encodeInput] at hrec
      cases hrec2 : recognizeLoop (Nat.succ f)
          (List.replicate w.length loadSymbol ++ [markerName]) loadName
          (loadAutomatonOf M (List.replicate M.counterCount 0)) (encodeStrategy M)
          (b.withMaxSteps (Nat.succ f)) with
      | none =>
          simp only [hrec2] at hrec
          cases hrec
      | some v =>
          simp only [hrec2] at hrec
          have hval := Option.some.inj hrec
          have ha : v.1 = accepts := congrArg Prod.fst hval
          have hrec' : recognizeLoop (Nat.succ f)
              (List.replicate w.length loadSymbol ++ [markerName]) loadName
              (loadAutomatonOf M (List.replicate M.counterCount 0)) (encodeStrategy M)
              (b.withMaxSteps (Nat.succ f))
              = some (v.1, v.2) :=
            hrec2.trans (congrArg some (pair_eta v))
          obtain ⟨tr2, hload⟩ := recognizeLoop_load_converse
            (b := b.withMaxSteps (Nat.succ f)) M hwfF w.length (Nat.succ f) [markerName]
            (List.replicate M.counterCount 0) hlen v.1 v.2 hrec'
          have hlen2 : (loadCountersN w.length (List.replicate M.counterCount 0)).length
              = M.counterCount := by
            rw [loadCountersN_length]
            exact hlen
          obtain ⟨accepts', σs, hcomp, hacc, hlen'⟩ :=
            recognizeLoop_marker_converse (b := b.withMaxSteps (Nat.succ f)) M hwfF
              (Nat.succ f - w.length)
              (loadCountersN w.length (List.replicate M.counterCount 0)) hlen2 v.1 tr2 hload
          have hcfg : ⟨M.start, loadCountersN w.length (List.replicate M.counterCount 0)⟩
              = loadedConfig M w.length := by
            rw [loadCountersN_loaded M hwf.wellFormed w.length]
            rfl
          rw [← hacc] at hcomp
          rw [ha] at hcomp
          rw [hcfg] at hcomp
          refine ⟨σs, hcomp, ?_⟩
          omega

/--
The theorem of Turing-completeness of the paper, in full: the encoded
program accepts the encoded word exactly when the machine accepts the word it
reads.

The word is read in unary: the machine reads the length of the word.
-/
theorem acceptedResult_eq_some_iff (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat) (accepts : Bool) :
    acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some accepts
      ↔ ∃ (σs : List Config),
          Computation M accepts (loadedConfig M w.length) σs ∧
          w.length + σs.length + 2 ≤ F := by
  constructor
  · intro h
    exact acceptedResult_some_imp_computation M hwf w F accepts h
  · rintro ⟨σs, hcomp, hF⟩
    have henc : encodeInput (List.replicate w.length loadSymbol) = encodeInput w := by
      simp [encodeInput]
    rw [← henc]
    exact acceptedResult_of_computation M hwf w.length accepts σs hcomp F hF

/--
The encoded program accepts the word when the machine accepts it.
-/
theorem acceptedResult_of_accepts (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (σs : List Config)
    (hcomp : Computation M true (loadedConfig M w.length) σs)
    (F : Nat) (hF : w.length + σs.length + 2 ≤ F) :
    acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      (b.withMaxSteps F) = some true := by
  have henc : encodeInput (List.replicate w.length loadSymbol) = encodeInput w := by
    simp [encodeInput]
  rw [← henc]
  exact acceptedResult_of_computation M hwf w.length true σs hcomp F hF

/--
The encoded program rejects the word when the machine rejects it.
-/
theorem acceptedResult_of_rejects (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (σs : List Config)
    (hcomp : Computation M false (loadedConfig M w.length) σs)
    (F : Nat) (hF : w.length + σs.length + 2 ≤ F) :
    acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
      (b.withMaxSteps F) = some false := by
  have henc : encodeInput (List.replicate w.length loadSymbol) = encodeInput w := by
    simp [encodeInput]
  rw [← henc]
  exact acceptedResult_of_computation M hwf w.length false σs hcomp F hF

/--
The machine accepts the word when the encoded program accepts it.
-/
theorem accepts_of_acceptedResult (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat)
    (h : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some true) :
    M.accepts w := by
  obtain ⟨σs, hcomp, _⟩ := acceptedResult_some_imp_computation M hwf w F true h
  exact ⟨σs, hcomp⟩

/--
The machine rejects the word when the encoded program rejects it.
-/
theorem rejects_of_acceptedResult (M : CounterMachine) (hwf : M.Encodable b)
    (w : List String) (F : Nat)
    (h : acceptedResult (encodeInput w) (loadAutomaton M) (encodeStrategy M)
        (b.withMaxSteps F) = some false) :
    M.rejects w := by
  obtain ⟨σs, hcomp, _⟩ := acceptedResult_some_imp_computation M hwf w F false h
  exact ⟨σs, hcomp⟩

end

end Quiver
