/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Counter
public import Quiver.Turing
public import Quiver.Unbounded
public import Mathlib.Data.Nat.Pairing

/-
# The diagonal argument

This module closes the gap that the module `Quiver/Unbounded.lean` left open.
That module reduces the termination problem for Quiver programs to the halting
problem for counter machines, and then takes Minsky's theorem as a hypothesis.
This module proves the hypothesis.

The proof is the classical diagonal argument, at the level of the counter
machines of the module `Quiver/Counter.lean`: a counter machine is a finite
program, and the argument is the one that says that no program can decide
whether the program of a given code halts on the input that is the code
itself.

The argument has three parts.

* The code of a machine: an injection of the machines into the natural
  numbers, with a decoder that undoes it.  The round trip is what lets the
  argument name the machine it builds.

* The linking of two machines: a machine that runs another one and then goes
  on.  The linking is what lets the argument build a machine out of the
  machine it assumes to exist.

* The contradiction: the linked machine halts exactly when the machine it
  links rejects, and the decoder of the code of the linked machine is the
  linked machine itself.
-/

namespace Quiver

@[expose] public section

/-! ## The code of a machine -/

/--
The code of an instruction.

The first component of the code is the tag of the instruction, and the rest is
the code of its arguments.
-/
def encodeInstr : Instr → Nat
  | .inc c target => Nat.pair 0 (Nat.pair c target)
  | .dec c zeroTarget nonzeroTarget => Nat.pair 1 (Nat.pair c (Nat.pair zeroTarget nonzeroTarget))
  | .halt accepts => Nat.pair 2 (if accepts then 1 else 0)

/-- The instruction of a code, when the code is the code of an instruction. -/
def decodeInstr (n : Nat) : Option Instr :=
  let p := Nat.unpair n
  if p.1 = 0 then
    let q := Nat.unpair p.2
    some (.inc q.1 q.2)
  else if p.1 = 1 then
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    some (.dec q.1 r.1 r.2)
  else if p.1 = 2 then
    match p.2 with
    | 0 => some (.halt false)
    | 1 => some (.halt true)
    | _ => none
  else none

/-- The instruction of a code is the instruction the code is the code of. -/
theorem decodeInstr_encodeInstr (i : Instr) : decodeInstr (encodeInstr i) = some i := by
  cases i with
  | inc c target => simp [decodeInstr, encodeInstr, Nat.unpair_pair]
  | dec c zeroTarget nonzeroTarget => simp [decodeInstr, encodeInstr, Nat.unpair_pair]
  | halt accepts =>
      cases accepts <;> simp [decodeInstr, encodeInstr, Nat.unpair_pair]

/--
The second component of a pair is smaller than the pair, when the first
component is not zero.

This is what lets the decoder of the code of a list of instructions recurse on
the code of the tail.
-/
theorem pair_right_lt {a b : Nat} (ha : 1 ≤ a) : b < Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have hb : 2 ≤ b := by omega
    have h1 : b * 2 ≤ b * b := Nat.mul_le_mul_left b hb
    omega
  · have h2 : 0 < a * a := Nat.mul_pos (by omega) (by omega)
    omega

/--
The code of a list of instructions.

The empty list has the code zero, and the code of a non-empty list is the pair
of the code of its head, increased by one, and the code of its tail.
-/
def encodeInstrs : List Instr → Nat
  | [] => 0
  | i :: is => Nat.pair (encodeInstr i + 1) (encodeInstrs is)

/-- The list of instructions of a code. -/
def decodeInstrs (n : Nat) : List Instr :=
  if (Nat.unpair n).1 = 0 then
    []
  else
    match decodeInstr ((Nat.unpair n).1 - 1) with
    | some i => i :: decodeInstrs (Nat.unpair n).2
    | none => []
termination_by n
decreasing_by
  have h1 : 1 ≤ (Nat.unpair n).1 := by omega
  have h2 : (Nat.unpair n).2 < Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 := pair_right_lt h1
  rw [Nat.pair_unpair n] at h2
  exact h2

/-- The list of instructions of a code is the list the code is the code of. -/
theorem decodeInstrs_encodeInstrs : ∀ (is : List Instr), decodeInstrs (encodeInstrs is) = is
  | [] => by simp [decodeInstrs, encodeInstrs, Nat.unpair_zero]
  | i :: is => by
      simp [decodeInstrs, encodeInstrs, Nat.unpair_pair, decodeInstr_encodeInstr,
        decodeInstrs_encodeInstrs]

/-- The code of a counter machine. -/
def encodeMachine (M : CounterMachine) : Nat :=
  Nat.pair (encodeInstrs M.instrs) (Nat.pair M.start M.counterCount)

/-- The machine of a code. -/
def decodeMachine (n : Nat) : CounterMachine :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  ⟨decodeInstrs p.1, q.1, q.2⟩

/-- The machine of a code is the machine the code is the code of. -/
theorem decodeMachine_encodeMachine (M : CounterMachine) :
    decodeMachine (encodeMachine M) = M := by
  cases M with
  | mk instrs start counterCount =>
      simp [decodeMachine, encodeMachine, Nat.unpair_pair, decodeInstrs_encodeInstrs]

/-! ## The linking of two machines -/

/--
The scratch counter of the linked machine: the counter that follows the
counters of the machine being linked.

The machine being linked never touches it, and it is the counter the jumps of
the linked machine use.
-/
def linkScratch (h : CounterMachine) : Nat := h.counterCount

/-- The state where the linked machine goes when the machine being linked halts
accepting: the run loops forever there. -/
def linkLoop (h : CounterMachine) : Nat := h.instrs.length

/-- The state where the linked machine goes when the machine being linked halts
rejecting: the run halts there. -/
def linkHalt (h : CounterMachine) : Nat := h.instrs.length + 1

/--
The instruction that replaces the halt of an instruction of the machine being
linked: it jumps to the state where the linked machine goes on.

The jump is unconditional: the two targets of the test are the same, and the
scratch counter is zero.
-/
def linkHaltInstr (h : CounterMachine) (accepts : Bool) : Instr :=
  let j := if accepts then linkLoop h else linkHalt h
  .dec (linkScratch h) j j

/-- The instruction of the linked machine that corresponds to an instruction of
the machine being linked. -/
def linkInstr (h : CounterMachine) : Instr → Instr
  | .halt accepts => linkHaltInstr h accepts
  | i => i

/-- The instructions of the machine being linked, with the halts replaced. -/
def linkInstrs (h : CounterMachine) (is : List Instr) : List Instr :=
  is.map (linkInstr h)

/--
The linked machine: the machine being linked, with the halts of its
instructions replaced by jumps to the two states where the run goes on, and with
the two instructions of those states appended.

The linked machine halts exactly when the machine being linked rejects.
-/
def linkMachine (h : CounterMachine) : CounterMachine where
  instrs := linkInstrs h h.instrs ++
    [ .dec (linkScratch h) (linkLoop h) (linkLoop h)
    , .halt true ]
  start := h.start
  counterCount := h.counterCount + 1

/--
The configuration of the linked machine that corresponds to a configuration of
the machine being linked: the same instruction, and the counters of the machine
followed by the scratch counter, which is zero.
-/
def liftConfig (_h : CounterMachine) (σ : Config) : Config :=
  ⟨σ.state, σ.counters ++ [0]⟩

/-- The element of a list at an index is one of the elements of the list. -/
theorem nth_mem {α : Type _} (is : List α) (s : Nat) (i : α) (h : nth is s = some i) :
    i ∈ is := by
  induction is generalizing s i with
  | nil => simp [nth] at h
  | cons x xs ih =>
      cases s with
      | zero =>
          simp [nth] at h
          simp [h]
      | succ n =>
          have h' : nth xs n = some i := by simpa [nth] using h
          have hm : i ∈ xs := ih n i h'
          simp [hm]

/-- The index of an element of a list is smaller than the length of the list. -/
theorem nth_lt_length {α : Type _} (is : List α) (s : Nat) (i : α) (h : nth is s = some i) :
    s < is.length := by
  induction is generalizing s with
  | nil => simp [nth] at h
  | cons x xs ih =>
      cases s with
      | zero => simp [nth] at h; simp
      | succ n =>
          have h' : nth xs n = some i := by simpa [nth] using h
          have hlt := ih n h'
          simp at hlt ⊢
          omega

/-- The element of a list at an index of the first part of a concatenation is
the element of the first part. -/
theorem nth_append_left {α : Type _} (a b : List α) (s : Nat) (h : s < a.length) :
    nth (a ++ b) s = nth a s := by
  induction a generalizing s with
  | nil => simp at h
  | cons x xs ih =>
      cases s with
      | zero => rfl
      | succ n =>
          have h' : n < xs.length := by simp at h; omega
          simpa [nth] using ih n h'

/-- The element of a concatenation at an index of the second part is the
element of the second part. -/
theorem nth_append_right {α : Type _} (a b : List α) (s : Nat) (h : a.length ≤ s) :
    nth (a ++ b) s = nth b (s - a.length) := by
  induction a generalizing s with
  | nil => simp
  | cons x xs ih =>
      cases s with
      | zero => simp at h
      | succ n =>
          have h' : xs.length ≤ n := by simp at h; omega
          simpa [nth] using ih n h'

/-- The value of a counter of the lift of a list of counters is the value of
the counter of the list. -/
theorem counterAt_append : ∀ (cs : List Nat) (c : Nat), c < cs.length →
    counterAt (cs ++ [0]) c = counterAt cs c
  | [], c, h => by simp at h
  | x :: xs, 0, h => rfl
  | x :: xs, n+1, h => by
      have h' : n < xs.length := by simp at h; omega
      simpa [counterAt] using counterAt_append xs n h'

/-- The update of a counter of the lift of a list of counters is the update of
the counter of the list, followed by the scratch counter. -/
theorem counterSet_append : ∀ (cs : List Nat) (c v : Nat), c < cs.length →
    counterSet (cs ++ [0]) c v = counterSet cs c v ++ [0]
  | [], c, v, h => by simp at h
  | x :: xs, 0, v, h => rfl
  | x :: xs, n+1, v, h => by
      have h' : n < xs.length := by simp at h; omega
      simpa [counterSet] using counterSet_append xs n v h'

/-- The scratch counter of the lift of a list of counters is zero. -/
theorem counterAt_append_last (cs : List Nat) : counterAt (cs ++ [0]) cs.length = 0 := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simpa [counterAt] using ih

/-- The step of the machine, when the instruction it is at is known. -/
theorem stepAt_instr (M : CounterMachine) (c : Config) (i : Instr)
    (h : nth M.instrs c.state = some i) :
    M.step c =
      match i with
      | .inc k t => some ⟨t, counterSet c.counters k (counterAt c.counters k + 1)⟩
      | .dec k z nt =>
          match counterAt c.counters k with
          | 0 => some ⟨z, c.counters⟩
          | n+1 => some ⟨nt, counterSet c.counters k n⟩
      | .halt _ => none := by
  cases i with
  | inc k t => simp only [CounterMachine.step, h]
  | dec k z nt => simp only [CounterMachine.step, h]; rfl
  | halt b => simp only [CounterMachine.step, h]

/-- The halt of the machine, when the instruction it is at is known. -/
theorem haltAt_instr (M : CounterMachine) (c : Config) (i : Instr)
    (h : nth M.instrs c.state = some i) :
    M.halt c = match i with | .halt b => some b | _ => none := by
  cases i with
  | inc k t => simp only [CounterMachine.halt, h]
  | dec k z nt => simp only [CounterMachine.halt, h]
  | halt b => simp only [CounterMachine.halt, h]

/--
The state where the linked machine goes when the machine being linked halts
with the given outcome.
-/
def linkJump (h : CounterMachine) (b : Bool) : Nat :=
  if b then linkLoop h else linkHalt h

/-- The instruction of the linked machine that corresponds to an instruction of
the machine being linked. -/
theorem nth_linkInstrs (h : CounterMachine) (is : List Instr) (s : Nat) (i : Instr)
    (hi : nth is s = some i) : nth (is.map (linkInstr h)) s = some (linkInstr h i) := by
  induction is generalizing s with
  | nil => simp [nth] at hi
  | cons j js ih =>
      cases s with
      | zero =>
          have hji : j = i := Option.some.inj hi
          show some (linkInstr h j) = some (linkInstr h i)
          rw [hji]
      | succ n =>
          have hji : nth js n = some i := by simpa [nth] using hi
          show nth (js.map (linkInstr h)) n = some (linkInstr h i)
          exact ih n hji

/-- The instruction of the linked machine at the instruction of the machine
being linked. -/
theorem link_nth_at (h : CounterMachine) (σ : Config) (i : Instr)
    (hi : nth h.instrs σ.state = some i) :
    nth (linkMachine h).instrs σ.state = some (linkInstr h i) := by
  have hlt : σ.state < h.instrs.length := nth_lt_length h.instrs σ.state i hi
  have h1 : nth (linkInstrs h h.instrs) σ.state = some (linkInstr h i) := by
    rw [linkInstrs]
    exact nth_linkInstrs h h.instrs σ.state i hi
  have h2 : nth (linkInstrs h h.instrs ++
      [ .dec (linkScratch h) (linkLoop h) (linkLoop h), .halt true ]) σ.state
      = nth (linkInstrs h h.instrs) σ.state :=
    nth_append_left _ _ _ (by simpa [linkInstrs] using hlt)
  simpa only [linkMachine] using h2.trans h1

/--
The step of the linked machine that corresponds to a step of the machine being
linked.
-/
theorem link_step (h : CounterMachine) (hwf : h.WellFormed) (σ : Config) (σ' : Config)
    (hl : σ.counters.length = h.counterCount) (hs : h.step σ = some σ') :
    (linkMachine h).step (liftConfig h σ) = some (liftConfig h σ') := by
  cases hinstr : nth h.instrs σ.state with
  | none => simp [CounterMachine.step, hinstr] at hs
  | some i =>
      have hlt : σ.state < h.instrs.length := nth_lt_length h.instrs σ.state i hinstr
      have hc : i.counterIndex < h.counterCount := by
        exact hwf.counterIndex i (nth_mem h.instrs σ.state i hinstr)
      have hcl : i.counterIndex < σ.counters.length := by omega
      cases i with
      | inc c target =>
          have hstep : h.step σ = some ⟨target, counterSet σ.counters c (counterAt σ.counters c + 1)⟩ := by
            simp only [CounterMachine.step, hinstr]
          have hinj : σ' = ⟨target, counterSet σ.counters c (counterAt σ.counters c + 1)⟩ :=
            Option.some.inj (hs.symm.trans hstep)
          subst σ'
          have hnth : nth (linkMachine h).instrs σ.state = some (.inc c target) := by
            rw [link_nth_at h σ (.inc c target) hinstr]
            rfl
          have hstep' : (linkMachine h).step (liftConfig h σ)
              = some ⟨target, counterSet (σ.counters ++ [0]) c (counterAt (σ.counters ++ [0]) c + 1)⟩ := by
            simp only [liftConfig, CounterMachine.step]
            simp only [hnth]
          rw [hstep']
          simp only [liftConfig]
          congr 1
          rw [counterAt_append σ.counters c hcl]
          rw [counterSet_append σ.counters c _ hcl]
      | dec c zeroTarget nonzeroTarget =>
          cases hz : counterAt σ.counters c with
          | zero =>
              have hstep : h.step σ = some ⟨zeroTarget, σ.counters⟩ := by
                simp only [CounterMachine.step, hinstr, hz]
              have hinj : σ' = ⟨zeroTarget, σ.counters⟩ :=
                Option.some.inj (hs.symm.trans hstep)
              subst σ'
              have hnth : nth (linkMachine h).instrs σ.state =
                  some (.dec c zeroTarget nonzeroTarget) := by
                rw [link_nth_at h σ (.dec c zeroTarget nonzeroTarget) hinstr]
                rfl
              have hstep' : (linkMachine h).step (liftConfig h σ)
                  = some ⟨zeroTarget, σ.counters ++ [0]⟩ := by
                simp only [liftConfig, CounterMachine.step]
                simp only [hnth, counterAt_append σ.counters c hcl, hz]
              rw [hstep']
              simp only [liftConfig]
          | succ n =>
              have hstep : h.step σ = some ⟨nonzeroTarget, counterSet σ.counters c n⟩ := by
                simp only [CounterMachine.step, hinstr, hz]
              have hinj : σ' = ⟨nonzeroTarget, counterSet σ.counters c n⟩ :=
                Option.some.inj (hs.symm.trans hstep)
              subst σ'
              have hnth : nth (linkMachine h).instrs σ.state =
                  some (.dec c zeroTarget nonzeroTarget) := by
                rw [link_nth_at h σ (.dec c zeroTarget nonzeroTarget) hinstr]
                rfl
              have hstep' : (linkMachine h).step (liftConfig h σ)
                  = some ⟨nonzeroTarget, counterSet (σ.counters ++ [0]) c n⟩ := by
                simp only [liftConfig, CounterMachine.step]
                simp only [hnth, counterAt_append σ.counters c hcl, hz]
              rw [hstep']
              simp only [liftConfig]
              congr 1
              rw [counterSet_append σ.counters c _ hcl]
      | halt b =>
          simp only [CounterMachine.step, hinstr] at hs
          cases hs

/--
The halt of the linked machine at the configuration that corresponds to a
halting configuration of the machine being linked: the linked machine does not
halt there, and its step goes to the state where the run goes on.
-/
theorem link_halt (h : CounterMachine) (σ : Config) (b : Bool)
    (hl : σ.counters.length = h.counterCount) (hh : h.halt σ = some b) :
    (linkMachine h).halt (liftConfig h σ) = none ∧
      (linkMachine h).step (liftConfig h σ) = some ⟨linkJump h b, σ.counters ++ [0]⟩ := by
  have hinstr : ∃ i, nth h.instrs σ.state = some i := by
    cases hn : nth h.instrs σ.state with
    | none => simp [CounterMachine.halt, hn] at hh
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := hinstr
  cases i with
  | inc c target =>
      simp only [CounterMachine.halt, hi] at hh
      cases hh
  | dec c zeroTarget nonzeroTarget =>
      simp only [CounterMachine.halt, hi] at hh
      cases hh
  | halt b' =>
      have hb : b' = b := by
        simp only [CounterMachine.halt, hi] at hh
        exact Option.some.inj hh
      subst b'
      have hnth : nth (linkMachine h).instrs σ.state = some (linkInstr h (.halt b)) := by
        exact link_nth_at h σ (.halt b) hi
      have hscratch : counterAt (σ.counters ++ [0]) (linkScratch h) = 0 := by
        rw [linkScratch, ← hl]
        exact counterAt_append_last σ.counters
      constructor
      · simp only [liftConfig, CounterMachine.halt]
        rw [hnth]
        rfl
      · simp only [liftConfig, CounterMachine.step]
        rw [hnth]
        simp only [linkInstr, linkHaltInstr]
        rw [hscratch]
        rfl

/-- The instruction of the linked machine at the state where the machine being
linked halts rejecting. -/
theorem link_nth_halt (h : CounterMachine) :
    nth (linkMachine h).instrs (linkHalt h) = some (.halt true) := by
  simp only [linkMachine]
  have haux := nth_append_right (linkInstrs h h.instrs)
    [ .dec (linkScratch h) (linkLoop h) (linkLoop h), .halt true ] (linkHalt h)
    (by simp [linkHalt, linkInstrs])
  have hdiff : linkHalt h - (linkInstrs h h.instrs).length = 1 := by
    simp [linkHalt, linkInstrs]
  rw [haux, hdiff]
  rfl

/-- The linked machine halts at the state where the machine being linked halts
rejecting. -/
theorem link_halt_at (h : CounterMachine) (cs : List Nat) :
    (linkMachine h).halt ⟨linkHalt h, cs⟩ = some true := by
  simp only [CounterMachine.halt]
  rw [link_nth_halt h]

/-- The linked machine loops forever at the state where the machine being
linked halts accepting. -/
theorem link_loop_at (h : CounterMachine) (cs : List Nat) (hz : counterAt cs (linkScratch h) = 0) :
    (linkMachine h).halt ⟨linkLoop h, cs⟩ = none ∧
      (linkMachine h).step ⟨linkLoop h, cs⟩ = some ⟨linkLoop h, cs⟩ := by
  have hnth : nth (linkMachine h).instrs (linkLoop h) =
      some (.dec (linkScratch h) (linkLoop h) (linkLoop h)) := by
    simp only [linkMachine]
    have haux := nth_append_right (linkInstrs h h.instrs)
      [ .dec (linkScratch h) (linkLoop h) (linkLoop h), .halt true ] (linkLoop h)
      (by simp [linkLoop, linkInstrs])
    have hdiff : linkLoop h - (linkInstrs h h.instrs).length = 0 := by
      simp [linkLoop, linkInstrs]
    rw [haux, hdiff]
    rfl
  simp only [CounterMachine.halt, CounterMachine.step]
  simp only [hnth, hz]
  exact ⟨trivial, trivial⟩

/-! ## The divergence of a computation -/

/--
The computation of a machine never ends when the machine is at a state where
it loops forever.
-/
theorem never_halts_of_loop (M : CounterMachine) (c : Config)
    (hhalt : M.halt c = none) (hstep : M.step c = some c) :
    ∀ (b : Bool) (τs : List Config), Computation M b c τs → False := by
  intro b τs
  induction τs with
  | nil => intro hc; cases hc
  | cons c' rest ih =>
      intro hc
      cases hc with
      | halt hh =>
          rw [hhalt] at hh
          cases hh
      | step hstep' hrest =>
          rw [hstep] at hstep'
          cases hstep'
          exact ih hrest

/--
The computation of a machine never ends when the machine steps into a state
where it loops forever.
-/
theorem never_halts_of_step_to_loop (M : CounterMachine) (c c' : Config)
    (hhalt : M.halt c = none) (hstep : M.step c = some c')
    (hloop : ∀ (b : Bool) (τs : List Config), Computation M b c' τs → False) :
    ∀ (b : Bool) (τs : List Config), Computation M b c τs → False := by
  intro b τs
  induction τs with
  | nil => intro hc; cases hc
  | cons c'' rest _ =>
      intro hc
      cases hc with
      | halt hh =>
          rw [hhalt] at hh
          cases hh
      | step hstep' hrest =>
          have hcc : c'' = c' := Option.some.inj (hstep'.symm.trans hstep)
          rw [hcc] at hrest
          exact hloop b rest hrest

/-- The machine does not step when it is at a halt. -/
theorem halt_no_step (M : CounterMachine) (c : Config) (b : Bool) (hh : M.halt c = some b) :
    M.step c = none := by
  cases hinstr : nth M.instrs c.state with
  | none => simp [CounterMachine.halt, hinstr] at hh
  | some i =>
      cases i with
      | inc k t => simp [CounterMachine.halt, hinstr] at hh
      | dec k z nt => simp [CounterMachine.halt, hinstr] at hh
      | halt b' => simp only [CounterMachine.step, hinstr]

/-- The number of counters of a configuration is preserved by a step. -/
theorem step_counters_length (M : CounterMachine) (c c' : Config) (h : M.step c = some c') :
    c'.counters.length = c.counters.length := by
  cases hinstr : nth M.instrs c.state with
  | none => simp [CounterMachine.step, hinstr] at h
  | some i =>
      cases i with
      | inc k target =>
          have hstep : M.step c = some ⟨target, counterSet c.counters k (counterAt c.counters k + 1)⟩ := by
            simp only [CounterMachine.step, hinstr]
          have hinj : c' = ⟨target, counterSet c.counters k (counterAt c.counters k + 1)⟩ :=
            Option.some.inj (h.symm.trans hstep)
          subst c'
          simp [counterSet_length]
      | dec k zeroTarget nonzeroTarget =>
          cases hz : counterAt c.counters k with
          | zero =>
              have hstep : M.step c = some ⟨zeroTarget, c.counters⟩ := by
                simp only [CounterMachine.step, hinstr, hz]
              have hinj : c' = ⟨zeroTarget, c.counters⟩ := Option.some.inj (h.symm.trans hstep)
              subst c'
              rfl
          | succ n =>
              have hstep : M.step c = some ⟨nonzeroTarget, counterSet c.counters k n⟩ := by
                simp only [CounterMachine.step, hinstr, hz]
              have hinj : c' = ⟨nonzeroTarget, counterSet c.counters k n⟩ :=
                Option.some.inj (h.symm.trans hstep)
              subst c'
              simp [counterSet_length]
      | halt b =>
          simp only [CounterMachine.step, hinstr] at h
          cases h

/-- The instruction the machine is at is not a halt when the machine steps. -/
theorem step_instr_not_halt (M : CounterMachine) (c c' : Config) (h : M.step c = some c')
    (i : Instr) (hi : nth M.instrs c.state = some i) : ∀ accepts, i ≠ .halt accepts := by
  intro accepts heq
  subst heq
  simp only [CounterMachine.step, hi] at h
  cases h

/-- The linked machine does not halt at the configuration that corresponds to a
configuration of the machine being linked that is not a halt. -/
theorem link_no_halt (h : CounterMachine) (σ : Config) (i : Instr) (hi : nth h.instrs σ.state = some i)
    (hnothalt : ∀ accepts, i ≠ .halt accepts) :
    (linkMachine h).halt (liftConfig h σ) = none := by
  have hnth := link_nth_at h σ i hi
  simp only [liftConfig, CounterMachine.halt]
  simp only [hnth]
  cases i with
  | inc c t => rfl
  | dec c z nt => rfl
  | halt b => exact absurd rfl (hnothalt b)

/--
The computation of the linked machine at the state where the machine being
linked halts accepting never ends.
-/
theorem link_loop_never_halts (h : CounterMachine) (cs : List Nat)
    (hz : counterAt cs (linkScratch h) = 0) (b : Bool) :
    ∀ (τs : List Config), ¬ Computation (linkMachine h) b ⟨linkLoop h, cs⟩ τs := by
  obtain ⟨hno, hstep⟩ := link_loop_at h cs hz
  exact never_halts_of_loop (linkMachine h) ⟨linkLoop h, cs⟩ hno hstep b

/--
The linked machine halts when the machine being linked rejects.
-/
theorem link_reject_halts (h : CounterMachine) (hwf : h.WellFormed) :
    ∀ (σ : Config) (σs : List Config), σ.counters.length = h.counterCount →
      Computation h false σ σs →
      ∃ τs, Computation (linkMachine h) true (liftConfig h σ) τs := by
  intro σ σs hl hc
  refine (Computation.rec (motive := fun c' σs' _ =>
      c'.counters.length = h.counterCount →
        ∃ τs, Computation (linkMachine h) true (liftConfig h c') τs) ?_ ?_ hc) hl
  · intro c_cur hh hl'
    obtain ⟨hno, hstep⟩ := link_halt h c_cur false hl' hh
    refine ⟨_, .step hstep (.halt ?_)⟩
    have hjump : linkJump h false = linkHalt h := by simp [linkJump]
    rw [hjump]
    exact link_halt_at h (c_cur.counters ++ [0])
  · intro c_cur c_next rest hstep hrest ih hl'
    have hlen' : c_next.counters.length = h.counterCount := by
      rw [step_counters_length h c_cur c_next hstep, hl']
    have hstep' := link_step h hwf c_cur c_next hl' hstep
    obtain ⟨τs, hcomp'⟩ := ih hlen'
    exact ⟨_, .step hstep' hcomp'⟩

/--
The linked machine never halts when the machine being linked accepts.
-/
theorem link_accept_diverges (h : CounterMachine) (hwf : h.WellFormed) :
    ∀ (σ : Config) (σs : List Config), σ.counters.length = h.counterCount →
      Computation h true σ σs →
      ∀ (b : Bool) (τs : List Config), ¬ Computation (linkMachine h) b (liftConfig h σ) τs := by
  intro σ σs hl hc
  refine (Computation.rec (motive := fun c' σs' _ =>
      c'.counters.length = h.counterCount →
        ∀ (b : Bool) (τs : List Config),
          Computation (linkMachine h) b (liftConfig h c') τs → False) ?_ ?_ hc) hl
  · intro c_cur hh hl' b τs hcomp2
    obtain ⟨hno, hstep⟩ := link_halt h c_cur true hl' hh
    have hscratch : counterAt (c_cur.counters ++ [0]) (linkScratch h) = 0 := by
      rw [linkScratch, ← hl']
      exact counterAt_append_last c_cur.counters
    have hjump : linkJump h true = linkLoop h := by simp [linkJump]
    exact never_halts_of_step_to_loop (linkMachine h) (liftConfig h c_cur)
      ⟨linkJump h true, c_cur.counters ++ [0]⟩ hno hstep (by
        intro b τs hc3
        rw [hjump] at hc3
        exact link_loop_never_halts h (c_cur.counters ++ [0]) hscratch b τs hc3) b τs hcomp2
  · intro c_cur c_next rest hstep hrest ih hl' b τs hcomp2
    have hlen' : c_next.counters.length = h.counterCount := by
      rw [step_counters_length h c_cur c_next hstep, hl']
    have hstep' := link_step h hwf c_cur c_next hl' hstep
    have hinstr : ∃ i, nth h.instrs c_cur.state = some i := by
      cases hn : nth h.instrs c_cur.state with
      | none => simp [CounterMachine.step, hn] at hstep
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := hinstr
    have hno : (linkMachine h).halt (liftConfig h c_cur) = none :=
      link_no_halt h c_cur i hi (step_instr_not_halt h c_cur c_next hstep i hi)
    exact never_halts_of_step_to_loop (linkMachine h) (liftConfig h c_cur) (liftConfig h c_next)
      hno hstep' (ih hlen') b τs hcomp2

/-! ## The lifting of the initial configuration -/

/--
The update of the first counter of a list followed by a zero is the update of
the first counter of the list, followed by the zero.
-/
theorem counterSet_append_singleton : ∀ (l : List Nat) (n : Nat), l ≠ [] →
    counterSet (l ++ [0]) 0 n = counterSet l 0 n ++ [0]
  | [], n, h => absurd rfl h
  | [x], n, _ => by simp [counterSet]
  | x :: y :: ys, n, _ => by
      simp only [List.cons_append, counterSet]

/--
The update of the first counter of the list of zeros, when one more zero is
added at the end, is the update of the first counter of the list.
-/
theorem counterSet_replicate_append (k : Nat) (n : Nat) (hk : 0 < k) :
    counterSet (List.replicate (k + 1) 0) 0 n = counterSet (List.replicate k 0) 0 n ++ [0] := by
  rw [List.replicate_succ']
  have hne : List.replicate k 0 ≠ [] := by
    intro h
    have hl := List.length_replicate (n := k) (a := 0)
    rw [h] at hl
    simp at hl
    omega
  exact counterSet_append_singleton (List.replicate k 0) n hne

/-- The number of counters of the initial configuration is the number of the
counters of the machine. -/
theorem loadedConfig_counters_length (M : CounterMachine) (n : Nat) :
    (loadedConfig M n).counters.length = M.counterCount := by
  simp [loadedConfig, counterSet_length]

/--
The lift of the initial configuration of a machine is the initial
configuration of the linked machine.
-/
theorem loadedConfig_lift (h : CounterMachine) (hk : 0 < h.counterCount) (n : Nat) :
    liftConfig h (loadedConfig h n) = loadedConfig (linkMachine h) n := by
  simp only [liftConfig, loadedConfig, linkMachine]
  rw [counterSet_replicate_append h.counterCount n hk]

/-! ## The well-formedness of the linked machine -/

/-- The conjunction of the well-formedness of the two lists. -/
theorem allWellFormed_append : ∀ (n : Nat) (l1 l2 : List Instr),
    allWellFormed n (l1 ++ l2) ↔ allWellFormed n l1 ∧ allWellFormed n l2 := by
  intro n l1
  induction l1 with
  | nil => intro l2; simp [allWellFormed]
  | cons i is ih =>
      intro l2
      simp only [List.cons_append, allWellFormed]
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.1, h1.2, h2⟩

/-- The instruction of the linked machine that corresponds to an instruction of
the machine being linked is well formed. -/
theorem linkInstr_wellFormed (h : CounterMachine) (i : Instr) (hi : i.counterIndex < h.counterCount) :
    (linkInstr h i).WellFormed (h.counterCount + 1) := by
  cases i with
  | inc c target =>
      simp only [linkInstr, Instr.WellFormed]
      simp only [Instr.counterIndex] at hi
      omega
  | dec c zeroTarget nonzeroTarget =>
      simp only [linkInstr, Instr.WellFormed]
      simp only [Instr.counterIndex] at hi
      omega
  | halt b =>
      simp only [linkInstr, linkHaltInstr, Instr.WellFormed, linkScratch]
      omega

/-- The instructions of the linked machine are well formed when the
instructions of the machine being linked are. -/
theorem linkInstrs_allWellFormed : ∀ (is : List Instr),
    (∀ i ∈ is, i.counterIndex < h.counterCount) →
    allWellFormed (h.counterCount + 1) (linkInstrs h is) := by
  intro is
  induction is with
  | nil => intro _; trivial
  | cons i is ih =>
      intro huse
      constructor
      · exact linkInstr_wellFormed h i (huse i (List.mem_cons_self))
      · exact ih (fun j hj => huse j (List.mem_cons_of_mem i hj))

/-- The instructions of the linked machine are well formed. -/
theorem linkMachine_allWellFormed (h : CounterMachine) (hwf : h.WellFormed) :
    allWellFormed (linkMachine h).counterCount (linkMachine h).instrs := by
  simp only [linkMachine]
  rw [allWellFormed_append]
  constructor
  · exact linkInstrs_allWellFormed h.instrs hwf.counterIndex
  · constructor
    · simp [Instr.WellFormed, linkScratch]
    · simp [allWellFormed, Instr.WellFormed]

/--
The linked machine is well formed, when the machine being linked is.

The budget of the evaluator is not needed here: the well-formedness of the
machine is a condition on the machine alone.
-/
theorem linkMachine_wellFormed (h : CounterMachine) (hwf : h.WellFormed) :
    (linkMachine h).WellFormed := by
  have hpos : 0 < h.counterCount := hwf.pos
  refine ⟨by simp only [linkMachine]; omega, linkMachine_allWellFormed h hwf⟩

/--
The linked machine is encodable, when the machine being linked is and the
counters of both fit in the budget of the evaluator.

The linked machine has one counter more than the machine being linked, so its
counters fit in the budget when the counters of the machine being linked do
not, but with one more.
-/
theorem linkMachine_encodable (h : CounterMachine) (hwf : h.WellFormed) (b : Budget)
    (hbudget : h.counterCount + 9 ≤ b.evalFuel ∧ 4 ≤ b.rewriteFuel) :
    (linkMachine h).Encodable b := by
  refine ⟨linkMachine_wellFormed h hwf, ?_⟩
  simp only [linkMachine, CounterMachine.FitsBudget]
  omega

/-! ## The diagonal problem -/

/--
The machine accepts on the input that is the code of a machine.
-/
def CounterMachine.diagonalAccepts (d : CounterMachine) (n : Nat) : Prop :=
  ∃ σs, Computation d true (loadedConfig d n) σs

/--
The machine rejects on the input that is the code of a machine.
-/
def CounterMachine.diagonalRejects (d : CounterMachine) (n : Nat) : Prop :=
  ∃ σs, Computation d false (loadedConfig d n) σs

/--
The contradiction of the diagonal argument.

The machine `d` is the decider, the machine `D` is the machine it is linked
to, and the number `e` is the code of that machine.  The decider does not
accept on the code of the machine it is linked to, because the linked machine
would then never halt; the decider rejects on that code, because it halts on
every input; and the linked machine halts on that code, because the decider
rejects.  The decider accepts on that code exactly when the linked machine
halts on it, and the contradiction follows.
-/
theorem diagonal_contradiction (d : CounterMachine) (hwf : d.WellFormed)
    (htotal : ∀ n, ∃ b σs, Computation d b (loadedConfig d n) σs)
    (e : Nat) (hkey : d.diagonalAccepts e ↔ (linkMachine d).halts e) : False := by
  have hpos : 0 < d.counterCount := hwf.1
  have hlift : liftConfig d (loadedConfig d e) = loadedConfig (linkMachine d) e :=
    loadedConfig_lift d hpos e
  have hlen : (loadedConfig d e).counters.length = d.counterCount :=
    loadedConfig_counters_length d e
  -- The linked machine never halts when the decider accepts.
  have hdiv : d.diagonalAccepts e → ¬ (linkMachine d).halts e := by
    rintro ⟨σs, hcomp⟩
    have hno := link_accept_diverges d hwf (loadedConfig d e) σs hlen hcomp
    rintro ⟨b, τs, hcomp2⟩
    rw [← hlift] at hcomp2
    exact hno b τs hcomp2
  -- The decider does not accept on the code of the linked machine.
  have hnotacc : ¬ d.diagonalAccepts e := by
    intro hacc
    exact (hdiv hacc) (hkey.mp hacc)
  -- The decider halts on that code, and does not accept there: it rejects.
  obtain ⟨b, σs, hcomp⟩ := htotal e
  have hrej : d.diagonalRejects e := by
    cases b with
    | true => exact False.elim (absurd ⟨σs, hcomp⟩ hnotacc)
    | false => exact ⟨σs, hcomp⟩
  -- The linked machine halts on that code.
  obtain ⟨σs', hcomp'⟩ := hrej
  obtain ⟨τs, hcomp''⟩ := link_reject_halts d hwf (loadedConfig d e) σs' hlen hcomp'
  rw [hlift] at hcomp''
  have hhalt : (linkMachine d).halts e := ⟨true, τs, hcomp''⟩
  -- But the decider does not accept on it, and it accepts exactly when the
  -- linked machine halts on it.
  exact hnotacc (hkey.mpr hhalt)

/--
No counter machine decides the diagonal halting problem.

The hypothesis is that the machine halts on every input, and that it accepts
on the input that is the code of a machine exactly when the machine of that
code halts on the input that is its own code.
-/
theorem no_diagonal_decider (d : CounterMachine) (hwf : d.WellFormed)
    (htotal : ∀ n, ∃ b σs, Computation d b (loadedConfig d n) σs)
    (hcorrect : ∀ n, d.diagonalAccepts n ↔ (decodeMachine n).halts n) : False := by
  have hkey : d.diagonalAccepts (encodeMachine (linkMachine d))
      ↔ (linkMachine d).halts (encodeMachine (linkMachine d)) := by
    have h := hcorrect (encodeMachine (linkMachine d))
    rw [decodeMachine_encodeMachine] at h
    exact h
  exact diagonal_contradiction d hwf htotal (encodeMachine (linkMachine d)) hkey

/--
The diagonal problem for the termination of Quiver programs is the diagonal
problem for the halting of counter machines.

The statement has no condition on the budget of the run: the termination of
the program is the termination of the unbounded computation, which does not
depend on the budget the run is given.
-/
theorem diagonal_termination_iff (n : Nat)
    (hwf : (decodeMachine n).WellFormed) :
    Terminates (encodeInput (List.replicate n loadSymbol))
        (loadAutomaton (decodeMachine n)) (encodeStrategy (decodeMachine n))
      ↔ (decodeMachine n).halts n := by
  have h := turing_completeness (decodeMachine n) hwf (List.replicate n loadSymbol)
  rw [List.length_replicate] at h
  exact h

/--
No counter machine decides the diagonal problem for the termination of Quiver
programs.

The hypothesis is that the machine halts on every input, and that it accepts
on the input that is the code of a machine exactly when the encoded program of
the machine of that code terminates on the word that is its own code, in
unary.
-/
theorem no_diagonal_termination_decider (d : CounterMachine)
    (hwf : d.WellFormed)
    (htotal : ∀ n, ∃ r σs, Computation d r (loadedConfig d n) σs)
    (hcorrect : ∀ n, d.diagonalAccepts n ↔
      Terminates (encodeInput (List.replicate n loadSymbol))
        (loadAutomaton (decodeMachine n)) (encodeStrategy (decodeMachine n))) : False := by
  have hwfD : (decodeMachine (encodeMachine (linkMachine d))).WellFormed := by
    rw [decodeMachine_encodeMachine]
    exact linkMachine_wellFormed d hwf
  have hkey : d.diagonalAccepts (encodeMachine (linkMachine d))
      ↔ (linkMachine d).halts (encodeMachine (linkMachine d)) := by
    have h := hcorrect (encodeMachine (linkMachine d))
    have hsim := diagonal_termination_iff (encodeMachine (linkMachine d)) hwfD
    calc
      d.diagonalAccepts (encodeMachine (linkMachine d))
          ↔ Terminates
              (encodeInput (List.replicate (encodeMachine (linkMachine d)) loadSymbol))
              (loadAutomaton (decodeMachine (encodeMachine (linkMachine d))))
              (encodeStrategy (decodeMachine (encodeMachine (linkMachine d)))) := h
      _ ↔ (decodeMachine (encodeMachine (linkMachine d))).halts
              (encodeMachine (linkMachine d)) := hsim
      _ ↔ (linkMachine d).halts (encodeMachine (linkMachine d)) := by
          rw [decodeMachine_encodeMachine]
  exact diagonal_contradiction d hwf htotal (encodeMachine (linkMachine d)) hkey

end

end Quiver
