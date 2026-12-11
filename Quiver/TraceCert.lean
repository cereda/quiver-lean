/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Recognize
public import Quiver.RunMono
public import Quiver.RunCong
public import Quiver.Counter
public import Quiver.Unbounded

/-!
# The trace of a run is a certificate of its outcome

The interpreter of the reference implementation prints a trace while it runs,
and the trace is what a reader of a session looks at.  This module gives the
trace a stronger meaning: a trace is a *certificate* of the outcome of the
run.

A *certificate* is a list of steps.  One step records the state the run was
at, the label it read, the transition it found and the state it reached; a
certificate is the list of the steps of a run, in order.  The certificate is
finite data, and it can be checked against the program: the checker of this
module replays the run and compares the steps it observes with the steps the
certificate claims.  Two theorems make the certificate meaningful:

* the checker is *sound*: a certificate that checks certifies the outcome of
  the run, and the certificate itself says how many transitions the run needs;
* the checker is *complete*: every run that terminates has a certificate, and
  the certificate is the rendering of the trace of the run.

The certificate of a run is therefore as good as its trace, and the trace is
the rendering of the certificate: the last theorem of the module relates the
two.

The module also shows that the certified run and the run terminate together:
the certified run does not terminate when the run does not, and the run does
not terminate when the certified run does not.  The completeness of the
checker with respect to the run of the reference implementation follows.
-/

namespace Quiver

@[expose] public section

/-! ## The certificate of a run -/

/--
One step of a certified run.

The transition is nothing when the step finds no transition to follow: the
run then rejects the input, and the step is the last one of the run.
-/
structure CertStep where
  /-- The state the run is at before the step. -/
  state : String
  /-- The label the step reads. -/
  label : Label
  /-- The transition the step follows, when it finds one. -/
  transition : Option Transition
  /-- The state the run reaches, when it reaches one. -/
  next : Option String

/-- A certificate of a run: the steps the run followed, in order. -/
abbrev Certificate := List CertStep

/--
The equality of two transitions of a certificate.

The transitions are compared by their source, their label and their target:
the value a transition carries is the value the rewriting acts upon, and the
run computes it again when the certificate is checked.
-/
def certTransitionEq : Option Transition → Option Transition → Bool
  | none, none => true
  | some x, some y => decide (x.source = y.source ∧ x.label = y.label ∧ x.target = y.target)
  | _, _ => false

/-- The equality of two states of a certificate. -/
def certNextEq : Option String → Option String → Bool
  | none, none => true
  | some x, some y => decide (x = y)
  | _, _ => false

/--
The equality of two steps of a certificate: the same state, the same label,
the same transition, and the same next state.
-/
def certStepEq (a b : CertStep) : Bool :=
  decide (a.state = b.state ∧ a.label = b.label ∧
    certTransitionEq a.transition b.transition = true ∧ certNextEq a.next b.next = true)

/-- The equality of two certificates. -/
def certificateEq : List CertStep → List CertStep → Bool
  | [], [] => true
  | x :: xs, y :: ys => certStepEq x y && certificateEq xs ys
  | _, _ => false

/-- The certificate of a step: the state the run was at, the label it read,
the transition it found, and the state it reached. -/
def certStep (state : String) (label : Label) (t : Option Transition)
    (next : Option String) : CertStep :=
  { state := state, label := label, transition := t, next := next }

/-- The outcome of the closure of a certified run. -/
structure CertClose where
  /-- The fuel the closure has left. -/
  fuel : Nat
  /-- The state the run comes to rest in. -/
  state : String
  /-- The automaton the closure leaves behind. -/
  automaton : Automaton
  /-- The trace of the closure. -/
  trace : Trace
  /-- The certificate of the steps of the closure. -/
  certificate : Certificate

/-- The outcome of a certified run. -/
structure CertResult where
  /-- The fuel the run has left. -/
  fuel : Nat
  /-- The acceptance of the run. -/
  accepted : Bool
  /-- The trace of the run. -/
  trace : Trace
  /-- The certificate of the steps of the run. -/
  certificate : Certificate
  /-- The automaton the run leaves behind. -/
  automaton : Automaton

/-! ## The run that keeps its certificate -/

/--
The closure of a run, with the certificate of the steps it follows.

The result is nothing when the fuel of the run runs out inside the closure.
-/
def certClose : Nat → String → Automaton → Option Strategy → Budget → Option CertClose
  | 0, _, _, _, _ => none
  | fuel+1, state, m, s, b =>
      match lookup m state .internal with
      | none => some ⟨fuel+1, state, m, [], []⟩
      | some t =>
          let stp := step state .internal m s b
          match stp.nextState with
          | none =>
              some ⟨fuel+1, state, stp.automaton, stp.trace,
                [certStep state .internal (some t) none]⟩
          | some next =>
              match certClose fuel next stp.automaton s b with
              | none => none
              | some r =>
                  some ⟨r.fuel, r.state, r.automaton, stp.trace ++ r.trace,
                    certStep state .internal (some t) (some next) :: r.certificate⟩

/--
The loop of the recognition, with the certificate of the steps it follows.

The result is nothing when the fuel of the run runs out.
-/
def certLoop : Nat → List String → String → Automaton → Option Strategy → Budget →
    Option CertResult
  | 0, _, _, _, _, _ => none
  | fuel+1, [], state, m, _, _ => some ⟨fuel+1, memString state m.accepting, [], [], m⟩
  | fuel+1, symbol :: input, state, m, s, b =>
      match lookup m state (.symbol symbol) with
      | none =>
          let stp := step state (.symbol symbol) m s b
          some ⟨fuel+1, false, stp.trace, [certStep state (.symbol symbol) none none], m⟩
      | some t =>
          let stp := step state (.symbol symbol) m s b
          match stp.nextState with
          | none =>
              some ⟨fuel+1, false, stp.trace,
                [certStep state (.symbol symbol) (some t) none], stp.automaton⟩
          | some next =>
              match certClose fuel next stp.automaton s b with
              | none => none
              | some cr =>
                  match certLoop cr.fuel input cr.state cr.automaton s b with
                  | none => none
                  | some lr =>
                      some ⟨lr.fuel, lr.accepted, stp.trace ++ cr.trace ++ lr.trace,
                        certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++ lr.certificate,
                        lr.automaton⟩

/--
The recognition of a program, with the certificate of the steps it follows.

The result is nothing when the fuel of the run runs out.
-/
def certAux : Nat → List String → String → Automaton → Option Strategy → Budget →
    Option CertResult
  | 0, _, _, _, _, _ => none
  | fuel+1, input, state, m, s, b =>
      match certClose (fuel+1) state m s b with
      | none => none
      | some cr =>
          match certLoop cr.fuel input cr.state cr.automaton s b with
          | none => none
          | some lr =>
              some ⟨lr.fuel, lr.accepted, cr.trace ++ lr.trace,
                cr.certificate ++ lr.certificate, lr.automaton⟩

/--
The certificate of a run: the acceptance of the run, its trace, the
certificate of its steps, and the automaton the run leaves behind.
-/
def certRun (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) : Option CertResult :=
  certAux b.maxSteps input m.start m s b

/-! ## The agreement of the certified run and the run -/

/--
The step of a run that finds no transition follows no transition.
-/
theorem step_none_of_lookup_none (state : String) (label : Label) (m : Automaton)
    (s : Option Strategy) (b : Budget) (h : lookup m state label = none) :
    (step state label m s b).nextState = none := by
  simp only [step, h]

/--
The closure of a certified run leaves at least as much fuel as it had.
-/
theorem certClose_fuel_le : ∀ (n : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (r : CertClose), certClose n state m s b = some r → r.fuel ≤ n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih state m s b r h
  cases n with
  | zero =>
      simp only [certClose] at h
      simp at h
  | succ k =>
      by_cases hlook : lookup m state .internal = none
      · simp only [certClose, hlook] at h
        have h' : CertClose.mk (Nat.succ k) state m [] [] = r := Option.some.inj h
        cases h'
        exact Nat.le_refl (k + 1)
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
        simp only [certClose, ht] at h
        generalize hstep : step state .internal m s b = stp at h
        cases hnext : stp.nextState with
        | none =>
            simp only [hnext] at h
            have h' : CertClose.mk (Nat.succ k) state stp.automaton stp.trace
                [certStep state .internal (some t) none] = r := Option.some.inj h
            cases h'
            exact Nat.le_refl (k + 1)
        | some next =>
            simp only [hnext] at h
            obtain hcl | ⟨cr, hcl⟩ :=
              Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
            · simp only [hcl] at h
              simp at h
            · simp only [hcl] at h
              have h' : CertClose.mk cr.fuel cr.state cr.automaton (stp.trace ++ cr.trace)
                  (certStep state .internal (some t) (some next) :: cr.certificate) = r :=
                Option.some.inj h
              cases h'
              exact Nat.le_trans (ih k (by omega) next stp.automaton s b cr hcl) (Nat.le_succ k)

/--
The loop of a certified run leaves at least as much fuel as it had.
-/
theorem certLoop_fuel_le : ∀ (n : Nat) (input : List String) (state : String) (m : Automaton)
    (s : Option Strategy) (b : Budget) (r : CertResult),
    certLoop n input state m s b = some r → r.fuel ≤ n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih input state m s b r h
  cases n with
  | zero =>
      simp only [certLoop] at h
      simp at h
  | succ k =>
      cases input with
      | nil =>
          simp only [certLoop] at h
          have h' : CertResult.mk (Nat.succ k) (memString state m.accepting) [] [] m = r :=
            Option.some.inj h
          cases h'
          exact Nat.le_refl (k + 1)
      | cons symbol input =>
          by_cases hlook : lookup m state (.symbol symbol) = none
          · simp only [certLoop, hlook] at h
            have h' : CertResult.mk (Nat.succ k) false (step state (.symbol symbol) m s b).trace
                [certStep state (.symbol symbol) none none] m = r := Option.some.inj h
            cases h'
            exact Nat.le_refl (k + 1)
          · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
            simp only [certLoop, ht] at h
            generalize hstep : step state (.symbol symbol) m s b = stp at h
            cases hnext : stp.nextState with
            | none =>
                simp only [hnext] at h
                have h' : CertResult.mk (Nat.succ k) false stp.trace
                    [certStep state (.symbol symbol) (some t) none] stp.automaton = r :=
                  Option.some.inj h
                cases h'
                exact Nat.le_refl (k + 1)
            | some next =>
                simp only [hnext] at h
                obtain hcl | ⟨cr, hcl⟩ :=
                  Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
                · simp only [hcl] at h
                  simp at h
                · simp only [hcl] at h
                  obtain hloop | ⟨lr, hloop⟩ :=
                    Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                  · simp only [hloop] at h
                    simp at h
                  · simp only [hloop] at h
                    have h' : CertResult.mk lr.fuel lr.accepted (stp.trace ++ cr.trace ++ lr.trace)
                        (certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++ lr.certificate)
                        lr.automaton = r := Option.some.inj h
                    cases h'
                    have hcr : cr.fuel ≤ k :=
                      certClose_fuel_le k next stp.automaton s b cr hcl
                    have hlr : lr.fuel ≤ cr.fuel :=
                      ih cr.fuel (by omega) input cr.state cr.automaton s b lr hloop
                    exact Nat.le_trans hlr (Nat.le_trans hcr (Nat.le_succ k))

/--
The recognition of a certified run leaves at least as much fuel as it had.
-/
theorem certAux_fuel_le : ∀ (n : Nat) (input : List String) (state : String) (m : Automaton)
    (s : Option Strategy) (b : Budget) (r : CertResult),
    certAux n input state m s b = some r → r.fuel ≤ n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih input state m s b r h
  cases n with
  | zero =>
      simp only [certAux] at h
      simp at h
  | succ k =>
      simp only [certAux] at h
      obtain hcl | ⟨cr, hcl⟩ :=
        Option.eq_none_or_eq_some (certClose (Nat.succ k) state m s b)
      · simp only [hcl] at h
        simp at h
      · simp only [hcl] at h
        obtain hloop | ⟨lr, hloop⟩ :=
          Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
        · simp only [hloop] at h
          simp at h
        · simp only [hloop] at h
          have h' : CertResult.mk lr.fuel lr.accepted (cr.trace ++ lr.trace)
              (cr.certificate ++ lr.certificate) lr.automaton = r := Option.some.inj h
          cases h'
          have hcr : cr.fuel ≤ Nat.succ k :=
            certClose_fuel_le (Nat.succ k) state m s b cr hcl
          have hlr : lr.fuel ≤ cr.fuel :=
            certLoop_fuel_le cr.fuel input cr.state cr.automaton s b lr hloop
          exact Nat.le_trans hlr hcr

/--
The agreement of the certified run and the run: the conjunction of the three
halves, so that the induction on the fuel of the run is mutual.

The closure of the run agrees with the closure of the certified run; the
loop that reads the input agrees with the loop of the certified run; and the
recognition agrees with the certified recognition.
-/
def CertAgree (b : Budget) (n : Nat) : Prop :=
  (∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r →
      closeInternally n state m s b = some (r.fuel, r.state, r.automaton, r.trace)) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r →
      recognizeLoop n input state m s b = some (r.accepted, r.trace)) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r →
      recognizeAux n input state m s b = some (r.accepted, r.trace))

/--
The certified run and the run agree: the certified run follows the same
steps, and its trace is the trace of the run.

The proof is a strong induction on the number of transitions of the run, and
the three halves of the induction are the closure, the loop that reads the
input, and the recognition.  The closure is proved first, because the
recognition closes the run before it reads anything; the loop is proved next,
because the recognition reads the input with it; and the recognition is proved
last.
-/
theorem cert_agree (b : Budget) : ∀ n : Nat, CertAgree b n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [CertAgree]
  -- the closure
  have hC : ∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r →
      closeInternally n state m s b = some (r.fuel, r.state, r.automaton, r.trace) := by
    intro state m s r hres
    cases n with
    | zero =>
        simp only [certClose] at hres
        simp at hres
    | succ k =>
        by_cases hlook : lookup m state .internal = none
        · -- the run comes to rest at once
          simp only [certClose, hlook] at hres
          have h' : CertClose.mk (Nat.succ k) state m [] [] = r := Option.some.inj hres
          cases h'
          rw [closeInternally_rest k state m s hlook]
        · -- the run follows an internal transition
          obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
          simp only [certClose, ht] at hres
          generalize hstep : step state .internal m s b = stp at hres
          cases hnext : stp.nextState with
          | none =>
              -- the transition is gone: the run comes to rest
              simp only [hnext] at hres
              have h' : CertClose.mk (Nat.succ k) state stp.automaton stp.trace
                  [certStep state .internal (some t) none] = r := Option.some.inj hres
              cases h'
              rw [closeInternally_gone k state m s t ht stp hstep hnext]
          | some next =>
              -- the run follows the transition and closes again
              simp only [hnext] at hres
              obtain hcl | ⟨cr, hcl⟩ :=
                Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
              · simp only [hcl] at hres
                simp at hres
              · simp only [hcl] at hres
                have h' : CertClose.mk cr.fuel cr.state cr.automaton (stp.trace ++ cr.trace)
                    (certStep state .internal (some t) (some next) :: cr.certificate) = r :=
                  Option.some.inj hres
                cases h'
                -- the closure of the run with the smaller fuel
                have hcl' : closeInternally k next stp.automaton s b =
                    some (cr.fuel, cr.state, cr.automaton, cr.trace) :=
                  (ih k (by omega)).1 next stp.automaton s cr hcl
                rw [closeInternally_follow k state m s t ht stp hstep next hnext]
                simp only [hcl']
  -- the loop
  have hB : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r →
      recognizeLoop n input state m s b = some (r.accepted, r.trace) := by
    intro input state m s r hres
    cases n with
    | zero =>
        simp only [certLoop] at hres
        simp at hres
    | succ k =>
        cases input with
        | nil =>
            -- the input is over: the run accepts when it is at an accepting state
            simp only [certLoop] at hres
            have h' : CertResult.mk (Nat.succ k) (memString state m.accepting) [] [] m = r :=
              Option.some.inj hres
            cases h'
            simp only [recognizeLoop]
        | cons symbol input =>
            by_cases hlook : lookup m state (.symbol symbol) = none
            · -- there is no transition to follow: the run rejects
              simp only [certLoop, hlook] at hres
              have h' : CertResult.mk (Nat.succ k) false (step state (.symbol symbol) m s b).trace
                  [certStep state (.symbol symbol) none none] m = r := Option.some.inj hres
              cases h'
              have hnext : (step state (.symbol symbol) m s b).nextState = none :=
                step_none_of_lookup_none state (.symbol symbol) m s b hlook
              rw [recognizeLoop_none k symbol input state m s (step state (.symbol symbol) m s b)
                rfl hnext]
            · -- the run follows a transition
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
              simp only [certLoop, ht] at hres
              generalize hstep : step state (.symbol symbol) m s b = stp at hres
              cases hnext : stp.nextState with
              | none =>
                  -- the transition is gone: the run rejects
                  simp only [hnext] at hres
                  have h' : CertResult.mk (Nat.succ k) false stp.trace
                      [certStep state (.symbol symbol) (some t) none] stp.automaton = r :=
                    Option.some.inj hres
                  cases h'
                  rw [recognizeLoop_none k symbol input state m s stp hstep hnext]
              | some next =>
                  -- the run follows the transition and closes again
                  simp only [hnext] at hres
                  obtain hcl | ⟨cr, hcl⟩ :=
                    Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
                  · simp only [hcl] at hres
                    simp at hres
                  · simp only [hcl] at hres
                    obtain hloop | ⟨lr, hloop⟩ :=
                      Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                    · simp only [hloop] at hres
                      simp at hres
                    · simp only [hloop] at hres
                      have h' : CertResult.mk lr.fuel lr.accepted (stp.trace ++ cr.trace ++ lr.trace)
                          (certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++ lr.certificate)
                          lr.automaton = r := Option.some.inj hres
                      cases h'
                      -- the closure of the run with the smaller fuel
                      have hcl' : closeInternally k next stp.automaton s b =
                          some (cr.fuel, cr.state, cr.automaton, cr.trace) :=
                        (ih k (by omega)).1 next stp.automaton s cr hcl
                      -- the loop of the run with the smaller fuel
                      have hloop' : recognizeLoop cr.fuel input cr.state cr.automaton s b =
                          some (lr.accepted, lr.trace) := by
                        have hcr : cr.fuel ≤ k :=
                          certClose_fuel_le k next stp.automaton s b cr hcl
                        apply (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr
                        exact hloop
                      rw [recognizeLoop_follow k symbol input state m s stp hstep next hnext]
                      simp only [hcl', hloop']
  -- the recognition
  have hA : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r →
      recognizeAux n input state m s b = some (r.accepted, r.trace) := by
    intro input state m s r hres
    cases n with
    | zero =>
        simp only [certAux] at hres
        simp at hres
    | succ k =>
        simp only [certAux] at hres
        obtain hcl | ⟨cr, hcl⟩ :=
          Option.eq_none_or_eq_some (certClose (Nat.succ k) state m s b)
        · simp only [hcl] at hres
          simp at hres
        · simp only [hcl] at hres
          obtain hloop | ⟨lr, hloop⟩ :=
            Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
          · simp only [hloop] at hres
            simp at hres
          · simp only [hloop] at hres
            have h' : CertResult.mk lr.fuel lr.accepted (cr.trace ++ lr.trace)
                (cr.certificate ++ lr.certificate) lr.automaton = r := Option.some.inj hres
            cases h'
            -- the closure of the run
            have hcl' : closeInternally (Nat.succ k) state m s b =
                some (cr.fuel, cr.state, cr.automaton, cr.trace) :=
              hC state m s cr hcl
            -- the loop of the run
            have hloop' : recognizeLoop cr.fuel input cr.state cr.automaton s b =
                some (lr.accepted, lr.trace) := by
              have hcr : cr.fuel ≤ Nat.succ k :=
                certClose_fuel_le (Nat.succ k) state m s b cr hcl
              by_cases hle : cr.fuel ≤ k
              · apply (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr
                exact hloop
              · have hfk : cr.fuel = Nat.succ k := by omega
                rw [hfk] at hloop
                rw [hfk]
                exact hB input cr.state cr.automaton s lr hloop
            rw [recognizeAux_closure k input state m s]
            simp only [hcl', hloop']
  exact ⟨hC, hB, hA⟩

/-! ## The fuel the run needs -/

/--
The shift of a certified closure: the closure with less fuel, and the number
of transitions the closure has consumed.

The first half says that the closure of a run that has left the fuel `f` has
the same state, the same automaton, the same trace and the same certificate
when it is given `k` transitions less, for every `k` below `f`: the run has
left the fuel `f - k`, and it has consumed the transitions it has consumed.
The second half says that the number of transitions the closure has consumed
is at most the number of steps of its certificate.
-/
def CertCloseShift (b : Budget) (n : Nat) (state : String) (m : Automaton)
    (s : Option Strategy) : CertClose → Prop
  | ⟨fuel, st, au, tr, c⟩ =>
    (∀ (k : Nat), k ≤ fuel - 1 →
      certClose (n - k) state m s b = some ⟨fuel - k, st, au, tr, c⟩) ∧
    (n - fuel ≤ c.length)

/--
The shift of a certified loop: the loop with less fuel, and the number of
transitions the loop has consumed.
-/
def CertLoopShift (b : Budget) (n : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) : CertResult → Prop
  | ⟨fuel, acc, tr, c, au⟩ =>
    (∀ (k : Nat), k ≤ fuel - 1 →
      certLoop (n - k) input state m s b = some ⟨fuel - k, acc, tr, c, au⟩) ∧
    (n - fuel ≤ c.length)

/--
The shift of a certified run: the run with less fuel, and the number of
transitions the run has consumed.
-/
def CertAuxShift (b : Budget) (n : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) : CertResult → Prop
  | ⟨fuel, acc, tr, c, au⟩ =>
    (∀ (k : Nat), k ≤ fuel - 1 →
      certAux (n - k) input state m s b = some ⟨fuel - k, acc, tr, c, au⟩) ∧
    (n - fuel ≤ c.length)

/--
The shift of the certified runs: the conjunction of the three halves, so that
the induction on the fuel of the run is mutual.
-/
def CertShift (b : Budget) (n : Nat) : Prop :=
  (∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r → CertCloseShift b n state m s r) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r → CertLoopShift b n input state m s r) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r → CertAuxShift b n input state m s r)

/--
The certified run and the fuel of the run: the run needs no more transitions
than the certificate of its steps has entries, and it gives the same result
when it is given that many transitions.

The proof is a strong induction on the number of transitions of the run, and
the three halves of the induction are the closure, the loop that reads the
input, and the recognition, as in the theorem of the agreement.
-/
theorem cert_shift (b : Budget) : ∀ n : Nat, CertShift b n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [CertShift]
  -- the closure
  have hC : ∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r → CertCloseShift b n state m s r := by
    intro state m s r hres
    cases r with
    | mk fr st au tr ce =>
        refine ⟨?_, ?_⟩
        · intro k hk
          cases n with
          | zero =>
              simp only [certClose] at hres
              simp at hres
          | succ k' =>
              by_cases hlook : lookup m state .internal = none
              · -- the run comes to rest at once
                simp only [certClose, hlook] at hres
                have h' : CertClose.mk (Nat.succ k') state m [] [] =
                    CertClose.mk fr st au tr ce := Option.some.inj hres
                cases h'
                have hk' : k ≤ k' := by omega
                have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                rw [heq]
                simp only [certClose, hlook]
              · -- the run follows an internal transition
                obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
                simp only [certClose, ht] at hres
                generalize hstep : step state .internal m s b = stp at hres
                cases hnext : stp.nextState with
                | none =>
                    -- the transition is gone: the run comes to rest
                    simp only [hnext] at hres
                    have h' : CertClose.mk (Nat.succ k') state stp.automaton stp.trace
                        [certStep state .internal (some t) none] =
                        CertClose.mk fr st au tr ce := Option.some.inj hres
                    cases h'
                    have hk' : k ≤ k' := by omega
                    have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                    rw [heq]
                    simp only [certClose, ht, hnext, hstep]
                | some next =>
                    -- the run follows the transition and closes again
                    simp only [hnext] at hres
                    obtain hcl | ⟨cr, hcl⟩ :=
                      Option.eq_none_or_eq_some (certClose k' next stp.automaton s b)
                    · simp only [hcl] at hres
                      simp at hres
                    · simp only [hcl] at hres
                      have h' : CertClose.mk cr.fuel cr.state cr.automaton (stp.trace ++ cr.trace)
                          (certStep state .internal (some t) (some next) :: cr.certificate) =
                          CertClose.mk fr st au tr ce := Option.some.inj hres
                      cases h'
                      have hcr : cr.fuel ≤ k' :=
                        certClose_fuel_le k' next stp.automaton s b cr hcl
                      have hk' : k ≤ k' := by omega
                      have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                      -- the closure of the run with the smaller fuel
                      have hcl' : certClose (k' - k) next stp.automaton s b =
                          some ⟨cr.fuel - k, cr.state, cr.automaton, cr.trace, cr.certificate⟩ :=
                        (ih k' (by omega)).1 next stp.automaton s cr hcl |>.1 k hk
                      rw [heq]
                      simp only [certClose, ht, hnext, hstep, hcl']
        · -- the number of transitions the closure has consumed
          cases n with
          | zero =>
              simp only [certClose] at hres
              simp at hres
          | succ k' =>
              by_cases hlook : lookup m state .internal = none
              · simp only [certClose, hlook] at hres
                have h' : CertClose.mk (Nat.succ k') state m [] [] =
                    CertClose.mk fr st au tr ce := Option.some.inj hres
                cases h'
                simp only [List.length_nil]
                omega
              · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
                simp only [certClose, ht] at hres
                generalize hstep : step state .internal m s b = stp at hres
                cases hnext : stp.nextState with
                | none =>
                    simp only [hnext] at hres
                    have h' : CertClose.mk (Nat.succ k') state stp.automaton stp.trace
                        [certStep state .internal (some t) none] =
                        CertClose.mk fr st au tr ce := Option.some.inj hres
                    cases h'
                    simp only [List.length_cons]
                    omega
                | some next =>
                    simp only [hnext] at hres
                    obtain hcl | ⟨cr, hcl⟩ :=
                      Option.eq_none_or_eq_some (certClose k' next stp.automaton s b)
                    · simp only [hcl] at hres
                      simp at hres
                    · simp only [hcl] at hres
                      have h' : CertClose.mk cr.fuel cr.state cr.automaton (stp.trace ++ cr.trace)
                          (certStep state .internal (some t) (some next) :: cr.certificate) =
                          CertClose.mk fr st au tr ce := Option.some.inj hres
                      cases h'
                      have hcount : k' - cr.fuel ≤ cr.certificate.length :=
                        (ih k' (by omega)).1 next stp.automaton s cr hcl |>.2
                      have hcr : cr.fuel ≤ k' :=
                        certClose_fuel_le k' next stp.automaton s b cr hcl
                      simp only [List.length_cons]
                      omega
  -- the loop
  have hB : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r → CertLoopShift b n input state m s r := by
    intro input state m s r hres
    cases r with
    | mk fr acc tr ce au =>
        refine ⟨?_, ?_⟩
        · intro k hk
          cases n with
          | zero =>
              simp only [certLoop] at hres
              simp at hres
          | succ k' =>
              cases input with
              | nil =>
                  -- the input is over: the run accepts when it is at an accepting state
                  simp only [certLoop] at hres
                  have h' : CertResult.mk (Nat.succ k') (memString state m.accepting) [] [] m =
                      CertResult.mk fr acc tr ce au := Option.some.inj hres
                  cases h'
                  have hk' : k ≤ k' := by omega
                  have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                  rw [heq]
                  simp only [certLoop]
              | cons symbol input =>
                  by_cases hlook : lookup m state (.symbol symbol) = none
                  · -- there is no transition to follow: the run rejects
                    simp only [certLoop, hlook] at hres
                    have h' : CertResult.mk (Nat.succ k') false
                        (step state (.symbol symbol) m s b).trace
                        [certStep state (.symbol symbol) none none] m =
                        CertResult.mk fr acc tr ce au := Option.some.inj hres
                    cases h'
                    have hk' : k ≤ k' := by omega
                    have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                    rw [heq]
                    simp only [certLoop, hlook]
                  · -- the run follows a transition
                    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
                    simp only [certLoop, ht] at hres
                    generalize hstep : step state (.symbol symbol) m s b = stp at hres
                    cases hnext : stp.nextState with
                    | none =>
                        -- the transition is gone: the run rejects
                        simp only [hnext] at hres
                        have h' : CertResult.mk (Nat.succ k') false stp.trace
                            [certStep state (.symbol symbol) (some t) none] stp.automaton =
                            CertResult.mk fr acc tr ce au := Option.some.inj hres
                        cases h'
                        have hk' : k ≤ k' := by omega
                        have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                        rw [heq]
                        simp only [certLoop, ht, hnext, hstep]
                    | some next =>
                        -- the run follows the transition and closes again
                        simp only [hnext] at hres
                        obtain hcl | ⟨cr, hcl⟩ :=
                          Option.eq_none_or_eq_some (certClose k' next stp.automaton s b)
                        · simp only [hcl] at hres
                          simp at hres
                        · simp only [hcl] at hres
                          obtain hloop | ⟨lr, hloop⟩ :=
                            Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                          · simp only [hloop] at hres
                            simp at hres
                          · simp only [hloop] at hres
                            have h' : CertResult.mk lr.fuel lr.accepted (stp.trace ++ cr.trace ++ lr.trace)
                                (certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++ lr.certificate)
                                lr.automaton = CertResult.mk fr acc tr ce au := Option.some.inj hres
                            cases h'
                            have hcr : cr.fuel ≤ k' :=
                              certClose_fuel_le k' next stp.automaton s b cr hcl
                            have hlr : lr.fuel ≤ cr.fuel :=
                              certLoop_fuel_le cr.fuel input cr.state cr.automaton s b lr hloop
                            have hk' : k ≤ k' := by omega
                            have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                            -- the closure of the run with the smaller fuel
                            have hcl' : certClose (k' - k) next stp.automaton s b =
                                some ⟨cr.fuel - k, cr.state, cr.automaton, cr.trace, cr.certificate⟩ :=
                              (ih k' (by omega)).1 next stp.automaton s cr hcl |>.1 k (by omega)
                            -- the loop of the run with the smaller fuel
                            have hlt : cr.fuel < Nat.succ k' := by omega
                            have hloop' : certLoop (cr.fuel - k) input cr.state cr.automaton s b =
                                some ⟨lr.fuel - k, lr.accepted, lr.trace, lr.certificate, lr.automaton⟩ := by
                              have h := (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
                              exact h.1 k (by omega)
                            rw [heq]
                            simp only [certLoop, ht, hnext, hstep, hcl', hloop']
        · -- the number of transitions the loop has consumed
          cases n with
          | zero =>
              simp only [certLoop] at hres
              simp at hres
          | succ k' =>
              cases input with
              | nil =>
                  simp only [certLoop] at hres
                  have h' : CertResult.mk (Nat.succ k') (memString state m.accepting) [] [] m =
                      CertResult.mk fr acc tr ce au := Option.some.inj hres
                  cases h'
                  simp only [List.length_nil]
                  omega
              | cons symbol input =>
                  by_cases hlook : lookup m state (.symbol symbol) = none
                  · simp only [certLoop, hlook] at hres
                    have h' : CertResult.mk (Nat.succ k') false
                        (step state (.symbol symbol) m s b).trace
                        [certStep state (.symbol symbol) none none] m =
                        CertResult.mk fr acc tr ce au := Option.some.inj hres
                    cases h'
                    simp only [List.length_cons]
                    omega
                  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
                    simp only [certLoop, ht] at hres
                    generalize hstep : step state (.symbol symbol) m s b = stp at hres
                    cases hnext : stp.nextState with
                    | none =>
                        simp only [hnext] at hres
                        have h' : CertResult.mk (Nat.succ k') false stp.trace
                            [certStep state (.symbol symbol) (some t) none] stp.automaton =
                            CertResult.mk fr acc tr ce au := Option.some.inj hres
                        cases h'
                        simp only [List.length_cons]
                        omega
                    | some next =>
                        simp only [hnext] at hres
                        obtain hcl | ⟨cr, hcl⟩ :=
                          Option.eq_none_or_eq_some (certClose k' next stp.automaton s b)
                        · simp only [hcl] at hres
                          simp at hres
                        · simp only [hcl] at hres
                          obtain hloop | ⟨lr, hloop⟩ :=
                            Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                          · simp only [hloop] at hres
                            simp at hres
                          · simp only [hloop] at hres
                            have h' : CertResult.mk lr.fuel lr.accepted (stp.trace ++ cr.trace ++ lr.trace)
                                (certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++ lr.certificate)
                                lr.automaton = CertResult.mk fr acc tr ce au := Option.some.inj hres
                            cases h'
                            have hcr : cr.fuel ≤ k' :=
                              certClose_fuel_le k' next stp.automaton s b cr hcl
                            have hlr : lr.fuel ≤ cr.fuel :=
                              certLoop_fuel_le cr.fuel input cr.state cr.automaton s b lr hloop
                            have hcountC : k' - cr.fuel ≤ cr.certificate.length :=
                              (ih k' (by omega)).1 next stp.automaton s cr hcl |>.2
                            have hcountL : cr.fuel - lr.fuel ≤ lr.certificate.length := by
                              have h := (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
                              exact h.2
                            simp only [List.length_cons, List.length_append]
                            omega
  -- the recognition
  have hA : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r → CertAuxShift b n input state m s r := by
    intro input state m s r hres
    cases r with
    | mk fr acc tr ce au =>
        refine ⟨?_, ?_⟩
        · intro k hk
          cases n with
          | zero =>
              simp only [certAux] at hres
              simp at hres
          | succ k' =>
              simp only [certAux] at hres
              obtain hcl | ⟨cr, hcl⟩ :=
                Option.eq_none_or_eq_some (certClose (Nat.succ k') state m s b)
              · simp only [hcl] at hres
                simp at hres
              · simp only [hcl] at hres
                obtain hloop | ⟨lr, hloop⟩ :=
                  Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                · simp only [hloop] at hres
                  simp at hres
                · simp only [hloop] at hres
                  have h' : CertResult.mk lr.fuel lr.accepted (cr.trace ++ lr.trace)
                      (cr.certificate ++ lr.certificate) lr.automaton =
                      CertResult.mk fr acc tr ce au := Option.some.inj hres
                  cases h'
                  have hcr : cr.fuel ≤ Nat.succ k' :=
                    certClose_fuel_le (Nat.succ k') state m s b cr hcl
                  have hlr : lr.fuel ≤ cr.fuel :=
                    certLoop_fuel_le cr.fuel input cr.state cr.automaton s b lr hloop
                  have hk' : k ≤ k' := by omega
                  have heq : Nat.succ k' - k = Nat.succ (k' - k) := by omega
                  -- the closure of the run with the smaller fuel
                  have hcl' : certClose (Nat.succ (k' - k)) state m s b =
                      some ⟨cr.fuel - k, cr.state, cr.automaton, cr.trace, cr.certificate⟩ := by
                    rw [← heq]
                    exact hC state m s cr hcl |>.1 k (by omega)
                  -- the loop of the run with the smaller fuel
                  have hloop' : certLoop (cr.fuel - k) input cr.state cr.automaton s b =
                      some ⟨lr.fuel - k, lr.accepted, lr.trace, lr.certificate, lr.automaton⟩ := by
                    by_cases hcase : cr.fuel = Nat.succ k'
                    · rw [hcase] at hloop
                      rw [hcase]
                      exact hB input cr.state cr.automaton s lr hloop |>.1 k hk
                    · have hlt : cr.fuel < Nat.succ k' := by omega
                      have h := (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
                      exact h.1 k hk
                  rw [heq]
                  simp only [certAux, hcl', hloop']
        · -- the number of transitions the recognition has consumed
          cases n with
          | zero =>
              simp only [certAux] at hres
              simp at hres
          | succ k' =>
              simp only [certAux] at hres
              obtain hcl | ⟨cr, hcl⟩ :=
                Option.eq_none_or_eq_some (certClose (Nat.succ k') state m s b)
              · simp only [hcl] at hres
                simp at hres
              · simp only [hcl] at hres
                obtain hloop | ⟨lr, hloop⟩ :=
                  Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                · simp only [hloop] at hres
                  simp at hres
                · simp only [hloop] at hres
                  have h' : CertResult.mk lr.fuel lr.accepted (cr.trace ++ lr.trace)
                      (cr.certificate ++ lr.certificate) lr.automaton =
                      CertResult.mk fr acc tr ce au := Option.some.inj hres
                  cases h'
                  have hcr : cr.fuel ≤ Nat.succ k' :=
                    certClose_fuel_le (Nat.succ k') state m s b cr hcl
                  have hlr : lr.fuel ≤ cr.fuel :=
                    certLoop_fuel_le cr.fuel input cr.state cr.automaton s b lr hloop
                  have hcountC : Nat.succ k' - cr.fuel ≤ cr.certificate.length :=
                    hC state m s cr hcl |>.2
                  have hcountL : cr.fuel - lr.fuel ≤ lr.certificate.length := by
                    by_cases hcase : cr.fuel = Nat.succ k'
                    · rw [hcase] at hloop
                      rw [hcase]
                      exact hB input cr.state cr.automaton s lr hloop |>.2
                    · have hlt : cr.fuel < Nat.succ k' := by omega
                      have h := (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
                      exact h.2
                  simp only [List.length_append]
                  omega
  exact ⟨hC, hB, hA⟩

/-! ## The rendering of a certificate -/

open scoped List

/--
The line of the trace that a step of a certificate renders to.

A step that finds a transition renders to the line of the transition, and a
step that finds none renders to the line of the missing transition.
-/
def certStepLine (state : String) (label : Label) (t : Option Transition) : String :=
  match t with
  | some tr => traceStep state label tr
  | none => traceStepNull state label

/--
The rendering of a certificate: the lines of the trace that the steps of the
certificate render to, in order.
-/
def certRender : Certificate → Trace
  | [] => []
  | c :: cs => certStepLine c.state c.label c.transition :: certRender cs

/-- The rendering of a certificate is the rendering of its steps, appended. -/
theorem certRender_append (c₁ c₂ : Certificate) :
    certRender (c₁ ++ c₂) = certRender c₁ ++ certRender c₂ := by
  induction c₁ with
  | nil => rfl
  | cons c cs ih => simp only [certRender, ih, List.cons_append]

/--
The trace of a step that follows a transition begins with the line of the
transition.
-/
theorem step_trace_transition (state : String) (label : Label) (m : Automaton)
    (s : Option Strategy) (b : Budget) (t : Transition)
    (ht : lookup m state label = some t) :
    (step state label m s b).trace = traceStep state label t :: (step state label m s b).trace.tail := by
  simp only [step, ht]
  simp only [List.cons_append, List.tail_cons]

/--
The trace of a step that finds no transition is the line of the missing
transition.
-/
theorem step_trace_none (state : String) (label : Label) (m : Automaton)
    (s : Option Strategy) (b : Budget) (ht : lookup m state label = none) :
    (step state label m s b).trace = traceStepNull state label :: (step state label m s b).trace.tail := by
  simp only [step, ht]
  simp only [List.tail_cons]

/--
A sublist of a list is a sublist of the list with other elements in front of
it.
-/
theorem sublist_append_front {α : Type} {l₁ l₂ : List α} (h : l₁ <+ l₂)
    (rest : List α) : l₁ <+ rest ++ l₂ := by
  induction rest with
  | nil => simpa using h
  | cons a rest ih =>
      rw [List.cons_append]
      exact ih.cons a

/--
The agreement of the rendering of a certificate and the trace of the run: the
conjunction of the three halves, so that the induction on the fuel of the run
is mutual.

The rendering of the certificate of a run is a sublist of the trace of the
run: the lines of the trace that the steps of the certificate render to are
the lines of the trace that report the steps of the run, in order.
-/
def CertRenderAgree (b : Budget) (n : Nat) : Prop :=
  (∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r → certRender r.certificate <+ r.trace) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r → certRender r.certificate <+ r.trace) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r → certRender r.certificate <+ r.trace)

/--
The rendering of the certificate of a run is a sublist of the trace of the
run.

The lines of the trace that report the steps of the run are the rendering of
the certificate: the certificate records the state, the label and the
transition of every step of the run, and the rendering of the certificate is
the list of the lines of the trace that report them.

The proof is a strong induction on the number of transitions of the run, and
the three halves of the induction are the closure, the loop that reads the
input, and the recognition, as in the theorem of the agreement.
-/
theorem cert_render (b : Budget) : ∀ n : Nat, CertRenderAgree b n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [CertRenderAgree]
  -- the closure
  have hC : ∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r → certRender r.certificate <+ r.trace := by
    intro state m s r hres
    cases n with
    | zero =>
        simp only [certClose] at hres
        simp at hres
    | succ k =>
        by_cases hlook : lookup m state .internal = none
        · -- the run comes to rest at once
          simp only [certClose, hlook] at hres
          have h' : CertClose.mk (Nat.succ k) state m [] [] = r := Option.some.inj hres
          cases h'
          simp only [certRender, List.nil_sublist]
        · -- the run follows an internal transition
          obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
          simp only [certClose, ht] at hres
          generalize hstep : step state .internal m s b = stp at hres
          cases hnext : stp.nextState with
          | none =>
              -- the transition is gone: the run comes to rest
              simp only [hnext] at hres
              have h' : CertClose.mk (Nat.succ k) state stp.automaton stp.trace
                  [certStep state .internal (some t) none] = r := Option.some.inj hres
              cases h'
              have htr : stp.trace = traceStep state .internal t :: stp.trace.tail := by
                rw [← hstep]
                exact step_trace_transition state .internal m s b t ht
              simp only [certRender, certStepLine, certStep]
              rw [htr]
              simp only [List.cons_sublist_cons, List.nil_sublist]
          | some next =>
              -- the run follows the transition and closes again
              simp only [hnext] at hres
              obtain hcl | ⟨cr, hcl⟩ :=
                Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
              · simp only [hcl] at hres
                simp at hres
              · simp only [hcl] at hres
                have h' : CertClose.mk cr.fuel cr.state cr.automaton (stp.trace ++ cr.trace)
                    (certStep state .internal (some t) (some next) :: cr.certificate) = r :=
                  Option.some.inj hres
                cases h'
                have htr : stp.trace = traceStep state .internal t :: stp.trace.tail := by
                  rw [← hstep]
                  exact step_trace_transition state .internal m s b t ht
                have hrec : certRender cr.certificate <+ cr.trace :=
                  (ih k (by omega)).1 next stp.automaton s cr hcl
                simp only [certRender, certStepLine, certStep]
                rw [htr]
                simp only [List.cons_append, List.cons_sublist_cons]
                exact sublist_append_front hrec stp.trace.tail
  -- the loop
  have hB : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r → certRender r.certificate <+ r.trace := by
    intro input state m s r hres
    cases n with
    | zero =>
        simp only [certLoop] at hres
        simp at hres
    | succ k =>
        cases input with
        | nil =>
            -- the input is over: the run accepts when it is at an accepting state
            simp only [certLoop] at hres
            have h' : CertResult.mk (Nat.succ k) (memString state m.accepting) [] [] m = r :=
              Option.some.inj hres
            cases h'
            simp only [certRender, List.nil_sublist]
        | cons symbol input =>
            by_cases hlook : lookup m state (.symbol symbol) = none
            · -- there is no transition to follow: the run rejects
              simp only [certLoop, hlook] at hres
              have h' : CertResult.mk (Nat.succ k) false (step state (.symbol symbol) m s b).trace
                  [certStep state (.symbol symbol) none none] m = r := Option.some.inj hres
              cases h'
              have htr : (step state (.symbol symbol) m s b).trace =
                  traceStepNull state (.symbol symbol) ::
                    (step state (.symbol symbol) m s b).trace.tail :=
                step_trace_none state (.symbol symbol) m s b hlook
              simp only [certRender, certStepLine, certStep]
              rw [htr]
              simp only [List.cons_sublist_cons, List.nil_sublist]
            · -- the run follows a transition
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
              simp only [certLoop, ht] at hres
              generalize hstep : step state (.symbol symbol) m s b = stp at hres
              cases hnext : stp.nextState with
              | none =>
                  -- the transition is gone: the run rejects
                  simp only [hnext] at hres
                  have h' : CertResult.mk (Nat.succ k) false stp.trace
                      [certStep state (.symbol symbol) (some t) none] stp.automaton = r :=
                    Option.some.inj hres
                  cases h'
                  have htr : stp.trace = traceStep state (.symbol symbol) t :: stp.trace.tail := by
                    rw [← hstep]
                    exact step_trace_transition state (.symbol symbol) m s b t ht
                  simp only [certRender, certStepLine, certStep]
                  rw [htr]
                  simp only [List.cons_sublist_cons, List.nil_sublist]
              | some next =>
                  -- the run follows the transition and closes again
                  simp only [hnext] at hres
                  obtain hcl | ⟨cr, hcl⟩ :=
                    Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
                  · simp only [hcl] at hres
                    simp at hres
                  · simp only [hcl] at hres
                    obtain hloop | ⟨lr, hloop⟩ :=
                      Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                    · simp only [hloop] at hres
                      simp at hres
                    · simp only [hloop] at hres
                      have h' : CertResult.mk lr.fuel lr.accepted (stp.trace ++ cr.trace ++ lr.trace)
                          (certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++ lr.certificate)
                          lr.automaton = r := Option.some.inj hres
                      cases h'
                      have htr : stp.trace = traceStep state (.symbol symbol) t :: stp.trace.tail := by
                        rw [← hstep]
                        exact step_trace_transition state (.symbol symbol) m s b t ht
                      have hrecC : certRender cr.certificate <+ cr.trace :=
                        (ih k (by omega)).1 next stp.automaton s cr hcl
                      have hrecL : certRender lr.certificate <+ lr.trace := by
                        have hcr : cr.fuel ≤ k :=
                          certClose_fuel_le k next stp.automaton s b cr hcl
                        apply (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr
                        exact hloop
                      simp only [certRender, certStepLine, certStep, certRender_append]
                      rw [htr]
                      simp only [List.cons_append, List.cons_sublist_cons]
                      simpa only [List.append_assoc] using
                        sublist_append_front (List.Sublist.append hrecC hrecL) stp.trace.tail
  -- the recognition
  have hA : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r → certRender r.certificate <+ r.trace := by
    intro input state m s r hres
    cases n with
    | zero =>
        simp only [certAux] at hres
        simp at hres
    | succ k =>
        simp only [certAux] at hres
        obtain hcl | ⟨cr, hcl⟩ :=
          Option.eq_none_or_eq_some (certClose (Nat.succ k) state m s b)
        · simp only [hcl] at hres
          simp at hres
        · simp only [hcl] at hres
          obtain hloop | ⟨lr, hloop⟩ :=
            Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
          · simp only [hloop] at hres
            simp at hres
          · simp only [hloop] at hres
            have h' : CertResult.mk lr.fuel lr.accepted (cr.trace ++ lr.trace)
                (cr.certificate ++ lr.certificate) lr.automaton = r := Option.some.inj hres
            cases h'
            have hrecC : certRender cr.certificate <+ cr.trace := hC state m s cr hcl
            have hrecL : certRender lr.certificate <+ lr.trace := by
              have hcr : cr.fuel ≤ Nat.succ k :=
                certClose_fuel_le (Nat.succ k) state m s b cr hcl
              by_cases hcase : cr.fuel = Nat.succ k
              · rw [hcase] at hloop
                exact hB input cr.state cr.automaton s lr hloop
              · have hlt : cr.fuel < Nat.succ k := by omega
                exact (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
            simp only [certRender_append]
            exact List.Sublist.append hrecC hrecL
  exact ⟨hC, hB, hA⟩

/--
The rendering of the certificate of a run is a sublist of the trace of the
run.
-/
theorem certRun_render (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (r : CertResult) (h : certRun input m s b = some r) :
    certRender r.certificate <+ r.trace := by
  have h' := (cert_render b b.maxSteps).2.2 input m.start m s r h
  exact h'

/-! ## More transitions, the same certificate -/

/--
The closure of a certified run under more transitions: the closure with more
transitions, and the number of transitions it has left.

The closure follows the same transitions, and its certificate and its trace
are the same, when it is given more transitions; the number of transitions it
has left grows with the ones it is given.
-/
def CertCloseMono (b : Budget) (n : Nat) (state : String) (m : Automaton)
    (s : Option Strategy) : CertClose → Prop
  | ⟨fuel, st, au, tr, c⟩ =>
    ∀ (n' : Nat), n ≤ n' →
      ∃ (fuel' : Nat),
        certClose n' state m s b = some ⟨fuel', st, au, tr, c⟩ ∧ fuel' = fuel + (n' - n)

/--
The loop of a certified run under more transitions: the loop with more
transitions, and the number of transitions it has left.
-/
def CertLoopMono (b : Budget) (n : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) : CertResult → Prop
  | ⟨fuel, acc, tr, c, au⟩ =>
    ∀ (n' : Nat), n ≤ n' →
      ∃ (fuel' : Nat),
        certLoop n' input state m s b = some ⟨fuel', acc, tr, c, au⟩ ∧ fuel' = fuel + (n' - n)

/--
The recognition of a certified run under more transitions: the recognition
with more transitions, and the number of transitions it has left.
-/
def CertAuxMono (b : Budget) (n : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) : CertResult → Prop
  | ⟨fuel, acc, tr, c, au⟩ =>
    ∀ (n' : Nat), n ≤ n' →
      ∃ (fuel' : Nat),
        certAux n' input state m s b = some ⟨fuel', acc, tr, c, au⟩ ∧ fuel' = fuel + (n' - n)

/--
The agreement of the certified run and the run under more transitions: the
conjunction of the three halves, so that the induction on the number of
transitions of the run is mutual.
-/
def CertMono (b : Budget) (n : Nat) : Prop :=
  (∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r → CertCloseMono b n state m s r) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r → CertLoopMono b n input state m s r) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r → CertAuxMono b n input state m s r)

/--
The certified run and the run agree under more transitions: the run follows
the same steps, keeps the same certificate and the same trace, when it is
given more transitions to follow.

The proof is a strong induction on the number of transitions of the run, and
the three halves of the induction are the closure, the loop that reads the
input, and the recognition, as in the theorem of the agreement.
-/
theorem cert_mono (b : Budget) : ∀ n : Nat, CertMono b n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [CertMono]
  -- the closure
  have hC : ∀ (state : String) (m : Automaton) (s : Option Strategy) (r : CertClose),
      certClose n state m s b = some r → CertCloseMono b n state m s r := by
    intro state m s r hres
    cases r with
    | mk fr st au tr ce =>
        intro n' hn
        refine ⟨fr + (n' - n), ?_, ?_⟩
        · cases n with
          | zero =>
              simp only [certClose] at hres
              simp at hres
          | succ k =>
              cases n' with
              | zero => omega
              | succ n'' =>
                  by_cases hlook : lookup m state .internal = none
                  · -- the run comes to rest at once
                    simp only [certClose, hlook] at hres
                    have h' : CertClose.mk (Nat.succ k) state m [] [] =
                        CertClose.mk fr st au tr ce := Option.some.inj hres
                    cases h'
                    simp only [certClose, hlook]
                    have hfuel : Nat.succ k + (Nat.succ n'' - Nat.succ k) = Nat.succ n'' := by
                      omega
                    simp only [hfuel]
                  · -- the run follows an internal transition
                    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
                    simp only [certClose, ht] at hres
                    generalize hstep : step state .internal m s b = stp at hres
                    cases hnext : stp.nextState with
                    | none =>
                        -- the transition is gone: the run comes to rest
                        simp only [hnext] at hres
                        have h' : CertClose.mk (Nat.succ k) state stp.automaton stp.trace
                            [certStep state .internal (some t) none] =
                            CertClose.mk fr st au tr ce := Option.some.inj hres
                        cases h'
                        simp only [certClose, ht, hnext, hstep]
                        have hfuel : Nat.succ k + (Nat.succ n'' - Nat.succ k) = Nat.succ n'' := by
                          omega
                        simp only [hfuel]
                    | some next =>
                        -- the run follows the transition and closes again
                        simp only [hnext] at hres
                        obtain hcl | ⟨cr, hcl⟩ :=
                          Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
                        · simp only [hcl] at hres
                          simp at hres
                        · simp only [hcl] at hres
                          have h' : CertClose.mk cr.fuel cr.state cr.automaton (stp.trace ++ cr.trace)
                              (certStep state .internal (some t) (some next) :: cr.certificate) =
                              CertClose.mk fr st au tr ce := Option.some.inj hres
                          cases h'
                          -- the closure of the run with the larger number of transitions
                          have hmono := (ih k (by omega)).1 next stp.automaton s cr hcl
                          obtain ⟨fuel', hcl', hrel⟩ := hmono n'' (by omega)
                          simp only [certClose, ht, hnext, hstep, hcl']
                          have hfuel : fuel' = cr.fuel + (Nat.succ n'' - Nat.succ k) := by
                            omega
                          simp only [hfuel]
        · rfl
  -- the loop
  have hB : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certLoop n input state m s b = some r → CertLoopMono b n input state m s r := by
    intro input state m s r hres
    cases r with
    | mk fr acc tr ce au =>
        intro n' hn
        refine ⟨fr + (n' - n), ?_, ?_⟩
        · cases n with
          | zero =>
              simp only [certLoop] at hres
              simp at hres
          | succ k =>
              cases n' with
              | zero => omega
              | succ n'' =>
                  cases input with
                  | nil =>
                      -- the input is over: the run accepts when it is at an accepting state
                      simp only [certLoop] at hres
                      have h' : CertResult.mk (Nat.succ k) (memString state m.accepting) [] [] m =
                          CertResult.mk fr acc tr ce au := Option.some.inj hres
                      cases h'
                      simp only [certLoop]
                      have hfuel : Nat.succ k + (Nat.succ n'' - Nat.succ k) = Nat.succ n'' := by
                        omega
                      simp only [hfuel]
                  | cons symbol input =>
                      by_cases hlook : lookup m state (.symbol symbol) = none
                      · -- there is no transition to follow: the run rejects
                        simp only [certLoop, hlook] at hres
                        have h' : CertResult.mk (Nat.succ k) false
                            (step state (.symbol symbol) m s b).trace
                            [certStep state (.symbol symbol) none none] m =
                            CertResult.mk fr acc tr ce au := Option.some.inj hres
                        cases h'
                        simp only [certLoop, hlook]
                        have hfuel : Nat.succ k + (Nat.succ n'' - Nat.succ k) = Nat.succ n'' := by
                          omega
                        simp only [hfuel]
                      · -- the run follows a transition
                        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
                        simp only [certLoop, ht] at hres
                        generalize hstep : step state (.symbol symbol) m s b = stp at hres
                        cases hnext : stp.nextState with
                        | none =>
                            -- the transition is gone: the run rejects
                            simp only [hnext] at hres
                            have h' : CertResult.mk (Nat.succ k) false stp.trace
                                [certStep state (.symbol symbol) (some t) none] stp.automaton =
                                CertResult.mk fr acc tr ce au := Option.some.inj hres
                            cases h'
                            simp only [certLoop, ht, hnext, hstep]
                            have hfuel : Nat.succ k + (Nat.succ n'' - Nat.succ k) = Nat.succ n'' := by
                              omega
                            simp only [hfuel]
                        | some next =>
                            -- the run follows the transition and closes again
                            simp only [hnext] at hres
                            obtain hcl | ⟨cr, hcl⟩ :=
                              Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
                            · simp only [hcl] at hres
                              simp at hres
                            · simp only [hcl] at hres
                              obtain hloop | ⟨lr, hloop⟩ :=
                                Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                              · simp only [hloop] at hres
                                simp at hres
                              · simp only [hloop] at hres
                                have h' : CertResult.mk lr.fuel lr.accepted
                                    (stp.trace ++ cr.trace ++ lr.trace)
                                    (certStep state (.symbol symbol) (some t) (some next) :: cr.certificate ++
                                      lr.certificate)
                                    lr.automaton = CertResult.mk fr acc tr ce au := Option.some.inj hres
                                cases h'
                                -- the closure of the run with the larger number of transitions
                                have hmonoC := (ih k (by omega)).1 next stp.automaton s cr hcl
                                obtain ⟨fuel', hcl', hrel⟩ := hmonoC n'' (by omega)
                                -- the loop of the run with the larger number of transitions
                                have hcr : cr.fuel ≤ k :=
                                  certClose_fuel_le k next stp.automaton s b cr hcl
                                have hmonoL :=
                                  (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
                                obtain ⟨fuel'', hloop', hrel'⟩ := hmonoL fuel' (by omega)
                                simp only [certLoop, ht, hnext, hstep, hcl', hloop']
                                have hsub : fuel' - cr.fuel = n'' - k := by
                                  rw [hrel]
                                  exact Nat.add_sub_cancel_left _ _
                                have hdiff : Nat.succ n'' - Nat.succ k = n'' - k :=
                                  Nat.succ_sub_succ _ _
                                have hfuel : fuel'' = lr.fuel + (Nat.succ n'' - Nat.succ k) := by
                                  calc fuel'' = lr.fuel + (fuel' - cr.fuel) := hrel'
                                    _ = lr.fuel + (n'' - k) := by rw [hsub]
                                    _ = lr.fuel + (Nat.succ n'' - Nat.succ k) := by rw [hdiff]
                                simp only [hfuel]
        · rfl
  -- the recognition
  have hA : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : CertResult),
      certAux n input state m s b = some r → CertAuxMono b n input state m s r := by
    intro input state m s r hres
    cases r with
    | mk fr acc tr ce au =>
        intro n' hn
        refine ⟨fr + (n' - n), ?_, ?_⟩
        · cases n with
          | zero =>
              simp only [certAux] at hres
              simp at hres
          | succ k =>
              cases n' with
              | zero => omega
              | succ n'' =>
                  simp only [certAux] at hres
                  obtain hcl | ⟨cr, hcl⟩ :=
                    Option.eq_none_or_eq_some (certClose (Nat.succ k) state m s b)
                  · simp only [hcl] at hres
                    simp at hres
                  · simp only [hcl] at hres
                    obtain hloop | ⟨lr, hloop⟩ :=
                      Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                    · simp only [hloop] at hres
                      simp at hres
                    · simp only [hloop] at hres
                      have h' : CertResult.mk lr.fuel lr.accepted (cr.trace ++ lr.trace)
                          (cr.certificate ++ lr.certificate) lr.automaton =
                          CertResult.mk fr acc tr ce au := Option.some.inj hres
                      cases h'
                      -- the closure of the run with the larger number of transitions
                      have hcr : cr.fuel ≤ Nat.succ k :=
                        certClose_fuel_le (Nat.succ k) state m s b cr hcl
                      have hmonoC := hC state m s cr hcl
                      obtain ⟨fuel', hcl', hrel⟩ := hmonoC (Nat.succ n'') (by omega)
                      -- the loop of the run with the larger number of transitions
                      by_cases hcase : cr.fuel = Nat.succ k
                      · rw [hcase] at hloop
                        have hmonoL := hB input cr.state cr.automaton s lr hloop
                        obtain ⟨fuel'', hloop', hrel'⟩ := hmonoL fuel' (by omega)
                        simp only [certAux, hcl', hloop']
                        have hsub : fuel' - Nat.succ k = Nat.succ n'' - Nat.succ k := by
                          rw [hrel, hcase]
                          exact Nat.add_sub_cancel_left _ _
                        have hfuel : fuel'' = lr.fuel + (Nat.succ n'' - Nat.succ k) := by
                          calc fuel'' = lr.fuel + (fuel' - Nat.succ k) := hrel'
                            _ = lr.fuel + (Nat.succ n'' - Nat.succ k) := by rw [hsub]
                        simp only [hfuel]
                      · have hlt : cr.fuel < Nat.succ k := by omega
                        have hmonoL :=
                          (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s lr hloop
                        obtain ⟨fuel'', hloop', hrel'⟩ := hmonoL fuel' (by omega)
                        simp only [certAux, hcl', hloop']
                        have hsub : fuel' - cr.fuel = Nat.succ n'' - Nat.succ k := by
                          rw [hrel]
                          exact Nat.add_sub_cancel_left _ _
                        have hfuel : fuel'' = lr.fuel + (Nat.succ n'' - Nat.succ k) := by
                          calc fuel'' = lr.fuel + (fuel' - cr.fuel) := hrel'
                            _ = lr.fuel + (Nat.succ n'' - Nat.succ k) := by rw [hsub]
                        simp only [hfuel]
        · rfl
  exact ⟨hC, hB, hA⟩

/--
The closure of the certified run reads the budget through the fuel of the
evaluation and the fuel of the rewriting; it does not read the number of
transitions.
-/
theorem certClose_cong (b b' : Budget) (h : b.evalFuel = b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (n : Nat) (state : String) (m : Automaton)
    (s : Option Strategy) :
    certClose n state m s b = certClose n state m s b' := by
  induction n generalizing state m s with
  | zero => rfl
  | succ n ih =>
      simp only [certClose]
      cases h1 : lookup m state .internal with
      | none => rfl
      | some t =>
          simp only [step_cong h h2]
          cases h2 : (step state .internal m s b').nextState with
          | none => rfl
          | some next =>
              simp only
              rw [ih next (step state .internal m s b').automaton s]

/--
The loop of the certified run reads the budget through the fuel of the
evaluation and the fuel of the rewriting; it does not read the number of
transitions.
-/
theorem certLoop_cong (b b' : Budget) (h : b.evalFuel = b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (n : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) :
    certLoop n input state m s b = certLoop n input state m s b' := by
  revert input state m s
  refine Nat.strong_induction_on n ?_
  intro n ih input state m s
  cases n with
  | zero =>
      simp only [certLoop]
  | succ k =>
      cases input with
      | nil =>
          simp only [certLoop]
      | cons symbol input =>
          simp only [certLoop]
          simp only [step_cong h h2]
          cases h1 : (step state (.symbol symbol) m s b').nextState with
          | none => rfl
          | some next =>
              simp only
              rw [certClose_cong b b' h h2 k next (step state (.symbol symbol) m s b').automaton s]
              cases h2 : certClose k next (step state (.symbol symbol) m s b').automaton s b' with
              | none => rfl
              | some res =>
                  simp only
                  have hle : res.fuel ≤ k :=
                    certClose_fuel_le k next (step state (.symbol symbol) m s b').automaton s b' res h2
                  rw [ih res.fuel (by omega) input res.state res.automaton s]

/--
The recognition of the certified run reads the budget through the fuel of the
evaluation and the fuel of the rewriting; it does not read the number of
transitions.
-/
theorem certAux_cong (b b' : Budget) (h : b.evalFuel = b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (n : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) :
    certAux n input state m s b = certAux n input state m s b' := by
  revert input state m s
  refine Nat.strong_induction_on n ?_
  intro n ih input state m s
  cases n with
  | zero =>
      simp only [certAux]
  | succ k =>
      simp only [certAux]
      rw [certClose_cong b b' h h2 (Nat.succ k) state m s]
      cases h1 : certClose (Nat.succ k) state m s b' with
      | none => rfl
      | some res =>
          simp only
          rw [certLoop_cong b b' h h2 res.fuel input res.state res.automaton s]

/--
The certified run does not read the number of transitions of the budget.
-/
theorem certAux_maxSteps (input : List String) (state : String) (m : Automaton)
    (s : Option Strategy) (n : Nat) (b : Budget) (F : Nat) :
    certAux n input state m s (b.withMaxSteps F) = certAux n input state m s b :=
  certAux_cong (b.withMaxSteps F) b rfl rfl n input state m s

/--
The certified run of a program terminates with the same certificate, and with
the same trace, when it is allowed any larger number of transitions.
-/
theorem certRun_mono (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (r : CertResult) (n : Nat) (h : b.maxSteps ≤ n)
    (hr : certRun input m s b = some r) :
    ∃ (r' : CertResult),
      certRun input m s (b.withMaxSteps n) = some r' ∧
        r'.certificate = r.certificate ∧ r'.trace = r.trace ∧ r'.accepted = r.accepted := by
  have hmono := (cert_mono b b.maxSteps).2.2 input m.start m s r hr
  obtain ⟨fuel', hres, hrel⟩ := hmono n h
  refine ⟨⟨fuel', r.accepted, r.trace, r.certificate, r.automaton⟩, ?_, rfl, rfl, rfl⟩
  show certAux n input m.start m s (b.withMaxSteps n) =
    some ⟨fuel', r.accepted, r.trace, r.certificate, r.automaton⟩
  rw [certAux_maxSteps, hres]

/-! ## The checker of a certificate -/

/--
The agreement of two steps of a certificate: the comparison of the steps says
that they are the same step.
-/
def CertStepAgree (a b : CertStep) : Prop :=
  a.state = b.state ∧ a.label = b.label ∧
    certTransitionEq a.transition b.transition = true ∧ certNextEq a.next b.next = true

/--
The agreement of two certificates: they have the same steps, in the same order,
and the steps agree.
-/
def CertificateAgree : Certificate → Certificate → Prop
  | [], [] => True
  | a :: as, b :: bs => CertStepAgree a b ∧ CertificateAgree as bs
  | _, _ => False

/-- The comparison of two steps of a certificate is the agreement of the steps. -/
theorem certStepEq_true_iff (a b : CertStep) : certStepEq a b = true ↔ CertStepAgree a b := by
  simp only [certStepEq, CertStepAgree, decide_eq_true_eq]

/-- The comparison of two certificates is the agreement of the certificates. -/
theorem certificateEq_true_iff (c₁ c₂ : Certificate) :
    certificateEq c₁ c₂ = true ↔ CertificateAgree c₁ c₂ := by
  induction c₁ generalizing c₂ with
  | nil =>
      cases c₂ with
      | nil => simp [certificateEq, CertificateAgree]
      | cons b bs => simp [certificateEq, CertificateAgree]
  | cons a as ih =>
      cases c₂ with
      | nil => simp [certificateEq, CertificateAgree]
      | cons b bs =>
          simp only [certificateEq, CertificateAgree, Bool.and_eq_true, certStepEq_true_iff, ih]

/--
The transitions that two steps of a certificate record agree: the transition of
one has the same source, the same label and the same target as the transition
of the other.
-/
theorem certTransitionEq_source (x y : Transition)
    (h : certTransitionEq (some x) (some y) = true) :
    x.source = y.source ∧ x.label = y.label ∧ x.target = y.target := by
  simp only [certTransitionEq, decide_eq_true_eq] at h
  exact h

/-- A step of a certificate that finds no transition agrees with a step that
finds none. -/
theorem certTransitionEq_none (t : Option Transition) (h : certTransitionEq t none = true) :
    t = none := by
  cases t with
  | none => rfl
  | some x => simp [certTransitionEq] at h

/-- The states that two steps of a certificate reach agree. -/
theorem certNextEq_some (x y : String) (h : certNextEq (some x) (some y) = true) : x = y := by
  simp only [certNextEq, decide_eq_true_eq] at h
  exact h

/-- Every certificate agrees with itself. -/
theorem certificateEq_refl (c : Certificate) : certificateEq c c = true := by
  rw [certificateEq_true_iff]
  induction c with
  | nil => trivial
  | cons a as ih =>
      have htrans : certTransitionEq a.transition a.transition = true := by
        cases a.transition with
        | none => rfl
        | some x => simp [certTransitionEq]
      have hnext : certNextEq a.next a.next = true := by
        cases a.next with
        | none => rfl
        | some x => simp [certNextEq]
      show CertStepAgree a a ∧ CertificateAgree as as
      exact ⟨⟨rfl, rfl, htrans, hnext⟩, ih⟩

/--
The checker of a certificate: it replays the run with as many transitions as
the certificate has entries, and it compares the certificate of the run with
the certificate that is claimed.  The result is nothing when the run does not
terminate within the transitions the certificate allows, or when the claimed
certificate is not the certificate of the run; it is the acceptance of the run
otherwise.
-/
def checkCert (input : List String) (m : Automaton) (s : Option Strategy) (b : Budget)
    (c : Certificate) : Option Bool :=
  match certRun input m s (b.withMaxSteps (c.length + 1)) with
  | none => none
  | some r =>
      match certificateEq r.certificate c with
      | true => some r.accepted
      | false => none

/--
The checker of a certificate is sound: a certificate that checks certifies the
outcome of the run.

The run that the checker replays is the run of the program with the budget of
the program, in which the number of transitions is the number of entries of
the certificate; the acceptance of that run is the acceptance the checker
returns.
-/
theorem checkCert_sound (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (c : Certificate) (acc : Bool) (h : checkCert input m s b c = some acc) :
    acceptedResult input m s (b.withMaxSteps (c.length + 1)) = some acc := by
  cases hc : certRun input m s (b.withMaxSteps (c.length + 1)) with
  | none =>
      simp [checkCert, hc] at h
  | some r =>
      simp [checkCert, hc] at h
      cases heq : certificateEq r.certificate c with
      | false =>
          simp [heq] at h
      | true =>
          simp [heq] at h
          have hacc : r.accepted = acc := by simpa using h
          rw [← hacc]
          -- the certified run agrees with the run
          have hcert : certAux (c.length + 1) input m.start m s (b.withMaxSteps (c.length + 1)) =
              some r := by
            simpa [certRun, Budget.withMaxSteps] using hc
          have hagree :=
            (cert_agree (b.withMaxSteps (c.length + 1)) (c.length + 1)).2.2 input m.start m s r hcert
          have hrec : recognize input m s (b.withMaxSteps (c.length + 1)) =
              some (r.accepted, r.trace) := by
            simpa [recognize, Budget.withMaxSteps] using hagree
          simp [acceptedResult, hrec]

/--
The checker of a certificate is complete: every run that terminates has a
certificate that checks.

The certificate of the run is the certificate the checker accepts: the checker
replays the run with the number of transitions the certificate has entries,
and the replay follows the same steps.
-/
theorem checkCert_complete (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (r : CertResult) (h : certRun input m s b = some r) :
    checkCert input m s b r.certificate = some r.accepted := by
  have hcert : certAux b.maxSteps input m.start m s b = some r := by
    simpa [certRun] using h
  -- the number of transitions the run has consumed is at most the number of
  -- entries of the certificate
  have hcount : b.maxSteps - r.fuel ≤ r.certificate.length :=
    (cert_shift b b.maxSteps).2.2 input m.start m s r hcert |>.2
  -- the result of the run with the number of transitions the certificate has
  -- entries
  have hres : ∃ (r' : CertResult),
      certAux (r.certificate.length + 1) input m.start m s b = some r' ∧
        r'.certificate = r.certificate ∧ r'.accepted = r.accepted := by
    by_cases hle : r.certificate.length + 1 ≤ b.maxSteps
    · -- the run with fewer transitions
      have hshift := (cert_shift b b.maxSteps).2.2 input m.start m s r hcert |>.1
      have hk : b.maxSteps - (r.certificate.length + 1) ≤ r.fuel - 1 := by omega
      have hrun := hshift (b.maxSteps - (r.certificate.length + 1)) hk
      refine ⟨⟨r.fuel - (b.maxSteps - (r.certificate.length + 1)), r.accepted, r.trace,
        r.certificate, r.automaton⟩, ?_, rfl, rfl⟩
      have heq : b.maxSteps - (b.maxSteps - (r.certificate.length + 1)) = r.certificate.length + 1 := by
        omega
      rw [heq] at hrun
      exact hrun
    · -- the run with more transitions
      have hmono := (cert_mono b b.maxSteps).2.2 input m.start m s r hcert
      obtain ⟨fuel', hrun, hrel⟩ := hmono (r.certificate.length + 1) (by omega)
      exact ⟨⟨fuel', r.accepted, r.trace, r.certificate, r.automaton⟩, hrun, rfl, rfl⟩
  obtain ⟨r', hrun, hcert', hacc'⟩ := hres
  -- the checker replays the run
  have hreplay : certRun input m s (b.withMaxSteps (r.certificate.length + 1)) = some r' := by
    show certAux (r.certificate.length + 1) input m.start m s
        (b.withMaxSteps (r.certificate.length + 1)) = some r'
    rw [certAux_maxSteps, hrun]
  unfold checkCert
  rw [hreplay]
  have heq : certificateEq r'.certificate r.certificate = true := by
    rw [hcert']
    exact certificateEq_refl r.certificate
  simp only [heq]
  rw [hacc']

/-! ## The termination of the certified run -/

/--
The termination of the certified run and of the run: the conjunction of the
three halves, so that the induction on the fuel of the run is mutual.

The closure of the run and the closure of the certified run terminate
together; the loop that reads the input and the loop of the certified run
terminate together; and the recognition and the certified recognition
terminate together.
-/
def CertTerminate (b : Budget) (n : Nat) : Prop :=
  (∀ (state : String) (m : Automaton) (s : Option Strategy),
      closeInternally n state m s b = none ↔ certClose n state m s b = none) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy),
      recognizeLoop n input state m s b = none ↔ certLoop n input state m s b = none) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy),
      recognizeAux n input state m s b = none ↔ certAux n input state m s b = none)

/--
The termination of the certified run entails the termination of the run: the
conjunction of the three halves, so that the induction on the fuel of the run
is mutual.

The certified closure is nothing only when the closure of the run is nothing
too; the certified loop is nothing only when the loop of the run is nothing
too; and the certified recognition is nothing only when the recognition of the
run is nothing too.
-/
def CertTerminateNone (b : Budget) (n : Nat) : Prop :=
  (∀ (state : String) (m : Automaton) (s : Option Strategy),
      certClose n state m s b = none → closeInternally n state m s b = none) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy),
      certLoop n input state m s b = none → recognizeLoop n input state m s b = none) ∧
  (∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy),
      certAux n input state m s b = none → recognizeAux n input state m s b = none)

/--
The certified run and the run terminate together: when the certified run does
not terminate, the run does not terminate either.

The proof is a strong induction on the number of transitions of the run, and
the three halves of the induction are the closure, the loop that reads the
input, and the recognition, as in the theorem of the agreement.  The closure
of the certified run is the closure of the run with less fuel, and the loop of
the certified run is the loop of the run with the fuel the closure has left,
so that the two halves of the induction line up.
-/
theorem cert_terminate_none (b : Budget) : ∀ n : Nat, CertTerminateNone b n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [CertTerminateNone]
  -- the closure
  have hC : ∀ (state : String) (m : Automaton) (s : Option Strategy),
      certClose n state m s b = none → closeInternally n state m s b = none := by
    intro state m s h
    cases n with
    | zero =>
        simp only [certClose, closeInternally] at h ⊢
    | succ k =>
        by_cases hlook : lookup m state .internal = none
        · -- the run comes to rest at once: the certified closure is not nothing
          simp only [certClose, hlook] at h
          simp at h
        · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
          simp only [certClose, ht] at h
          generalize hstep : step state .internal m s b = stp at h
          cases hnext : stp.nextState with
          | none =>
              -- the transition is gone: the certified closure is not nothing
              simp only [hnext] at h
              simp at h
          | some next =>
              simp only [hnext] at h
              -- the closure of the certified run with the smaller fuel
              obtain hcl | ⟨cr, hcl⟩ :=
                Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
              · -- the certified closure is nothing
                simp only [hcl] at h
                -- the closure of the run with the smaller fuel is nothing too
                have hreal : closeInternally k next stp.automaton s b = none :=
                  (ih k (by omega)).1 next stp.automaton s hcl
                rw [closeInternally_follow k state m s t ht stp hstep next hnext]
                simp only [hreal]
              · -- the certified closure is not nothing
                simp only [hcl] at h
                simp at h
  -- the loop
  have hB : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy),
      certLoop n input state m s b = none → recognizeLoop n input state m s b = none := by
    intro input state m s h
    cases n with
    | zero =>
        simp only [certLoop, recognizeLoop] at h ⊢
    | succ k =>
        cases input with
        | nil =>
            -- the input is over: the certified loop terminates
            simp only [certLoop] at h
            simp at h
        | cons symbol input =>
            by_cases hlook : lookup m state (.symbol symbol) = none
            · -- there is no transition to follow: the certified loop terminates
              simp only [certLoop, hlook] at h
              simp at h
            · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
              simp only [certLoop, ht] at h
              generalize hstep : step state (.symbol symbol) m s b = stp at h
              cases hnext : stp.nextState with
              | none =>
                  -- the transition is gone: the certified loop terminates
                  simp only [hnext] at h
                  simp at h
              | some next =>
                  simp only [hnext] at h
                  -- the closure of the certified run with the smaller fuel
                  obtain hcl | ⟨cr, hcl⟩ :=
                    Option.eq_none_or_eq_some (certClose k next stp.automaton s b)
                  · -- the certified closure is nothing
                    simp only [hcl] at h
                    -- the closure of the run with the smaller fuel is nothing too
                    have hreal : closeInternally k next stp.automaton s b = none :=
                      (ih k (by omega)).1 next stp.automaton s hcl
                    rw [recognizeLoop_follow k symbol input state m s stp hstep next hnext]
                    simp only [hreal]
                  · -- the certified closure is not nothing
                    simp only [hcl] at h
                    -- the closure of the run agrees with the closure of the certified run
                    have hagree : closeInternally k next stp.automaton s b =
                        some (cr.fuel, cr.state, cr.automaton, cr.trace) :=
                      (cert_agree b k).1 next stp.automaton s cr hcl
                    -- the fuel the closure has left
                    have hcr : cr.fuel ≤ k :=
                      certClose_fuel_le k next stp.automaton s b cr hcl
                    -- the loop of the certified run with the fuel the closure has left
                    obtain hloop | ⟨lr, hloop⟩ :=
                      Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
                    · -- the certified loop is nothing
                      simp only [hloop] at h
                      -- the loop of the run with the same fuel is nothing too
                      have hreal : recognizeLoop cr.fuel input cr.state cr.automaton s b = none :=
                        (ih cr.fuel (by omega)).2.1 input cr.state cr.automaton s hloop
                      rw [recognizeLoop_follow k symbol input state m s stp hstep next hnext]
                      simp only [hagree, hreal]
                    · -- the certified loop is not nothing
                      simp only [hloop] at h
                      simp at h
  -- the recognition
  have hA : ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy),
      certAux n input state m s b = none → recognizeAux n input state m s b = none := by
    intro input state m s h
    cases n with
    | zero =>
        simp only [certAux, recognizeAux] at h ⊢
    | succ k =>
        simp only [certAux] at h
        -- the closure of the certified run
        obtain hcl | ⟨cr, hcl⟩ :=
          Option.eq_none_or_eq_some (certClose (Nat.succ k) state m s b)
        · -- the certified closure is nothing
          simp only [hcl] at h
          -- the closure of the run is nothing too
          have hreal : closeInternally (Nat.succ k) state m s b = none :=
            hC state m s hcl
          rw [recognizeAux_closure k input state m s]
          simp only [hreal]
        · -- the certified closure is not nothing
          simp only [hcl] at h
          -- the closure of the run agrees with the closure of the certified run
          have hagree : closeInternally (Nat.succ k) state m s b =
              some (cr.fuel, cr.state, cr.automaton, cr.trace) :=
            (cert_agree b (Nat.succ k)).1 state m s cr hcl
          -- the fuel the closure has left
          have hcr : cr.fuel ≤ Nat.succ k :=
            certClose_fuel_le (Nat.succ k) state m s b cr hcl
          -- the loop of the certified run with the fuel the closure has left
          obtain hloop | ⟨lr, hloop⟩ :=
            Option.eq_none_or_eq_some (certLoop cr.fuel input cr.state cr.automaton s b)
          · -- the certified loop is nothing
            simp only [hloop] at h
            -- the loop of the run with the same fuel is nothing too
            have hreal : recognizeLoop cr.fuel input cr.state cr.automaton s b = none := by
              by_cases hcase : cr.fuel = Nat.succ k
              · -- the loop of the run with the same fuel, from the loop of the certified run
                rw [hcase]
                rw [hcase] at hloop
                exact hB input cr.state cr.automaton s hloop
              · -- the loop of the run with less fuel
                have hlt : cr.fuel < Nat.succ k := by omega
                exact (ih cr.fuel hlt).2.1 input cr.state cr.automaton s hloop
            rw [recognizeAux_closure k input state m s]
            simp only [hagree, hreal]
          · -- the certified loop is not nothing
            simp only [hloop] at h
            simp at h
  exact ⟨hC, hB, hA⟩

/--
The certified run and the run terminate together: the certified run is
nothing exactly when the run is nothing.

The first half of each equivalence is the theorem of the agreement, which
says that the certified run and the run follow the same steps; the second
half is the theorem of the termination, which says that the certified run
does not terminate when the run does not.
-/
theorem cert_terminate (b : Budget) : ∀ n : Nat, CertTerminate b n := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro state m s
    constructor
    · -- the run terminates: the certified run terminates
      intro h
      by_cases hc : certClose n state m s b = none
      · exact hc
      · exfalso
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hc
        have hagree : closeInternally n state m s b =
            some (r.fuel, r.state, r.automaton, r.trace) :=
          (cert_agree b n).1 state m s r hr
        rw [h] at hagree
        simp at hagree
    · -- the certified run terminates: the run terminates
      intro h
      exact (cert_terminate_none b n).1 state m s h
  · intro input state m s
    constructor
    · -- the run terminates: the certified run terminates
      intro h
      by_cases hc : certLoop n input state m s b = none
      · exact hc
      · exfalso
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hc
        have hagree : recognizeLoop n input state m s b = some (r.accepted, r.trace) :=
          (cert_agree b n).2.1 input state m s r hr
        rw [h] at hagree
        simp at hagree
    · -- the certified run terminates: the run terminates
      intro h
      exact (cert_terminate_none b n).2.1 input state m s h
  · intro input state m s
    constructor
    · -- the run terminates: the certified run terminates
      intro h
      by_cases hc : certAux n input state m s b = none
      · exact hc
      · exfalso
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hc
        have hagree : recognizeAux n input state m s b = some (r.accepted, r.trace) :=
          (cert_agree b n).2.2 input state m s r hr
        rw [h] at hagree
        simp at hagree
    · -- the certified run terminates: the run terminates
      intro h
      exact (cert_terminate_none b n).2.2 input state m s h

/--
The checker of a certificate is complete for the run of the reference
implementation: every run that terminates has a certificate that checks.

The run that terminates is the run of the program with the budget of the
program; the certificate is the certificate of the certified run, which
terminates with the run.
-/
theorem checkCert_complete_run (input : List String) (m : Automaton) (s : Option Strategy)
    (b : Budget) (acc : Bool) (h : acceptedResult input m s b = some acc) :
    ∃ (c : Certificate), checkCert input m s b c = some acc := by
  -- the run terminates
  have hrec : ∃ (tr : Trace), recognize input m s b = some (acc, tr) := by
    cases hrec : recognize input m s b with
    | none => simp [acceptedResult, hrec] at h
    | some res =>
        refine ⟨res.2, ?_⟩
        have hacc : res.1 = acc := by simpa [acceptedResult, hrec] using h
        exact congrArg some (Prod.ext hacc rfl)
  obtain ⟨tr, hrec⟩ := hrec
  -- the certified run terminates too
  have haux : recognizeAux b.maxSteps input m.start m s b = some (acc, tr) := by
    simpa [recognize] using hrec
  have hcertaux : certAux b.maxSteps input m.start m s b ≠ none := by
    intro hnone
    have hreal : recognizeAux b.maxSteps input m.start m s b = none :=
      ((cert_terminate b b.maxSteps).2.2 input m.start m s).mpr hnone
    rw [haux] at hreal
    simp at hreal
  obtain ⟨r, hcert⟩ := Option.ne_none_iff_exists'.mp hcertaux
  have hcertRun : certRun input m s b = some r := by
    simpa [certRun] using hcert
  -- the acceptance of the certified run is the acceptance of the run
  have hagree := (cert_agree b b.maxSteps).2.2 input m.start m s r hcert
  have hpair : (r.accepted, r.trace) = (acc, tr) := by
    rw [haux] at hagree
    exact (Option.some.inj hagree).symm
  have hacc' : r.accepted = acc := congrArg Prod.fst hpair
  -- the certificate of the certified run checks
  refine ⟨r.certificate, ?_⟩
  rw [checkCert_complete input m s b r hcertRun, hacc']

end

end Quiver
