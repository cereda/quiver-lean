/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Recognize

public import Mathlib.Data.Nat.Init

/-!
# The number of transitions of a run does not change its result

The budget of a run has three fields: the fuel of the evaluation of a term,
the fuel of the application of the clauses of the rules, and the number of
transitions the run may follow.  The modules `Quiver/EvalMono.lean` and
`Quiver/RewriteMono.lean` prove that the first two do not change the outcome
of the function they bound.  This module proves that the third one does not
change the outcome of the *run*: a run that terminates within a given number
of transitions terminates with the same result, and with the same trace, when
it is allowed any larger number of transitions.

The number of transitions of the budget of `recognize` is the number of
transitions the run may follow, and the theorem of this module is the
statement that this number is the only part of the budget that the run reads:
the two runs of the theorem have the same budget of the evaluation and the
same budget of the rewriting, and they differ only in the number of
transitions they may follow.

The proof is an induction on the number of transitions, and it is a strong
induction, and it is mutual: the recognition closes the run before it reads
the first symbol, the closure follows the internal transitions of the
automaton, and both of them consume transitions of the run.  The three halves
of the induction are the recognition, the loop that reads the input, and the
closure that follows the internal transitions.
-/

namespace Quiver

@[expose] public section

variable {b : Budget}

/--
The components of two equal tuples are equal.
-/
theorem tuple4_inj {f₁ f₂ : Nat} {st₁ st₂ : String} {m₁ m₂ : Automaton} {tr₁ tr₂ : Trace}
    (h : (f₁, st₁, m₁, tr₁) = (f₂, st₂, m₂, tr₂)) :
    f₁ = f₂ ∧ st₁ = st₂ ∧ m₁ = m₂ ∧ tr₁ = tr₂ := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
The closure of a state that has no internal transition is the state itself.
-/
theorem closeInternally_rest (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (hlookup : lookup m state .internal = none) :
    closeInternally (Nat.succ fuel) state m s b = some (Nat.succ fuel, state, m, []) := by
  simp only [closeInternally, hlookup]

/--
The closure of a state that has an internal transition follows it, and then
closes the state it reaches.
-/
theorem closeInternally_transition (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (t : Transition) (hlookup : lookup m state .internal = some t) :
    closeInternally (Nat.succ fuel) state m s b =
      match (step state .internal m s b).nextState with
      | none => some (Nat.succ fuel, state, (step state .internal m s b).automaton,
          (step state .internal m s b).trace)
      | some next =>
        match closeInternally fuel next (step state .internal m s b).automaton s b with
        | none => none
        | some (fuel', state', m', tr') =>
          some (fuel', state', m', (step state .internal m s b).trace ++ tr') := by
  simp only [closeInternally, hlookup]
  rfl

/--
The closure of a state whose internal transition is gone: the run comes to
rest in the state it was in, with the automaton and the trace the rewrite of
the transition has left.
-/
theorem closeInternally_gone (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (t : Transition) (hlookup : lookup m state .internal = some t) (stp : RunStep)
    (hstep : step state .internal m s b = stp) (hnext : stp.nextState = none) :
    closeInternally (Nat.succ fuel) state m s b =
      some (Nat.succ fuel, state, stp.automaton, stp.trace) := by
  rw [closeInternally_transition fuel state m s t hlookup]
  simp only [hstep, hnext]

/--
The closure of a state that follows an internal transition: the run follows
the transition, and then closes the state it reaches.
-/
theorem closeInternally_follow (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (t : Transition) (hlookup : lookup m state .internal = some t) (stp : RunStep)
    (hstep : step state .internal m s b = stp) (next : String) (hnext : stp.nextState = some next) :
    closeInternally (Nat.succ fuel) state m s b =
      match closeInternally fuel next stp.automaton s b with
      | none => none
      | some (fuel', state', m', tr') =>
        some (fuel', state', m', stp.trace ++ tr') := by
  rw [closeInternally_transition fuel state m s t hlookup]
  simp only [hstep, hnext]

/--
The loop of the recognition reads a symbol, follows the transition that
leaves the state on it, and closes the run before it reads the next symbol.
-/
theorem recognizeLoop_transition (fuel : Nat) (symbol : String) (input : List String)
    (state : String) (m : Automaton) (s : Option Strategy) :
    recognizeLoop (Nat.succ fuel) (symbol :: input) state m s b =
      match (step state (.symbol symbol) m s b).nextState with
      | none => some (false, (step state (.symbol symbol) m s b).trace)
      | some next =>
        match closeInternally fuel next (step state (.symbol symbol) m s b).automaton s b with
        | none => none
        | some (fuel', state', m', tr') =>
          match recognizeLoop fuel' input state' m' s b with
          | none => none
          | some (accepted, tr) =>
            some (accepted, (step state (.symbol symbol) m s b).trace ++ tr' ++ tr) := by
  simp only [recognizeLoop]
  rfl

/--
The loop of the recognition, when there is no transition to follow: the run
rejects the input.
-/
theorem recognizeLoop_none (fuel : Nat) (symbol : String) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) (stp : RunStep)
    (hstep : step state (.symbol symbol) m s b = stp) (hnext : stp.nextState = none) :
    recognizeLoop (Nat.succ fuel) (symbol :: input) state m s b = some (false, stp.trace) := by
  rw [recognizeLoop_transition fuel symbol input state m s]
  simp only [hstep, hnext]

/--
The loop of the recognition, when it follows a transition: the run closes
the run before it reads the next symbol.
-/
theorem recognizeLoop_follow (fuel : Nat) (symbol : String) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) (stp : RunStep)
    (hstep : step state (.symbol symbol) m s b = stp) (next : String)
    (hnext : stp.nextState = some next) :
    recognizeLoop (Nat.succ fuel) (symbol :: input) state m s b =
      match closeInternally fuel next stp.automaton s b with
      | none => none
      | some (fuel', state', m', tr') =>
        match recognizeLoop fuel' input state' m' s b with
        | none => none
        | some (accepted, tr) => some (accepted, stp.trace ++ tr' ++ tr) := by
  rw [recognizeLoop_transition fuel symbol input state m s]
  simp only [hstep, hnext]

/--
The recognition closes the run before it reads the first symbol.
-/
theorem recognizeAux_closure (fuel : Nat) (input : List String) (state : String)
    (m : Automaton) (s : Option Strategy) :
    recognizeAux (Nat.succ fuel) input state m s b =
      match closeInternally (Nat.succ fuel) state m s b with
      | none => none
      | some (fuel', state', m', tr') =>
        match recognizeLoop fuel' input state' m' s b with
        | none => none
        | some (accepted, tr) => some (accepted, tr' ++ tr) := by
  simp only [recognizeAux]
  rfl

/--
The monotonicity of the run in its number of transitions: the conjunction of
the three halves, so that the induction on the number of transitions is
mutual.

The recognition reads the input and closes the run before every symbol; the
loop reads the symbols one at a time; and the closure follows the internal
transitions of the automaton.  The third half says that the closure of a run
that comes to rest reaches the same state, with the same automaton and the
same trace, when it is given a larger number of transitions, and that the
number of transitions it has left is the same.
-/
def RunMono (b : Budget) (n : Nat) : Prop :=
  (∀ (n' : Nat), n ≤ n' →
    ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : Bool × Trace),
      recognizeAux n input state m s b = some r → recognizeAux n' input state m s b = some r) ∧
  (∀ (n' : Nat), n ≤ n' →
    ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
      (r : Bool × Trace),
      recognizeLoop n input state m s b = some r → recognizeLoop n' input state m s b = some r) ∧
  (∀ (n' : Nat), n ≤ n' →
    ∀ (state : String) (m : Automaton) (s : Option Strategy)
      (f : Nat) (st : String) (m' : Automaton) (tr : Trace),
      closeInternally n state m s b = some (f, st, m', tr) →
      ∃ (f' : Nat),
        closeInternally n' state m s b = some (f', st, m', tr) ∧
        f' + n = f + n' ∧ f ≤ n)

/--
The run of a program terminates with the same result, and with the same
trace, when it is allowed any larger number of transitions.

The proof is a strong induction on the number of transitions, and the three
halves of the induction are the recognition, the loop that reads the input,
and the closure that follows the internal transitions.  The closure is proved
first, because the recognition closes the run before it reads anything; the
loop is proved next, because the recognition reads the input with it; and the
recognition is proved last.
-/
theorem run_mono (b : Budget) : ∀ n : Nat, RunMono b n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [RunMono]
  -- the closure
  have hC : ∀ (n' : Nat), n ≤ n' →
      ∀ (state : String) (m : Automaton) (s : Option Strategy)
        (f : Nat) (st : String) (m' : Automaton) (tr : Trace),
        closeInternally n state m s b = some (f, st, m', tr) →
        ∃ (f' : Nat),
          closeInternally n' state m s b = some (f', st, m', tr) ∧
          f' + n = f + n' ∧ f ≤ n := by
    intro n' hn state m s f st m' tr hres
    cases n with
    | zero =>
        simp only [closeInternally] at hres
        simp at hres
    | succ k =>
        cases n' with
        | zero => omega
        | succ n'' =>
            by_cases hlook : lookup m state .internal = none
            · -- the run comes to rest at once
              rw [closeInternally_rest k state m s hlook] at hres
              have h' : (Nat.succ k, state, m, []) = (f, st, m', tr) := Option.some.inj hres
              obtain ⟨hf, hst, hm', htr⟩ := tuple4_inj h'
              refine ⟨Nat.succ n'', ?_, ?_, ?_⟩
              · rw [closeInternally_rest n'' state m s hlook, hst, hm', htr]
              · omega
              · omega
            · -- the run follows an internal transition
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
              rw [closeInternally_transition k state m s t ht] at hres
              generalize hstep : step state .internal m s b = stp at hres
              cases hnext : stp.nextState with
              | none =>
                  -- the transition is gone: the run comes to rest
                  simp only [hnext] at hres
                  have h' : (Nat.succ k, state, stp.automaton, stp.trace) = (f, st, m', tr) :=
                    Option.some.inj hres
                  obtain ⟨hf, hst, hm', htr⟩ := tuple4_inj h'
                  refine ⟨Nat.succ n'', ?_, ?_, ?_⟩
                  · rw [closeInternally_gone n'' state m s t ht stp hstep hnext, hst, hm', htr]
                  · omega
                  · omega
              | some next =>
                  -- the run follows the transition and closes again
                  simp only [hnext] at hres
                  obtain hcl | ⟨⟨f', st', m'', tr'⟩, hcl⟩ :=
                    Option.eq_none_or_eq_some (closeInternally k next stp.automaton s b)
                  · simp only [hcl] at hres
                    simp at hres
                  · simp only [hcl] at hres
                    have h' : (f', st', m'', stp.trace ++ tr') = (f, st, m', tr) :=
                      Option.some.inj hres
                    obtain ⟨hf, hst, hm', htr⟩ := tuple4_inj h'
                    obtain ⟨f''', hcl', hrel, hle⟩ :=
                      (ih k (by omega)).2.2 n'' (by omega) next stp.automaton s f' st' m'' tr' hcl
                    refine ⟨f''', ?_, ?_, ?_⟩
                    · rw [closeInternally_follow n'' state m s t ht stp hstep next hnext]
                      simp only [hcl', hst, hm', htr]
                    · omega
                    · omega
  -- the loop
  have hB : ∀ (n' : Nat), n ≤ n' →
      ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
        (r : Bool × Trace),
        recognizeLoop n input state m s b = some r → recognizeLoop n' input state m s b = some r := by
    intro n' hn input state m s r hres
    cases n with
    | zero =>
        simp only [recognizeLoop] at hres
        simp at hres
    | succ k =>
        cases n' with
        | zero => omega
        | succ n'' =>
            cases input with
            | nil =>
                -- the input is over: the run accepts when it is at an accepting state
                simp only [recognizeLoop] at hres ⊢
                exact hres
            | cons symbol input =>
                rw [recognizeLoop_transition k symbol input state m s] at hres
                generalize hstep : step state (.symbol symbol) m s b = stp at hres
                cases hnext : stp.nextState with
                | none =>
                    -- there is no transition to follow: the run rejects
                    simp only [hnext] at hres
                    rw [recognizeLoop_none n'' symbol input state m s stp hstep hnext]
                    exact hres
                | some next =>
                    simp only [hnext] at hres
                    obtain hcl | ⟨⟨f', st', m'', tr'⟩, hcl⟩ :=
                      Option.eq_none_or_eq_some (closeInternally k next stp.automaton s b)
                    · simp only [hcl] at hres
                      simp at hres
                    · simp only [hcl] at hres
                      obtain hloop | ⟨⟨accepted, tr''⟩, hloop⟩ :=
                        Option.eq_none_or_eq_some (recognizeLoop f' input st' m'' s b)
                      · simp only [hloop] at hres
                        simp at hres
                      · simp only [hloop] at hres
                        -- the closure of the run with the larger number of transitions
                        obtain ⟨f''', hcl', hrel, hle⟩ :=
                          (ih k (by omega)).2.2 n'' (by omega) next stp.automaton s f' st' m'' tr' hcl
                        -- the loop of the run with the larger number of transitions
                        have hloop' : recognizeLoop f''' input st' m'' s b = some (accepted, tr'') := by
                          apply (ih f' (by omega)).2.1 f''' (by omega) input st' m'' s (accepted, tr'')
                          exact hloop
                        refine ?_
                        rw [recognizeLoop_follow n'' symbol input state m s stp hstep next hnext]
                        simp only [hcl', hloop']
                        exact hres
  -- the recognition
  have hA : ∀ (n' : Nat), n ≤ n' →
      ∀ (input : List String) (state : String) (m : Automaton) (s : Option Strategy)
        (r : Bool × Trace),
        recognizeAux n input state m s b = some r → recognizeAux n' input state m s b = some r := by
    intro n' hn input state m s r hres
    cases n with
    | zero =>
        simp only [recognizeAux] at hres
        simp at hres
    | succ k =>
        cases n' with
        | zero => omega
        | succ n'' =>
            rw [recognizeAux_closure k input state m s] at hres
            obtain hcl | ⟨⟨f', st', m'', tr'⟩, hcl⟩ :=
              Option.eq_none_or_eq_some (closeInternally (Nat.succ k) state m s b)
            · simp only [hcl] at hres
              simp at hres
            · simp only [hcl] at hres
              obtain hloop | ⟨⟨accepted, tr''⟩, hloop⟩ :=
                Option.eq_none_or_eq_some (recognizeLoop f' input st' m'' s b)
              · simp only [hloop] at hres
                simp at hres
              · simp only [hloop] at hres
                -- the closure of the run with the larger number of transitions
                obtain ⟨f'', hcl', hrel, hle⟩ :=
                  hC (Nat.succ n'') (by omega) state m s f' st' m'' tr' hcl
                -- the loop of the run with the larger number of transitions
                have hloop' : recognizeLoop f'' input st' m'' s b = some (accepted, tr'') := by
                  by_cases hle' : f' ≤ k
                  · apply (ih f' (by omega)).2.1 f'' (by omega) input st' m'' s (accepted, tr'')
                    exact hloop
                  · have hfk : f' = Nat.succ k := by omega
                    subst hfk
                    apply hB f'' (by omega) input st' m'' s (accepted, tr'')
                    exact hloop
                refine ?_
                rw [recognizeAux_closure n'' input state m s]
                simp only [hcl', hloop']
                exact hres
  exact ⟨hA, hB, hC⟩

/--
The recognition of a program terminates with the same result, and with the
same trace, when the run is allowed any larger number of transitions.
-/
theorem recognizeAux_mono (input : List String) (state : String) (m : Automaton)
    (s : Option Strategy) (r : Bool × Trace) (n n' : Nat) (h : n ≤ n')
    (hr : recognizeAux n input state m s b = some r) :
    recognizeAux n' input state m s b = some r :=
  (run_mono b n).1 n' h input state m s r hr

/--
The loop of the recognition terminates with the same result, and with the
same trace, when the run is allowed any larger number of transitions.
-/
theorem recognizeLoop_mono (input : List String) (state : String) (m : Automaton)
    (s : Option Strategy) (r : Bool × Trace) (n n' : Nat) (h : n ≤ n')
    (hr : recognizeLoop n input state m s b = some r) :
    recognizeLoop n' input state m s b = some r :=
  (run_mono b n).2.1 n' h input state m s r hr

/--
The closure of the run reaches the same state, with the same automaton and
the same trace, when the run is allowed any larger number of transitions.
-/
theorem closeInternally_mono (state : String) (m : Automaton) (s : Option Strategy)
    (f : Nat) (st : String) (m' : Automaton) (tr : Trace) (n n' : Nat) (h : n ≤ n')
    (hr : closeInternally n state m s b = some (f, st, m', tr)) :
    ∃ (f' : Nat),
      closeInternally n' state m s b = some (f', st, m', tr) ∧
      f' + n = f + n' ∧ f ≤ n :=
  (run_mono b n).2.2 n' h state m s f st m' tr hr

end

end Quiver
