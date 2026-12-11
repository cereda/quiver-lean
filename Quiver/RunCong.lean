/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Counter

public import Quiver.Recognize

public import Quiver.RunMono

public import Mathlib.Data.Nat.Init

/-!
# The run reads the budget through its fuels and its number of transitions

The budget of a run has three fields: the fuel of the evaluation of a term,
the fuel of the application of the clauses of the rules, and the number of
transitions the run may follow.  This module proves that the semantics of the
run reads the budget through those three fields only: two budgets that agree on
the fuels give the same run, and the number of transitions is read by the
recognition alone, as the fuel of the run.

The proof has three parts: the congruence of the evaluation and of the
rewriting with respect to the fuels, the congruence of the step and of the
run with respect to the budget, and the monotonicity of the run in its number
of transitions, which the module `Quiver/RunMono.lean` proves.

The theorem of the module is the statement that the number of transitions is
the only part of the budget whose increase never changes the behaviour of the
run: a run that terminates within a given number of transitions terminates
with the same result, and with the same trace, when it is allowed any larger
number of transitions.
-/

namespace Quiver

@[expose] public section

variable {b b' : Budget}

/--
Two budgets that agree on the fuel of the evaluation give the same evaluation
of a term.
-/
theorem eval_cong (e : Expr) (env : Env) (st : String) (m : Automaton)
    (h : b.evalFuel = b'.evalFuel) : eval e env st m b = eval e env st m b' := by
  unfold eval
  rw [h]

/--
The removal action of a clause reads the budget only through the fuel of the
evaluation.
-/
theorem applyRemoval_cong (left : Expr) (subject : Value) (env : Env) (m : Automaton)
    (st : String) (h : b.evalFuel = b'.evalFuel) :
    applyRemoval left subject env m st b = applyRemoval left subject env m st b' := by
  simp only [applyRemoval]
  cases h1 : matchTerm left subject env with
  | none => rfl
  | some currentEnv =>
      simp only
      rw [eval_cong left currentEnv st m h]

/--
The insertion action of a clause reads the budget only through the fuel of the
evaluation.
-/
theorem applyInsertion_cong (expr : Expr) (left : Expr) (subject : Value) (env : Env)
    (m : Automaton) (st : String) (h : b.evalFuel = b'.evalFuel) :
    applyInsertion expr left subject env m st b = applyInsertion expr left subject env m st b' := by
  simp only [applyInsertion]
  cases h1 : matchTerm left subject env with
  | none => rfl
  | some currentEnv =>
      simp only
      rw [eval_cong expr currentEnv st m h]

/--
The congruence of the rewriting with respect to the budget, in its four
halves: the application of a list of clauses, the application of one clause,
the application of a sweep, and the firings of a sweep.

The statement is the conjunction of the four halves, so that the induction on
the fuel is mutual: a clause may be a sweep, a sweep runs clauses, and a
block of clauses runs clauses.
-/
def RewriteCong (b b' : Budget) (n : Nat) : Prop :=
  (∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String),
      applyClauses n clauses subject env m st b = applyClauses n clauses subject env m st b') ∧
  (∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String),
      applyClause n clause subject env m st b = applyClause n clause subject env m st b') ∧
  (∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String),
      applySweep n pattern clauses env m st b = applySweep n pattern clauses env m st b') ∧
  (∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value)),
      sweepFirings n pattern firings vars clauses env m st collected b =
        sweepFirings n pattern firings vars clauses env m st collected b')

/--
Two budgets that agree on the fuel of the evaluation give the same rewriting.
-/
theorem rewrite_cong (h : b.evalFuel = b'.evalFuel) : ∀ n : Nat, RewriteCong b b' n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [RewriteCong]
  constructor
  · -- the application of a list of clauses
    intro clauses subject env m st
    cases n with
    | zero => rfl
    | succ k =>
        cases clauses with
        | nil => rfl
        | cons c clauses =>
            have h' : (match applyClause k c subject env m st b with
                  | none => none
                  | some r1 =>
                      match applyClauses k clauses subject r1.env r1.automaton st b with
                      | none => none
                      | some r2 =>
                          some (⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ : ClauseResult))
                = (match applyClause k c subject env m st b' with
                  | none => none
                  | some r1 =>
                      match applyClauses k clauses subject r1.env r1.automaton st b' with
                      | none => none
                      | some r2 =>
                          some (⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ : ClauseResult)) := by
              have hC := (ih k (by omega)).2.1 c subject env m st
              cases h1 : applyClause k c subject env m st b' with
              | none =>
                  simp only [h1, hC]
              | some r1 =>
                  simp only [h1, hC]
                  have hD := (ih k (by omega)).1 clauses subject r1.env r1.automaton st
                  cases h2 : applyClauses k clauses subject r1.env r1.automaton st b' with
                  | none =>
                      simp only [h2, hD]
                  | some r2 =>
                      simp only [h2, hD]
            exact h'
  constructor
  · -- the application of one clause
    intro clause subject env m st
    cases n with
    | zero => rfl
    | succ k =>
        cases clause with
        | mk left right =>
            cases right with
            | wildcard =>
                exact applyRemoval_cong left subject env m st h
            | rhs expr =>
                exact applyInsertion_cong expr left subject env m st h
            | sweep clauses =>
                exact (ih k (by omega)).2.2.1 left clauses env m st
            | block clauses =>
                have h' : (match matchTerm left subject env with
                      | none => some (⟨env, m, []⟩ : ClauseResult)
                      | some env2 =>
                          match applyClauses k clauses subject env2 m st b with
                          | none => none
                          | some r => some (⟨r.env, r.automaton, r.trace⟩ : ClauseResult))
                    = (match matchTerm left subject env with
                      | none => some (⟨env, m, []⟩ : ClauseResult)
                      | some env2 =>
                          match applyClauses k clauses subject env2 m st b' with
                          | none => none
                          | some r => some (⟨r.env, r.automaton, r.trace⟩ : ClauseResult)) := by
                  cases h1 : matchTerm left subject env with
                  | none =>
                      rfl
                  | some env2 =>
                      simp only
                      have hD := (ih k (by omega)).1 clauses subject env2 m st
                      cases h2 : applyClauses k clauses subject env2 m st b' with
                      | none =>
                          simp only [h2, hD]
                      | some r2 =>
                          simp only [h2, hD]
                exact h'
  constructor
  · -- the application of a sweep
    intro pattern clauses env m st
    cases n with
    | zero => rfl
    | succ k =>
        let firings : List (Env × Value) := List.filterMap
              (fun t => match matchTerm (rewriteSetVariables pattern env []).fst (subject t) env with
                | some firingEnv => some (firingEnv, subject t)
                | none => none)
              m.transitions
        let vars : List (String × String) := (rewriteSetVariables pattern env []).snd
        let collected0 : List (String × List Value) :=
              List.map (fun p => (p.fst, ([] : List Value))) vars
        have h' : (match sweepFirings k pattern firings vars clauses env m st collected0 b with
              | none => none
              | some (collected, m1, tr) =>
                  some (⟨env.merge (Env.ofBindings (List.map (fun p : String × List Value =>
                    (p.fst, Value.set p.snd)) collected)), m1, tr⟩ : ClauseResult))
            = (match sweepFirings k pattern firings vars clauses env m st collected0 b' with
              | none => none
              | some (collected, m1, tr) =>
                  some (⟨env.merge (Env.ofBindings (List.map (fun p : String × List Value =>
                    (p.fst, Value.set p.snd)) collected)), m1, tr⟩ : ClauseResult)) := by
          have hD := (ih k (by omega)).2.2.2 pattern firings vars clauses env m st collected0
          cases h1 : sweepFirings k pattern firings vars clauses env m st collected0 b' with
          | none =>
              simp only [h1, hD]
          | some res =>
              simp only [h1, hD]
        exact h'
  · -- the firings of a sweep
    intro pattern firings vars clauses env m st collected
    cases n with
    | zero => rfl
    | succ k =>
        cases firings with
        | nil => rfl
        | cons f firings =>
            rcases f with ⟨firingEnv, term⟩
            let collected1 : List (String × List Value) := collectVars vars firingEnv collected
            let firingScope : Env :=
              (env.merge (Env.ofBindings
                ((collectVars vars firingEnv collected).map fun p => (p.1, Value.set p.2)))).merge firingEnv
            have h' : (match applyClauses k clauses term firingScope m st b with
                  | none => none
                  | some r1 =>
                      match sweepFirings k pattern firings vars clauses env r1.automaton st collected1 b with
                      | none => none
                      | some (collected2, m2, tr2) =>
                          some (collected2, m2, [traceSweep pattern term] ++ r1.trace ++ tr2))
                = (match applyClauses k clauses term firingScope m st b' with
                  | none => none
                  | some r1 =>
                      match sweepFirings k pattern firings vars clauses env r1.automaton st collected1 b' with
                      | none => none
                      | some (collected2, m2, tr2) =>
                          some (collected2, m2, [traceSweep pattern term] ++ r1.trace ++ tr2)) := by
              have hA := (ih k (by omega)).1 clauses term firingScope m st
              cases h1 : applyClauses k clauses term firingScope m st b' with
              | none =>
                  simp only [h1, hA]
              | some r1 =>
                  simp only [h1, hA]
                  have hB := (ih k (by omega)).2.2.2 pattern firings vars clauses env r1.automaton st
                    collected1
                  simp only [hB]
            exact h'

/--
The guard of a rule reads the budget only through the fuel of the evaluation.
-/
theorem guardHolds_cong (h : b.evalFuel = b'.evalFuel) (guard : Option Expr) (env : Env)
    (st : String) (m : Automaton) :
    guardHolds guard env st m b = guardHolds guard env st m b' := by
  cases guard with
  | none => rfl
  | some guard =>
      simp only [guardHolds]
      rw [eval_cong guard env st m h]

/--
The firing of a rule reads the budget through the fuel of the evaluation and
the fuel of the rewriting.
-/
theorem tryFireRule_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (rule : Rule) (subject : Value) (st : String) (m : Automaton) :
    tryFireRule rule subject st m b = tryFireRule rule subject st m b' := by
  cases rule with
  | mk pattern guard clauses =>
      simp only [tryFireRule]
      cases hcompat : !typeCompatibleImpl pattern subject with
      | true => rfl
      | false =>
          cases hmatch : matchTerm pattern subject Env.nil with
          | none => rfl
          | some env =>
              simp only
              rw [guardHolds_cong h guard env st m]
              cases hguard : guardHolds guard env st m b' with
              | none => rfl
              | some res =>
                  cases res with
                  | mk accepted tr =>
                      cases accepted with
                      | false => rfl
                      | true =>
                          rw [h2]
                          have hcl : applyClauses b'.rewriteFuel clauses subject env m st b =
                              applyClauses b'.rewriteFuel clauses subject env m st b' := by
                            exact (rewrite_cong h b'.rewriteFuel).1 clauses subject env m st
                          rw [hcl]

/--
The firing of the first rule that matches reads the budget through the fuel
of the evaluation and the fuel of the rewriting.
-/
theorem fireOnce_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (rules : List Rule) (subject : Value) (st : String) (m : Automaton) :
    fireOnce rules subject st m b = fireOnce rules subject st m b' := by
  induction rules generalizing m with
  | nil => rfl
  | cons rule rules ih =>
      simp only [fireOnce]
      have hrule := tryFireRule_cong h h2 rule subject st m
      cases h1 : tryFireRule rule subject st m b' with
      | none =>
          simp only [h1, hrule]
          exact ih m
      | some r =>
          simp only [h1, hrule]

/--
The firing of every rule that matches reads the budget through the fuel of
the evaluation and the fuel of the rewriting.
-/
theorem fireAll_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (rules : List Rule) (subject : Value) (st : String) (m : Automaton) :
    fireAll rules subject st m b = fireAll rules subject st m b' := by
  induction rules generalizing m with
  | nil => rfl
  | cons rule rules ih =>
      simp only [fireAll]
      have hrule := tryFireRule_cong h h2 rule subject st m
      cases h1 : tryFireRule rule subject st m b' with
      | none =>
          simp only [h1, hrule]
          exact ih m
      | some r =>
          simp only [h1, hrule]
          have hrest := ih r.automaton
          cases h2 : fireAll rules subject st r.automaton b' with
          | none =>
              simp only [h2, hrest]
          | some res =>
              simp only [h2, hrest]

/--
The repetitions of a rule read the budget through the fuel of the evaluation
and the fuel of the rewriting.
-/
theorem repeatFire_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (n : Nat) (rules : List Rule) (subject : Value) (st : String) (m : Automaton) :
    repeatFire n rules subject st m b = repeatFire n rules subject st m b' := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      simp only [repeatFire]
      have hfire := fireOnce_cong h h2 rules subject st m
      cases h1 : fireOnce rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some r =>
          simp only [h1, hfire]
          have hrest := ih r.automaton
          cases h2 : repeatFire n rules subject st r.automaton b' with
          | none =>
              simp only [h2, hrest]
          | some res =>
              simp only [h2, hrest]

/--
The rewrite step reads the budget through the fuel of the evaluation and the
fuel of the rewriting.
-/
theorem rewriteStep_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (kind : StrategyKind) (limit : Nat) (rules : List Rule) (subject : Value) (st : String)
    (m : Automaton) :
    rewriteStep kind limit rules subject st m b = rewriteStep kind limit rules subject st m b' := by
  cases kind with
  | first =>
      simp only [rewriteStep]
      have hfire := fireOnce_cong h h2 rules subject st m
      cases h1 : fireOnce rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some r =>
          simp only [h1, hfire]
  | all =>
      simp only [rewriteStep]
      have hfire := fireAll_cong h h2 rules subject st m
      cases h1 : fireAll rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some res =>
          simp only [h1, hfire]
  | «repeat» =>
      simp only [rewriteStep]
      have hfire := repeatFire_cong h h2 limit rules subject st m
      cases h1 : repeatFire limit rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some res =>
          simp only [h1, hfire]

/--
The step of the run reads the budget through the fuel of the evaluation and
the fuel of the rewriting; it does not read the number of transitions.
-/
theorem step_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (state : String) (label : Label) (m : Automaton) (s : Option Strategy) :
    step state label m s b = step state label m s b' := by
  simp only [step]
  cases h1 : lookup m state label with
  | none => rfl
  | some t =>
      simp only [rewriteStep_cong h h2]

/--
The number of transitions the closure has left is at most the number of
transitions it was given.
-/
theorem closeInternally_fuel_le : ∀ (n : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (f : Nat) (st : String) (m' : Automaton) (tr : Trace),
    closeInternally n state m s b = some (f, st, m', tr) → f ≤ n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih state m s f st m' tr h
  cases n with
  | zero =>
      simp only [closeInternally] at h
      simp at h
  | succ k =>
      simp only [closeInternally] at h
      by_cases hlook : lookup m state .internal = none
      · simp only [hlook] at h
        have hf : Nat.succ k = f := congrArg (fun t => t.1) (Option.some.inj h)
        omega
      · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hlook
        simp only [ht] at h
        generalize hstep : step state .internal m s b = stp at h
        cases hnext : stp.nextState with
        | none =>
            simp only [hnext] at h
            have hf : Nat.succ k = f := congrArg (fun t => t.1) (Option.some.inj h)
            omega
        | some next =>
            simp only [hnext] at h
            cases hcl : closeInternally k next stp.automaton s b with
            | none =>
                simp only [hcl] at h
                simp at h
            | some res =>
                rcases res with ⟨f', st', m'', tr'⟩
                simp only [hcl] at h
                have hf : f' = f := congrArg (fun t => t.1) (Option.some.inj h)
                have hle : f' ≤ k := ih k (by omega) next stp.automaton s f' st' m'' tr' hcl
                omega

/--
The closure of the run reads the budget through the fuel of the evaluation
and the fuel of the rewriting; it does not read the number of transitions.
-/
theorem closeInternally_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (n : Nat) (state : String) (m : Automaton) (s : Option Strategy) :
    closeInternally n state m s b = closeInternally n state m s b' := by
  induction n generalizing state m s with
  | zero => rfl
  | succ n ih =>
      simp only [closeInternally]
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
The loop of the recognition reads the budget through the fuel of the
evaluation and the fuel of the rewriting; it does not read the number of
transitions.
-/
theorem recognizeLoop_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (n : Nat) (input : List String) (state : String) (m : Automaton) (s : Option Strategy) :
    recognizeLoop n input state m s b = recognizeLoop n input state m s b' := by
  revert input state m s
  refine Nat.strong_induction_on n ?_
  intro n ih input state m s
  cases n with
  | zero =>
      simp only [recognizeLoop]
  | succ k =>
      cases input with
      | nil =>
          simp only [recognizeLoop]
      | cons symbol input =>
          simp only [recognizeLoop]
          simp only [step_cong h h2]
          cases h1 : (step state (.symbol symbol) m s b').nextState with
          | none => rfl
          | some next =>
              simp only
              rw [closeInternally_cong h h2 k next (step state (.symbol symbol) m s b').automaton s]
              cases h2 : closeInternally k next (step state (.symbol symbol) m s b').automaton s b' with
              | none => rfl
              | some res =>
                  rcases res with ⟨fuel1, state1, m1, tr1⟩
                  simp only
                  have hle : fuel1 ≤ k :=
                    closeInternally_fuel_le k next (step state (.symbol symbol) m s b').automaton s
                      fuel1 state1 m1 tr1 h2
                  rw [ih fuel1 (by omega) input state1 m1 s]

/--
The recognition reads the budget through the fuel of the evaluation and the
fuel of the rewriting; it does not read the number of transitions.
-/
theorem recognizeAux_cong (h : b.evalFuel = b'.evalFuel) (h2 : b.rewriteFuel = b'.rewriteFuel)
    (n : Nat) (input : List String) (state : String) (m : Automaton) (s : Option Strategy) :
    recognizeAux n input state m s b = recognizeAux n input state m s b' := by
  cases n with
  | zero =>
      simp only [recognizeAux]
  | succ k =>
      simp only [recognizeAux]
      rw [closeInternally_cong h h2 (Nat.succ k) state m s]
      cases h1 : closeInternally (Nat.succ k) state m s b' with
      | none => rfl
      | some res =>
          rcases res with ⟨fuel1, state1, m1, tr1⟩
          simp only
          rw [recognizeLoop_cong h h2 fuel1 input state1 m1 s]

/--
The run of a program terminates with the same result, and with the same
trace, when it is allowed any larger number of transitions: the number of
transitions is the only part of the budget whose increase never changes the
behaviour of the run.
-/
theorem recognize_mono (input : List String) (m : Automaton) (s : Option Strategy)
    (r : Bool × Trace) (b : Budget) (F F' : Nat) (h : F ≤ F')
    (hr : recognize input m s (b.withMaxSteps F) = some r) :
    recognize input m s (b.withMaxSteps F') = some r := by
  have haux : recognizeAux F input m.start m s (b.withMaxSteps F) = some r := by
    unfold recognize at hr
    exact hr
  have hcong : recognizeAux F' input m.start m s (b.withMaxSteps F)
      = recognizeAux F' input m.start m s (b.withMaxSteps F') :=
    recognizeAux_cong (b := b.withMaxSteps F) (b' := b.withMaxSteps F') rfl rfl F' input m.start m s
  have hmono : recognizeAux F' input m.start m s (b.withMaxSteps F) = some r :=
    recognizeAux_mono input m.start m s r F F' h haux
  have hfinal : recognizeAux F' input m.start m s (b.withMaxSteps F') = some r :=
    hcong ▸ hmono
  unfold recognize
  exact hfinal

/--
The result of the recognition of a program is the same when the run is
allowed any larger number of transitions.
-/
theorem acceptedResult_mono (input : List String) (m : Automaton) (s : Option Strategy)
    (r : Bool) (b : Budget) (F F' : Nat) (h : F ≤ F')
    (hr : acceptedResult input m s (b.withMaxSteps F) = some r) :
    acceptedResult input m s (b.withMaxSteps F') = some r := by
  unfold acceptedResult at hr ⊢
  cases hrec : recognize input m s (b.withMaxSteps F) with
  | none =>
      simp [hrec] at hr
  | some res =>
      simp [hrec] at hr
      have hmono := recognize_mono input m s (res.1, res.2) b F F' h hrec
      simp [hmono, hr]

end

end Quiver
