/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Eval
public import Quiver.EvalMono
public import Quiver.FirstOrder
public import Quiver.Match
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.Recognize
public import Quiver.RunCong
public import Quiver.Counter

public import Mathlib.Data.Nat.Init

/-!
# The fuel of the evaluation does not change the outcome of the run

The module `Quiver/EvalMono.lean` proves that the fuel of the evaluation does
not change the outcome of an *evaluation*: an evaluation that succeeds with a
given fuel succeeds with any larger fuel, and it gives the same value, the
same automaton and the same trace.  The module `Quiver/FirstOrder.lean` proves
that the fuel is not needed at all by the terms of the first-order fragment.

The two modules are about one function of the semantics.  This module is about
the whole run: it says that the run of a program reads the fuel of the
evaluation only through the evaluations it performs, and that the run is the
same — the same answer and the same trace — when the two budgets evaluate the
terms of the rules the same way.

The statement is a *congruence*, and its hypothesis is a congruence of the
evaluations: two budgets are *evaluation-stable* when they evaluate every term
of the rules of the program the same way.  Under that hypothesis the run is
the same, and so the answer of the run does not depend on the fuel of the
evaluation.  The hypothesis is not vacuous: it is satisfied by the encoded
program of a counter machine, because the terms of the encoding are first-order
and their depth is bounded, and the fuel of the budget of the machine is more
than enough.

The module closes with the theorem of the paper: the run of the encoded
program of a counter machine is the same under every budget whose fuel of the
evaluation is at least the number of the counters of the machine plus five,
and whose fuel of the rewriting and number of transitions are the same.  In
particular, the answer of the run of the encoded program does not depend on
the fuel of the evaluation, and the constant five — and a fortiori the
constant eight of `CounterMachine.budget` — is an artefact of the bounded
model.
-/

namespace Quiver

@[expose] public section

/-! ## The stability of the evaluations -/

/--
Two budgets evaluate a term the same way when the evaluation of the term
gives the same result under the two budgets.

The result is an option: the evaluation may fail under one budget and succeed
under the other, and the equality says that it does not.
-/
def EvalStableAt (b b' : Budget) (e : Expr) : Prop :=
  ∀ (env : Env) (st : String) (m : Automaton),
    eval e env st m b = eval e env st m b'

/--
The clauses of a rule are evaluation-stable when every clause is.

The clauses of a rule are the ones of its body, and a block or a sweep
carries clauses of its own; the stability of the rule is the stability of all
of them.  The relation is an inductive one, because the clauses of a block or
of a sweep are the clauses of the rule itself.
-/
inductive ClauseStableAt (b b' : Budget) : Clause → Prop where
  /-- A removal clause: the term of its left-hand side is evaluated the same way. -/
  | wildcard : EvalStableAt b b' left → ClauseStableAt b b' (.mk left .wildcard)
  /-- An insertion clause: the term of its right-hand side is evaluated the same way. -/
  | rhs : EvalStableAt b b' expr → ClauseStableAt b b' (.mk left (.rhs expr))
  /-- A sweep: the clauses of its body are evaluation-stable. -/
  | sweep : (∀ c ∈ clauses, ClauseStableAt b b' c) →
      ClauseStableAt b b' (.mk left (.sweep clauses))
  /-- A block: the clauses of its body are evaluation-stable. -/
  | block : (∀ c ∈ clauses, ClauseStableAt b b' c) →
      ClauseStableAt b b' (.mk left (.block clauses))

/-- A list of clauses is evaluation-stable when every clause of it is. -/
def ClausesStableAt (b b' : Budget) (clauses : List Clause) : Prop :=
  ∀ c ∈ clauses, ClauseStableAt b b' c

/-- The guard of a rule is evaluation-stable when the rule has no guard, or
when the term of its guard is evaluated the same way. -/
def GuardStableAt (b b' : Budget) (g : Option Expr) : Prop :=
  match g with
  | some e => EvalStableAt b b' e
  | none => True

/--
A rule is evaluation-stable when its guard and its clauses are.

The pattern of the rule is matched, and not evaluated, and so it does not
appear in the statement.
-/
def RuleStableAt (b b' : Budget) (r : Rule) : Prop :=
  GuardStableAt b b' r.guard ∧ ClausesStableAt b b' r.clauses

/-- A list of rules is evaluation-stable when every rule of it is. -/
def RulesStableAt (b b' : Budget) (rules : List Rule) : Prop :=
  ∀ r ∈ rules, RuleStableAt b b' r

/-- The strategy of a program is evaluation-stable when its rules are. -/
def StrategyStableAt (b b' : Budget) (s : Option Strategy) : Prop :=
  match s with
  | none => True
  | some st => RulesStableAt b b' st.rules

/-! ## The congruence of the rewriting -/

/--
The removal action of a clause reads the budget only through the evaluations
of the terms of the rules.
-/
theorem applyRemoval_stable (left : Expr) (subject : Value) (env : Env) (m : Automaton)
    (st : String) (b b' : Budget) (h : EvalStableAt b b' left) :
    applyRemoval left subject env m st b = applyRemoval left subject env m st b' := by
  simp only [applyRemoval]
  cases h1 : matchTerm left subject env with
  | none => rfl
  | some currentEnv =>
      simp only
      rw [h currentEnv st m]

/--
The insertion action of a clause reads the budget only through the evaluations
of the terms of the rules.
-/
theorem applyInsertion_stable (expr : Expr) (left : Expr) (subject : Value) (env : Env)
    (m : Automaton) (st : String) (b b' : Budget) (h : EvalStableAt b b' expr) :
    applyInsertion expr left subject env m st b = applyInsertion expr left subject env m st b' := by
  simp only [applyInsertion]
  cases h1 : matchTerm left subject env with
  | none => rfl
  | some currentEnv =>
      simp only
      rw [h currentEnv st m]

/--
The congruence of the rewriting with respect to the evaluations, in its four
halves: the application of a list of clauses, the application of one clause,
the application of a sweep, and the firings of a sweep.

The statement is the conjunction of the four halves, so that the induction on
the fuel is mutual: a clause may be a sweep, a sweep runs clauses, and a
block of clauses runs clauses.
-/
def RewriteStable (b b' : Budget) (n : Nat) : Prop :=
  (∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String),
      ClausesStableAt b b' clauses →
      applyClauses n clauses subject env m st b = applyClauses n clauses subject env m st b') ∧
  (∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String),
      ClauseStableAt b b' clause →
      applyClause n clause subject env m st b = applyClause n clause subject env m st b') ∧
  (∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String),
      ClausesStableAt b b' clauses →
      applySweep n pattern clauses env m st b = applySweep n pattern clauses env m st b') ∧
  (∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value)),
      ClausesStableAt b b' clauses →
      sweepFirings n pattern firings vars clauses env m st collected b =
        sweepFirings n pattern firings vars clauses env m st collected b')

/--
The rewriting reads the budget only through the evaluations of the terms of
the rules.
-/
theorem rewrite_stable : ∀ (b b' : Budget) (n : Nat), RewriteStable b b' n := by
  intro b b' n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [RewriteStable]
  constructor
  · -- the application of a list of clauses
    intro clauses subject env m st hstable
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
              have hC := (ih k (by omega)).2.1 c subject env m st (hstable c List.mem_cons_self)
              cases h1 : applyClause k c subject env m st b' with
              | none =>
                  simp only [h1, hC]
              | some r1 =>
                  simp only [h1, hC]
                  have hD := (ih k (by omega)).1 clauses subject r1.env r1.automaton st
                    (fun c' hc' => hstable c' (List.mem_cons_of_mem c hc'))
                  cases h2 : applyClauses k clauses subject r1.env r1.automaton st b' with
                  | none =>
                      simp only [h2, hD]
                  | some r2 =>
                      simp only [h2, hD]
            exact h'
  constructor
  · -- the application of one clause
    intro clause subject env m st hstable
    cases n with
    | zero => rfl
    | succ k =>
        cases clause with
        | mk left right =>
            cases right with
            | wildcard =>
                cases hstable with
                | wildcard h =>
                    exact applyRemoval_stable left subject env m st b b' h
            | rhs expr =>
                cases hstable with
                | rhs h =>
                    exact applyInsertion_stable expr left subject env m st b b' h
            | sweep clauses =>
                cases hstable with
                | sweep h =>
                    exact (ih k (by omega)).2.2.1 left clauses env m st h
            | block clauses =>
                cases hstable with
                | block h =>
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
                          have hD := (ih k (by omega)).1 clauses subject env2 m st h
                          cases h2 : applyClauses k clauses subject env2 m st b' with
                          | none =>
                              simp only [h2, hD]
                          | some r2 =>
                              simp only [h2, hD]
                    exact h'
  constructor
  · -- the application of a sweep
    intro pattern clauses env m st hstable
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
          have hD := (ih k (by omega)).2.2.2 pattern firings vars clauses env m st collected0 hstable
          cases h1 : sweepFirings k pattern firings vars clauses env m st collected0 b' with
          | none =>
              simp only [h1, hD]
          | some res =>
              simp only [h1, hD]
        exact h'
  · -- the firings of a sweep
    intro pattern firings vars clauses env m st collected hstable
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
              have hA := (ih k (by omega)).1 clauses term firingScope m st hstable
              cases h1 : applyClauses k clauses term firingScope m st b' with
              | none =>
                  simp only [h1, hA]
              | some r1 =>
                  simp only [h1, hA]
                  have hB := (ih k (by omega)).2.2.2 pattern firings vars clauses env r1.automaton st
                    collected1 hstable
                  simp only [hB]
            exact h'

/-- The application of a list of clauses reads the budget only through the
evaluations of the terms of the rules. -/
theorem applyClauses_stable {b b' : Budget} {clauses : List Clause}
    (h : ClausesStableAt b b' clauses) (n : Nat) (subject : Value) (env : Env)
    (m : Automaton) (st : String) :
    applyClauses n clauses subject env m st b = applyClauses n clauses subject env m st b' :=
  (rewrite_stable b b' n).1 clauses subject env m st h

/-- The application of one clause reads the budget only through the evaluations
of the terms of the rules. -/
theorem applyClause_stable {b b' : Budget} {clause : Clause}
    (h : ClauseStableAt b b' clause) (n : Nat) (subject : Value) (env : Env)
    (m : Automaton) (st : String) :
    applyClause n clause subject env m st b = applyClause n clause subject env m st b' :=
  (rewrite_stable b b' n).2.1 clause subject env m st h

/-- The application of a sweep reads the budget only through the evaluations of
the terms of the rules. -/
theorem applySweep_stable {b b' : Budget} {clauses : List Clause}
    (h : ClausesStableAt b b' clauses) (n : Nat) (pattern : Expr) (env : Env)
    (m : Automaton) (st : String) :
    applySweep n pattern clauses env m st b = applySweep n pattern clauses env m st b' :=
  (rewrite_stable b b' n).2.2.1 pattern clauses env m st h

/-- The firings of a sweep read the budget only through the evaluations of the
terms of the rules. -/
theorem sweepFirings_stable {b b' : Budget} {clauses : List Clause}
    (h : ClausesStableAt b b' clauses) (n : Nat) (pattern : Expr)
    (firings : List (Env × Value)) (vars : List (String × String)) (env : Env)
    (m : Automaton) (st : String) (collected : List (String × List Value)) :
    sweepFirings n pattern firings vars clauses env m st collected b =
      sweepFirings n pattern firings vars clauses env m st collected b' :=
  (rewrite_stable b b' n).2.2.2 pattern firings vars clauses env m st collected h

/-! ## The congruence of the run -/

/-- The guard of a rule reads the budget only through the evaluations of the
terms of the rules. -/
theorem guardHolds_stable (guard : Option Expr) (env : Env) (st : String) (m : Automaton)
    (b b' : Budget) (h : GuardStableAt b b' guard) :
    guardHolds guard env st m b = guardHolds guard env st m b' := by
  cases guard with
  | none => rfl
  | some guard =>
      simp only [guardHolds]
      have h' : EvalStableAt b b' guard := h
      rw [h' env st m]

/-- The firing of a rule reads the budget only through the evaluations of the
terms of the rules and the fuel of the rewriting. -/
theorem tryFireRule_stable {b b' : Budget} {rule : Rule}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : RuleStableAt b b' rule)
    (subject : Value) (st : String) (m : Automaton) :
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
              rw [guardHolds_stable guard env st m b b' h.1]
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
                              applyClauses b'.rewriteFuel clauses subject env m st b' :=
                            applyClauses_stable h.2 b'.rewriteFuel subject env m st
                          rw [hcl]

/-- The firing of the first rule that matches reads the budget only through
the evaluations of the terms of the rules and the fuel of the rewriting. -/
theorem fireOnce_stable {b b' : Budget} {rules : List Rule}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : RulesStableAt b b' rules)
    (subject : Value) (st : String) (m : Automaton) :
    fireOnce rules subject st m b = fireOnce rules subject st m b' := by
  induction rules generalizing m with
  | nil => rfl
  | cons rule rules ih =>
      simp only [fireOnce]
      have hrule := tryFireRule_stable h2 (h rule List.mem_cons_self) subject st m
      cases h1 : tryFireRule rule subject st m b' with
      | none =>
          simp only [h1, hrule]
          exact ih (fun r hr => h r (List.mem_cons_of_mem rule hr)) m
      | some r =>
          simp only [h1, hrule]

/-- The firing of every rule that matches reads the budget only through the
evaluations of the terms of the rules and the fuel of the rewriting. -/
theorem fireAll_stable {b b' : Budget} {rules : List Rule}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : RulesStableAt b b' rules)
    (subject : Value) (st : String) (m : Automaton) :
    fireAll rules subject st m b = fireAll rules subject st m b' := by
  induction rules generalizing m with
  | nil => rfl
  | cons rule rules ih =>
      simp only [fireAll]
      have hrule := tryFireRule_stable h2 (h rule List.mem_cons_self) subject st m
      cases h1 : tryFireRule rule subject st m b' with
      | none =>
          simp only [h1, hrule]
          exact ih (fun r hr => h r (List.mem_cons_of_mem rule hr)) m
      | some r =>
          simp only [h1, hrule]
          have hrest := ih (fun r' hr' => h r' (List.mem_cons_of_mem rule hr')) r.automaton
          cases h2' : fireAll rules subject st r.automaton b' with
          | none =>
              simp only [h2', hrest]
          | some res =>
              simp only [h2', hrest]

/-- The repetitions of a rule read the budget only through the evaluations of
the terms of the rules and the fuel of the rewriting. -/
theorem repeatFire_stable {b b' : Budget} {rules : List Rule}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : RulesStableAt b b' rules)
    (n : Nat) (subject : Value) (st : String) (m : Automaton) :
    repeatFire n rules subject st m b = repeatFire n rules subject st m b' := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
      simp only [repeatFire]
      have hfire := fireOnce_stable h2 h subject st m
      cases h1 : fireOnce rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some r =>
          simp only [h1, hfire]
          have hrest := ih r.automaton
          cases h2' : repeatFire n rules subject st r.automaton b' with
          | none =>
              simp only [h2', hrest]
          | some res =>
              simp only [h2', hrest]

/-- The rewrite step reads the budget only through the evaluations of the terms
of the rules and the fuel of the rewriting; it does not read the number of
transitions. -/
theorem rewriteStep_stable {b b' : Budget} {rules : List Rule}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : RulesStableAt b b' rules)
    (kind : StrategyKind) (limit : Nat) (subject : Value) (st : String) (m : Automaton) :
    rewriteStep kind limit rules subject st m b = rewriteStep kind limit rules subject st m b' := by
  cases kind with
  | first =>
      simp only [rewriteStep]
      have hfire := fireOnce_stable h2 h subject st m
      cases h1 : fireOnce rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some r =>
          simp only [h1, hfire]
  | all =>
      simp only [rewriteStep]
      have hfire := fireAll_stable h2 h subject st m
      cases h1 : fireAll rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some res =>
          simp only [h1, hfire]
  | «repeat» =>
      simp only [rewriteStep]
      have hfire := repeatFire_stable h2 h limit subject st m
      cases h1 : repeatFire limit rules subject st m b' with
      | none =>
          simp only [h1, hfire]
      | some res =>
          simp only [h1, hfire]

/-- The step of the run reads the budget only through the evaluations of the
terms of the rules and the fuel of the rewriting; it does not read the number
of transitions. -/
theorem step_stable {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (state : String) (label : Label) (m : Automaton) :
    step state label m s b = step state label m s b' := by
  cases s with
  | none =>
      simp only [step]
      cases h1 : lookup m state label with
      | none => rfl
      | some t =>
          simp only [rewriteStep, fireOnce]
          rfl
  | some st =>
      simp only [step]
      cases h1 : lookup m state label with
      | none => rfl
      | some t =>
          have hR : RulesStableAt b b' st.rules := h
          simp only [rewriteStep_stable h2 hR]

/-- The closure of the run reads the budget only through the evaluations of the
terms of the rules and the fuel of the rewriting; it does not read the number
of transitions. -/
theorem closeInternally_stable {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (n : Nat) (state : String) (m : Automaton) :
    closeInternally n state m s b = closeInternally n state m s b' := by
  induction n generalizing state m with
  | zero => rfl
  | succ n ih =>
      simp only [closeInternally]
      cases h1 : lookup m state .internal with
      | none => rfl
      | some t =>
          simp only [step_stable h2 h]
          cases h2' : (step state .internal m s b').nextState with
          | none => rfl
          | some next =>
              simp only
              rw [ih next (step state .internal m s b').automaton]

/-- The loop of the recognition reads the budget only through the evaluations
of the terms of the rules and the fuel of the rewriting; it does not read the
number of transitions. -/
theorem recognizeLoop_stable {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (n : Nat) (input : List String) (state : String) (m : Automaton) :
    recognizeLoop n input state m s b = recognizeLoop n input state m s b' := by
  revert input state m
  refine Nat.strong_induction_on n ?_
  intro n ih input state m
  cases n with
  | zero =>
      simp only [recognizeLoop]
  | succ k =>
      cases input with
      | nil =>
          simp only [recognizeLoop]
      | cons symbol input =>
          simp only [recognizeLoop]
          simp only [step_stable h2 h]
          cases h1 : (step state (.symbol symbol) m s b').nextState with
          | none => rfl
          | some next =>
              simp only
              rw [closeInternally_stable h2 h k next (step state (.symbol symbol) m s b').automaton]
              cases h2' : closeInternally k next (step state (.symbol symbol) m s b').automaton s b' with
              | none => rfl
              | some res =>
                  rcases res with ⟨fuel1, state1, m1, tr1⟩
                  simp only
                  have hle : fuel1 ≤ k :=
                    closeInternally_fuel_le k next (step state (.symbol symbol) m s b').automaton s
                      fuel1 state1 m1 tr1 h2'
                  rw [ih fuel1 (by omega) input state1 m1]

/-- The recognition reads the budget only through the evaluations of the terms
of the rules and the fuel of the rewriting; it does not read the number of
transitions. -/
theorem recognizeAux_stable {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (n : Nat) (input : List String) (state : String) (m : Automaton) :
    recognizeAux n input state m s b = recognizeAux n input state m s b' := by
  cases n with
  | zero =>
      simp only [recognizeAux]
  | succ k =>
      simp only [recognizeAux]
      rw [closeInternally_stable h2 h (Nat.succ k) state m]
      cases h1 : closeInternally (Nat.succ k) state m s b' with
      | none => rfl
      | some res =>
          rcases res with ⟨fuel1, state1, m1, tr1⟩
          simp only
          rw [recognizeLoop_stable h2 h fuel1 input state1 m1]

/--
The recognition of a program is the same under two budgets that evaluate the
terms of the rules the same way and that have the same fuel of the rewriting.

The trace of the run is the same too: the congruence is at the level of the
whole semantics.
-/
theorem recognize_stable {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (hmax : b.maxSteps = b'.maxSteps) (input : List String) (m : Automaton) :
    recognize input m s b = recognize input m s b' := by
  unfold recognize
  rw [hmax]
  exact recognizeAux_stable h2 h b'.maxSteps input m.start m

/--
The answer of the run of a program is the same under two budgets that evaluate
the terms of the rules the same way and that have the same fuel of the
rewriting.

The answer is the acceptance of the run, and not its trace: the trace is the
same as well, by the theorem `recognize_stable`.
-/
theorem acceptedResult_stable {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (hmax : b.maxSteps = b'.maxSteps) (input : List String) (m : Automaton) :
    acceptedResult input m s b = acceptedResult input m s b' := by
  unfold acceptedResult
  rw [recognize_stable h2 h hmax input m]

/--
The answer of the run of a program does not depend on the fuel of the
evaluation, when the evaluations of the terms of the rules are the same under
the two budgets.

The hypothesis is the termination of the run: the run terminates under one of
the budgets, and the other gives the same answer.
-/
theorem acceptedResult_stable_of_termination {b b' : Budget} {s : Option Strategy}
    (h2 : b.rewriteFuel = b'.rewriteFuel) (h : StrategyStableAt b b' s)
    (hmax : b.maxSteps = b'.maxSteps) (input : List String) (m : Automaton) (r : Bool)
    (hr : acceptedResult input m s b = some r) :
    acceptedResult input m s b' = some r := by
  rw [acceptedResult_stable h2 h hmax] at hr
  exact hr

/-! ## The first-order fragment -/

/--
The evaluation of a first-order term does not depend on the fuel, as soon as
the fuel is at least the depth of the term: the two evaluations give the same
result, whatever the order of the two fuels.
-/
theorem evalExpr_firstOrder_agree (e : Expr) (h : e.isFirstOrder = true) (env : Env)
    (st : String) (m : Automaton) (n n' : Nat) (hd : e.depth ≤ min n n') :
    evalExpr n e env st m = evalExpr n' e env st m := by
  have h1 := evalExpr_firstOrder_mono e h env st m n (max n n') (by omega) (by omega)
  have h2 := evalExpr_firstOrder_mono e h env st m n' (max n n') (by omega) (by omega)
  exact h1.trans h2.symm

/--
The term of a first-order term is evaluated the same way by two budgets whose
fuel of the evaluation is at least the depth of the term.
-/
theorem evalStableAt_of_firstOrder {b b' : Budget} {e : Expr} {D : Nat}
    (hf : e.isFirstOrder = true) (hd : e.depth ≤ D) (hD : D ≤ b.evalFuel)
    (hD' : D ≤ b'.evalFuel) : EvalStableAt b b' e := by
  intro env st m
  have hle := evalExpr_firstOrder_agree e hf env st m b.evalFuel b'.evalFuel (by omega)
  simpa only [eval] using hle

/--
The clauses of a rule mention no function, and their depth is bounded.

The relation is an inductive one, because the clauses of a block or of a sweep
are the clauses of the rule itself.
-/
inductive ClauseFirstOrder (D : Nat) : Clause → Prop where
  /-- A removal clause. -/
  | wildcard : left.isFirstOrder = true → left.depth ≤ D →
      ClauseFirstOrder D (.mk left .wildcard)
  /-- An insertion clause. -/
  | rhs : expr.isFirstOrder = true → expr.depth ≤ D →
      ClauseFirstOrder D (.mk left (.rhs expr))
  /-- A sweep: the clauses of its body mention no function. -/
  | sweep : (∀ c ∈ clauses, ClauseFirstOrder D c) →
      ClauseFirstOrder D (.mk left (.sweep clauses))
  /-- A block: the clauses of its body mention no function. -/
  | block : (∀ c ∈ clauses, ClauseFirstOrder D c) →
      ClauseFirstOrder D (.mk left (.block clauses))

/-- A list of clauses mentions no function, and the depth of their terms is
bounded. -/
def ClausesFirstOrder (D : Nat) (clauses : List Clause) : Prop :=
  ∀ c ∈ clauses, ClauseFirstOrder D c

/-- The guard of a rule mentions no function, and the depth of its term is
bounded. -/
def GuardFirstOrder (D : Nat) (g : Option Expr) : Prop :=
  match g with
  | some e => e.isFirstOrder = true ∧ e.depth ≤ D
  | none => True

/-- A rule mentions no function, and the depth of the terms of its guard and
of its clauses is bounded. -/
def RuleFirstOrder (D : Nat) (r : Rule) : Prop :=
  GuardFirstOrder D r.guard ∧ ClausesFirstOrder D r.clauses

/-- A list of rules mentions no function, and the depth of the terms of its
rules is bounded. -/
def RulesFirstOrder (D : Nat) (rules : List Rule) : Prop :=
  ∀ r ∈ rules, RuleFirstOrder D r

/-- The strategy of a program mentions no function, and the depth of the terms
of its rules is bounded. -/
def StrategyFirstOrder (D : Nat) (s : Option Strategy) : Prop :=
  match s with
  | none => True
  | some st => RulesFirstOrder D st.rules

/--
The clauses of a rule that mention no function, and whose depth is bounded, are
evaluation-stable under every pair of budgets whose fuel of the evaluation is
at least the bound.
-/
theorem clauseStableAt_of_firstOrder (D : Nat) (c : Clause) (h : ClauseFirstOrder D c)
    (b b' : Budget) (hD : D ≤ b.evalFuel) (hD' : D ≤ b'.evalFuel) :
    ClauseStableAt b b' c := by
  cases h with
  | wildcard hf hd =>
      exact ClauseStableAt.wildcard (evalStableAt_of_firstOrder hf hd hD hD')
  | rhs hf hd =>
      exact ClauseStableAt.rhs (evalStableAt_of_firstOrder hf hd hD hD')
  | sweep h =>
      exact ClauseStableAt.sweep (fun c' hc' =>
        clauseStableAt_of_firstOrder D c' (h c' hc') b b' hD hD')
  | block h =>
      exact ClauseStableAt.block (fun c' hc' =>
        clauseStableAt_of_firstOrder D c' (h c' hc') b b' hD hD')

/--
The rules of a program that mention no function, and whose terms have a
bounded depth, are evaluation-stable under every pair of budgets whose fuel
of the evaluation is at least the bound.
-/
theorem ruleStableAt_of_firstOrder (D : Nat) (r : Rule) (h : RuleFirstOrder D r)
    (b b' : Budget) (hD : D ≤ b.evalFuel) (hD' : D ≤ b'.evalFuel) :
    RuleStableAt b b' r := by
  rcases r with ⟨pattern, guard, clauses⟩
  constructor
  · cases guard with
    | none => trivial
    | some guard =>
        have h1 := h.1
        exact evalStableAt_of_firstOrder h1.1 h1.2 hD hD'
  · intro c hc
    exact clauseStableAt_of_firstOrder D c (h.2 c hc) b b' hD hD'

/--
The strategy of a program that mentions no function, and whose terms have a
bounded depth, is evaluation-stable under every pair of budgets whose fuel
of the evaluation is at least the bound.
-/
theorem strategyStableAt_of_firstOrder (D : Nat) (s : Option Strategy)
    (h : StrategyFirstOrder D s) (b b' : Budget) (hD : D ≤ b.evalFuel)
    (hD' : D ≤ b'.evalFuel) : StrategyStableAt b b' s := by
  cases s with
  | none => trivial
  | some st =>
      intro r hr
      exact ruleStableAt_of_firstOrder D r (h r hr) b b' hD hD'

/--
The run of a program that mentions no function, and whose terms have a bounded
depth, is the same under every pair of budgets whose fuel of the evaluation is
at least the bound and whose fuel of the rewriting is the same.

The answer of the run is the same, and so is its trace.
-/
theorem recognize_firstOrder_cong {b b' : Budget} {s : Option Strategy} {D : Nat}
    (h : StrategyFirstOrder D s) (hD : D ≤ b.evalFuel) (hD' : D ≤ b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (hmax : b.maxSteps = b'.maxSteps)
    (input : List String) (m : Automaton) :
    recognize input m s b = recognize input m s b' := by
  have hs := strategyStableAt_of_firstOrder D s h b b' hD hD'
  exact recognize_stable h2 hs hmax input m

/--
The answer of the run of a program that mentions no function, and whose terms
have a bounded depth, does not depend on the fuel of the evaluation.

This is the theorem of the paper: the fuel of the evaluation is an artefact
of the bounded model, for the programs whose terms mention no function.
-/
theorem acceptedResult_firstOrder_cong {b b' : Budget} {s : Option Strategy} {D : Nat}
    (h : StrategyFirstOrder D s) (hD : D ≤ b.evalFuel) (hD' : D ≤ b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (hmax : b.maxSteps = b'.maxSteps)
    (input : List String) (m : Automaton) :
    acceptedResult input m s b = acceptedResult input m s b' := by
  have hs := strategyStableAt_of_firstOrder D s h b b' hD hD'
  exact acceptedResult_stable h2 hs hmax input m

/-! ## The encoded program of a counter machine -/

/--
The pattern of the internal transition of the machine, when the machine tests
a counter for zero, mentions no function.
-/
theorem machinePattern_configZeroPattern_isFirstOrder (M : CounterMachine) (i c : Nat) :
    (machinePattern (configZeroPattern M i c)).isFirstOrder = true :=
  machinePattern_isFirstOrder _ (configZeroPattern_isFirstOrder M i c)

/--
The depth of the pattern of the internal transition of the machine, when the
machine tests a counter for zero: at most five more than the number of the
counters of the machine.
-/
theorem machinePattern_configZeroPattern_depth (M : CounterMachine) (i c : Nat) :
    (machinePattern (configZeroPattern M i c)).depth ≤ M.counterCount + 5 := by
  rw [machinePattern_depth]
  have h := configZeroPattern_depth M i c
  omega

/--
The value of the configuration of the zero test mentions no function: it is
the pattern of the zero test itself.
-/
theorem configZeroValue_isFirstOrder (M : CounterMachine) (i c : Nat) :
    (configZeroValue M i c).isFirstOrder = true := by
  show (configZeroPattern M i c).isFirstOrder = true
  exact configZeroPattern_isFirstOrder M i c

/--
The depth of the value of the configuration of the zero test: at most three
more than the number of the counters of the machine.
-/
theorem configZeroValue_depth (M : CounterMachine) (i c : Nat) :
    (configZeroValue M i c).depth ≤ M.counterCount + 3 := by
  show (configZeroPattern M i c).depth ≤ M.counterCount + 3
  exact configZeroPattern_depth M i c

/--
The term of the loading rule that loads one more symbol mentions no function.
-/
theorem loadSymbol_isFirstOrder (M : CounterMachine) :
    (Expr.arrow (.pair (.sym loadName) (.sym loadSymbol))
      (.pair (.sym loadName) (configUpdate M M.start 0 1))).isFirstOrder = true := by
  simp [Expr.isFirstOrder, configUpdate_isFirstOrder M M.start 0 1]

/--
The depth of the term of the loading rule that loads one more symbol: at most
five more than the number of the counters of the machine.
-/
theorem loadSymbol_depth (M : CounterMachine) :
    (Expr.arrow (.pair (.sym loadName) (.sym loadSymbol))
      (.pair (.sym loadName) (configUpdate M M.start 0 1))).depth ≤ M.counterCount + 5 := by
  have h := configUpdate_depth M M.start 0 1
  simp only [Expr.depth]
  omega

/--
The term of the loading rule that starts the machine mentions no function.
-/
theorem loadMarker_isFirstOrder (M : CounterMachine) :
    (Expr.arrow (.pair (.sym loadName) (.sym markerName))
      (.pair (.sym machineName) (configUpdate M M.start 0 1))).isFirstOrder = true := by
  simp [Expr.isFirstOrder, configUpdate_isFirstOrder M M.start 0 1]

/--
The depth of the term of the loading rule that starts the machine: at most
five more than the number of the counters of the machine.
-/
theorem loadMarker_depth (M : CounterMachine) :
    (Expr.arrow (.pair (.sym loadName) (.sym markerName))
      (.pair (.sym machineName) (configUpdate M M.start 0 1))).depth ≤ M.counterCount + 5 := by
  have h := configUpdate_depth M M.start 0 1
  simp only [Expr.depth]
  omega

/--
The rule that loads one more symbol mentions no function, and the depth of its
terms is bounded.
-/
theorem loadRule_firstOrder (M : CounterMachine) :
    RuleFirstOrder (M.counterCount + 5) (loadRule M) := by
  simp only [loadRule, machineRule, machineInsertion,
    RuleFirstOrder, GuardFirstOrder, ClausesFirstOrder]
  constructor
  · trivial
  · intro cl' hc'
    simp at hc'
    rcases hc' with rfl | rfl | rfl
    · exact ClauseFirstOrder.rhs (loadSymbol_isFirstOrder M) (loadSymbol_depth M)
    · exact ClauseFirstOrder.rhs (loadMarker_isFirstOrder M) (loadMarker_depth M)
    · exact ClauseFirstOrder.rhs
        (machineTerm_isFirstOrder _ _ (configUpdate_isFirstOrder M M.start 0 1))
        (by have h := machineTerm_configUpdate_depth M M.start 0 1; omega)

/--
The rule of the case of an instruction that increments a counter mentions no
function, and the depth of its terms is bounded.
-/
theorem incrementRule_firstOrder (M : CounterMachine) (i c target : Nat) :
    RuleFirstOrder (M.counterCount + 5) (incrementRule M i c target) := by
  simp only [incrementRule, machineRule, machineInsertion, machineRemoval,
    RuleFirstOrder, GuardFirstOrder, ClausesFirstOrder]
  constructor
  · trivial
  · intro cl' hc'
    simp at hc'
    rcases hc' with rfl | rfl
    · exact ClauseFirstOrder.wildcard
        (machinePattern_isFirstOrder _ (configPattern_isFirstOrder M i))
        (by rw [machinePattern_configPattern_depth]; omega)
    · exact ClauseFirstOrder.rhs
        (machineTerm_isFirstOrder _ _ (configUpdate_isFirstOrder M target c 1))
        (by have h := machineTerm_configUpdate_depth M target c 1; omega)

/--
The rule of the case of an instruction whose counter is zero mentions no
function, and the depth of its terms is bounded.
-/
theorem zeroRule_firstOrder (M : CounterMachine) (i c target : Nat) :
    RuleFirstOrder (M.counterCount + 5) (zeroRule M i c target) := by
  simp only [zeroRule, machineRule, machineInsertion, machineRemoval,
    RuleFirstOrder, GuardFirstOrder, ClausesFirstOrder]
  constructor
  · trivial
  · intro cl' hc'
    simp at hc'
    rcases hc' with rfl | rfl
    · exact ClauseFirstOrder.wildcard
        (machinePattern_configZeroPattern_isFirstOrder M i c)
        (machinePattern_configZeroPattern_depth M i c)
    · exact ClauseFirstOrder.rhs
        (machineTerm_isFirstOrder _ _ (configZeroValue_isFirstOrder M target c))
        (by rw [machineTerm_depth]; have h := configZeroValue_depth M target c; omega)

/--
The rule of the case of an instruction whose counter is not zero mentions no
function, and the depth of its terms is bounded.
-/
theorem decrementRule_firstOrder (M : CounterMachine) (i c target : Nat) :
    RuleFirstOrder (M.counterCount + 5) (decrementRule M i c target) := by
  simp only [decrementRule, machineRule, machineInsertion, machineRemoval,
    RuleFirstOrder, GuardFirstOrder, ClausesFirstOrder]
  constructor
  · trivial
  · intro cl' hc'
    simp at hc'
    rcases hc' with rfl | rfl
    · exact ClauseFirstOrder.wildcard
        (machinePattern_isFirstOrder _ (configPattern_isFirstOrder M i))
        (by rw [machinePattern_configPattern_depth]; omega)
    · exact ClauseFirstOrder.rhs
        (machineTerm_isFirstOrder _ _ (configUpdate_isFirstOrder M target c (-1)))
        (by have h := machineTerm_configUpdate_depth M target c (-1); omega)

/--
The rule of an instruction that halts mentions no function, and the depth of
its terms is bounded.
-/
theorem haltRule_firstOrder (M : CounterMachine) (i : Nat) (accepts : Bool) :
    RuleFirstOrder (M.counterCount + 5) (haltRule M i accepts) := by
  simp only [haltRule, machineRule, machineInsertion, machineRemoval,
    RuleFirstOrder, GuardFirstOrder, ClausesFirstOrder]
  constructor
  · trivial
  · intro cl' hc'
    simp at hc'
    rcases hc' with rfl | rfl
    · exact ClauseFirstOrder.wildcard
        (machinePattern_isFirstOrder _ (configPattern_isFirstOrder M i))
        (by rw [machinePattern_configPattern_depth]; omega)
    · exact ClauseFirstOrder.rhs
        (machineTerm_isFirstOrder _ _ (configPattern_isFirstOrder M i))
        (by rw [machineTerm_depth]; rw [configPattern_depth]; omega)

/--
The rules of an instruction mention no function, and the depth of their terms
is bounded.
-/
theorem instructionRules_firstOrder (M : CounterMachine) :
    ∀ (i : Nat) (instr : Instr),
      RulesFirstOrder (M.counterCount + 5) (instructionRules M i instr) := by
  intro i instr
  cases instr with
  | inc c target =>
      simp only [instructionRules, RulesFirstOrder]
      intro r hr
      simp at hr
      rcases hr with rfl
      exact incrementRule_firstOrder M i c target
  | dec c zeroTarget nonzeroTarget =>
      simp only [instructionRules, RulesFirstOrder]
      intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · exact zeroRule_firstOrder M i c zeroTarget
      · exact decrementRule_firstOrder M i c nonzeroTarget
  | halt accepts =>
      simp only [instructionRules, RulesFirstOrder]
      intro r hr
      simp at hr
      rcases hr with rfl
      exact haltRule_firstOrder M i accepts

/--
The rules of the instructions of a list mention no function, and the depth of
their terms is bounded.
-/
theorem machineRulesFrom_firstOrder (M : CounterMachine) :
    ∀ (i : Nat) (instrs : List Instr),
      RulesFirstOrder (M.counterCount + 5) (machineRulesFrom M i instrs) := by
  intro i instrs
  induction instrs generalizing i with
  | nil =>
      simp only [machineRulesFrom, RulesFirstOrder]
      intro r hr
      simp at hr
  | cons instr rest ih =>
      simp only [machineRulesFrom, RulesFirstOrder]
      intro r hr
      simp only [List.mem_append] at hr
      rcases hr with hr | hr
      · exact instructionRules_firstOrder M i instr r hr
      · exact ih (i + 1) r hr

/--
The rules of the machine mention no function, and the depth of their terms is
bounded.
-/
theorem machineRules_firstOrder (M : CounterMachine) :
    RulesFirstOrder (M.counterCount + 5) (machineRules M) := by
  simp only [machineRules]
  exact machineRulesFrom_firstOrder M 0 M.instrs

/--
The rules of the encoded program mention no function, and the depth of their
terms is bounded by the number of the counters of the machine plus five.
-/
theorem encodeRules_firstOrder (M : CounterMachine) :
    RulesFirstOrder (M.counterCount + 5) (encodeRules M) := by
  simp only [encodeRules, RulesFirstOrder]
  intro r hr
  simp at hr
  rcases hr with hr | hr
  · rw [hr]
    exact loadRule_firstOrder M
  · exact machineRules_firstOrder M r hr

/--
The strategy of the encoded program mentions no function, and the depth of the
terms of its rules is bounded by the number of the counters of the machine
plus five.
-/
theorem encodeStrategy_firstOrder (M : CounterMachine) :
    StrategyFirstOrder (M.counterCount + 5) (encodeStrategy M) := by
  simp only [encodeStrategy, StrategyFirstOrder]
  exact encodeRules_firstOrder M

/--
The run of the encoded program of a counter machine is the same under every
pair of budgets whose fuel of the evaluation is at least the number of the
counters of the machine plus five, and whose fuel of the rewriting and number
of transitions are the same.

The answer of the run is the same, and so is its trace.
-/
theorem recognize_encoded_cong (M : CounterMachine) (input : List String)
    (b b' : Budget) (hD : M.counterCount + 5 ≤ b.evalFuel) (hD' : M.counterCount + 5 ≤ b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (hmax : b.maxSteps = b'.maxSteps) :
    recognize input (loadAutomaton M) (encodeStrategy M) b =
      recognize input (loadAutomaton M) (encodeStrategy M) b' := by
  have h := encodeStrategy_firstOrder M
  exact recognize_firstOrder_cong h hD hD' h2 hmax input (loadAutomaton M)

/--
The answer of the run of the encoded program of a counter machine does not
depend on the fuel of the evaluation, as soon as the fuel is at least the
number of the counters of the machine plus five.

The fuel of the budget of the machine is the number of the counters plus
eight, and so it is more than enough: the fuel of the evaluation of the terms
of the encoding is an artefact of the bounded model.
-/
theorem acceptedResult_encoded_cong (M : CounterMachine) (input : List String)
    (b b' : Budget) (hD : M.counterCount + 5 ≤ b.evalFuel) (hD' : M.counterCount + 5 ≤ b'.evalFuel)
    (h2 : b.rewriteFuel = b'.rewriteFuel) (hmax : b.maxSteps = b'.maxSteps) :
    acceptedResult input (loadAutomaton M) (encodeStrategy M) b =
      acceptedResult input (loadAutomaton M) (encodeStrategy M) b' := by
  have h := encodeStrategy_firstOrder M
  exact acceptedResult_firstOrder_cong h hD hD' h2 hmax input (loadAutomaton M)

/--
The answer of the run of the encoded program of a counter machine under the
budget of the machine does not depend on the fuel of the evaluation of any
other budget whose fuel of the rewriting and number of transitions are the
same.

The budget of the machine gives the evaluator the fuel of the number of the
counters plus eight, and the terms of the encoding need five.
-/
theorem acceptedResult_encoded_budget_cong (M : CounterMachine) (input : List String)
    (F : Nat) (b' : Budget) (hfit : CounterMachine.FitsBudget M b')
    (h2 : (M.budget F).rewriteFuel = b'.rewriteFuel)
    (hmax : (M.budget F).maxSteps = b'.maxSteps) :
    acceptedResult input (loadAutomaton M) (encodeStrategy M) (M.budget F) =
      acceptedResult input (loadAutomaton M) (encodeStrategy M) b' := by
  have hD : M.counterCount + 5 ≤ (M.budget F).evalFuel := by
    simp only [CounterMachine.budget]
    omega
  have hD' : M.counterCount + 5 ≤ b'.evalFuel := by
    simp only [CounterMachine.FitsBudget] at hfit
    omega
  exact acceptedResult_encoded_cong M input (M.budget F) b' hD hD' h2 hmax

end

end Quiver
