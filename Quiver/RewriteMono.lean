/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Rewrite

public import Mathlib.Data.Nat.Init

/-!
# The fuel of the rewriting does not change its result

The rewriting of the module `Quiver/Rewrite.lean` is a bounded model of the
rewriting of the reference implementation: the application of the clauses of a
rule spends one unit of fuel at every clause it applies, and it fails when the
fuel runs out.  The bound is an artefact of the formalisation, and not a
property of the language, and this module proves that the artefact is
invisible in the results: an application of clauses that succeeds with a given
fuel succeeds with any larger fuel, and it gives the *same* environment, the
same automaton and the same trace.

The theorem is the second of the three that make the bounded model adequate:
the fuel of the evaluation, the fuel of the rewriting and the number of steps
of the run are the three bounds of a run, and this module proves that the
second of them does not change the outcome of a run.

The proof is an induction on the fuel, with a strong induction, and it is
mutual: the application of the clauses of a rule may apply a sweep, a sweep
runs the clauses of its body, and a block of clauses applies clauses.  The
budget of the run is a parameter of the statement, and the fuel of the
evaluation is part of it: the terms of the rules are evaluated with the fuel
of the evaluation, and that fuel is not changed here.
-/

namespace Quiver

@[expose] public section

/--
The monotonicity of the rewriting, in its four halves: the application of a
list of clauses, the application of one clause, the application of a sweep, and
the firings of a sweep.

The statement is the conjunction of the four halves, so that the induction on
the fuel is mutual: a clause may be a sweep, a sweep runs clauses, and a block
of clauses runs clauses.
-/
def RewriteMono (n : Nat) : Prop :=
  (∀ (n' : Nat), n ≤ n' →
    ∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton)
      (st : String) (b : Budget) (r : ClauseResult),
      applyClauses n clauses subject env m st b = some r →
      applyClauses n' clauses subject env m st b = some r) ∧
  (∀ (n' : Nat), n ≤ n' →
    ∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton)
      (st : String) (b : Budget) (r : ClauseResult),
      applyClause n clause subject env m st b = some r →
      applyClause n' clause subject env m st b = some r) ∧
  (∀ (n' : Nat), n ≤ n' →
    ∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton)
      (st : String) (b : Budget) (r : ClauseResult),
      applySweep n pattern clauses env m st b = some r →
      applySweep n' pattern clauses env m st b = some r) ∧
  (∀ (n' : Nat), n ≤ n' →
    ∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
      (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
      (collected : List (String × List Value)) (b : Budget)
      (r : List (String × List Value) × Automaton × Trace),
      sweepFirings n pattern firings vars clauses env m st collected b = some r →
      sweepFirings n' pattern firings vars clauses env m st collected b = some r)

/-- The rewriting with more fuel gives the same result, for every fuel. -/
theorem rewrite_mono : ∀ n : Nat, RewriteMono n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  simp only [RewriteMono]
  constructor
  · -- the application of a list of clauses
    intro n' hn clauses subject env m st b r h
    cases n with
    | zero =>
        simp only [applyClauses] at h
        exact absurd h (by simp)
    | succ k =>
        cases n' with
        | zero => omega
        | succ k' =>
          cases clauses with
          | nil =>
              simp only [applyClauses] at h ⊢
              exact h
          | cons c clauses =>
              simp only [applyClauses] at h ⊢
              cases h1 : applyClause k c subject env m st b with
              | none =>
                  simp only [h1] at h
                  cases h
              | some r1 =>
                  cases h2 : applyClauses k clauses subject r1.env r1.automaton st b with
                  | none =>
                      simp only [h1, h2] at h
                      cases h
                  | some r2 =>
                      simp only [h1, h2] at h
                      have hr : r = ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ :=
                        Option.some.inj h.symm
                      rw [hr]
                      have h1' : applyClause k' c subject env m st b = some r1 :=
                        (ih k (by omega)).2.1 k' (by omega) c subject env m st b r1 h1
                      have h2' : applyClauses k' clauses subject r1.env r1.automaton st b = some r2 :=
                        (ih k (by omega)).1 k' (by omega) clauses subject r1.env r1.automaton st b r2 h2
                      simp only [h1', h2']
  constructor
  · -- the application of one clause
    intro n' hn clause subject env m st b r h
    cases n with
    | zero =>
        simp only [applyClause] at h
        exact absurd h (by simp)
    | succ k =>
        cases n' with
        | zero => omega
        | succ k' =>
          cases clause with
          | mk left right =>
              cases right with
              | wildcard =>
                  simp only [applyClause] at h ⊢
                  exact h
              | rhs expr =>
                  simp only [applyClause] at h ⊢
                  exact h
              | sweep clauses =>
                  simp only [applyClause] at h ⊢
                  exact (ih k (by omega)).2.2.1 k' (by omega) left clauses env m st b r h
              | block clauses =>
                  simp only [applyClause] at h ⊢
                  cases h1 : matchTerm left subject env with
                  | none =>
                      simp only [h1] at h
                      exact h
                  | some env2 =>
                      cases h2 : applyClauses k clauses subject env2 m st b with
                      | none =>
                          simp only [h1, h2] at h
                          cases h
                      | some r2 =>
                          simp only [h1, h2] at h
                          have hr : r = ⟨r2.env, r2.automaton, r2.trace⟩ :=
                            Option.some.inj h.symm
                          rw [hr]
                          have h2' : applyClauses k' clauses subject env2 m st b = some r2 :=
                            (ih k (by omega)).1 k' (by omega) clauses subject env2 m st b r2 h2
                          simp only [h2']
  constructor
  · -- the application of a sweep
    intro n' hn pattern clauses env m st b r h
    cases n with
    | zero =>
        simp only [applySweep] at h
        exact absurd h (by simp)
    | succ k =>
        cases n' with
        | zero => omega
        | succ k' =>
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
                  some ⟨env.merge (Env.ofBindings (List.map (fun p => (p.fst, Value.set p.snd)) collected)),
                    m1, tr⟩)
              = some r := h
          cases h1 : sweepFirings k pattern firings vars clauses env m st collected0 b with
          | none =>
              simp only [h1] at h'
              cases h'
          | some res =>
              simp only [h1] at h'
              have hr : r = ⟨env.merge (Env.ofBindings (res.1.map fun p => (p.1, Value.set p.2))),
                  res.2.1, res.2.2⟩ := Option.some.inj h'.symm
              rw [hr]
              have h1' : sweepFirings k' pattern firings vars clauses env m st collected0 b = some res :=
                (ih k (by omega)).2.2.2 k' (by omega) pattern firings vars clauses env m st
                  collected0 b res h1
              have happly : applySweep (k'+1) pattern clauses env m st b =
                  (match sweepFirings k' pattern firings vars clauses env m st collected0 b with
                    | none => none
                    | some (collected, m1, tr) =>
                      some ⟨env.merge (Env.ofBindings (List.map (fun p => (p.fst, Value.set p.snd)) collected)),
                        m1, tr⟩) := rfl
              rw [happly]
              simp only [h1']
  · -- the firings of a sweep
    intro n' hn pattern firings vars clauses env m st collected b r h
    cases n with
    | zero =>
        simp only [sweepFirings] at h
        exact absurd h (by simp)
    | succ k =>
        cases n' with
        | zero => omega
        | succ k' =>
          cases firings with
          | nil =>
              simp only [sweepFirings] at h ⊢
              exact h
          | cons f firings =>
              rcases f with ⟨firingEnv, term⟩
              simp only [sweepFirings] at h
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
                  = some r := h
              cases h1 : applyClauses k clauses term firingScope m st b with
              | none =>
                  simp only [h1] at h'
                  cases h'
              | some r1 =>
                  cases h2 : sweepFirings k pattern firings vars clauses env r1.automaton st collected1 b with
                  | none =>
                      simp only [h1, h2] at h'
                      cases h'
                  | some r2 =>
                      simp only [h1, h2] at h'
                      have hr : r = (r2.1, r2.2.1, [traceSweep pattern term] ++ r1.trace ++ r2.2.2) :=
                        Option.some.inj h'.symm
                      rw [hr]
                      have h1' : applyClauses k' clauses term firingScope m st b = some r1 :=
                        (ih k (by omega)).1 k' (by omega) clauses term firingScope m st b r1 h1
                      have h2' : sweepFirings k' pattern firings vars clauses env r1.automaton st collected1 b = some r2 :=
                        (ih k (by omega)).2.2.2 k' (by omega) pattern firings vars clauses env
                          r1.automaton st collected1 b r2 h2
                      have hfir : sweepFirings (k'+1) pattern ((firingEnv, term) :: firings) vars clauses env m st
                          collected b =
                          (match applyClauses k' clauses term firingScope m st b with
                            | none => none
                            | some r1 =>
                              match sweepFirings k' pattern firings vars clauses env r1.automaton st collected1 b with
                              | none => none
                              | some (collected2, m2, tr2) =>
                                some (collected2, m2, [traceSweep pattern term] ++ r1.trace ++ tr2)) := rfl
                      rw [hfir]
                      simp only [h1', h2']

/-- The application of a list of clauses with more fuel gives the same result:
the same environment, the same automaton and the same trace. -/
theorem applyClauses_mono (n n' : Nat) (h : n ≤ n') (clauses : List Clause) (subject : Value)
    (env : Env) (m : Automaton) (st : String) (b : Budget) (r : ClauseResult)
    (hr : applyClauses n clauses subject env m st b = some r) :
    applyClauses n' clauses subject env m st b = some r :=
  (rewrite_mono n).1 n' h clauses subject env m st b r hr

/-- The application of one clause with more fuel gives the same result: the
same environment, the same automaton and the same trace. -/
theorem applyClause_mono (n n' : Nat) (h : n ≤ n') (clause : Clause) (subject : Value)
    (env : Env) (m : Automaton) (st : String) (b : Budget) (r : ClauseResult)
    (hr : applyClause n clause subject env m st b = some r) :
    applyClause n' clause subject env m st b = some r :=
  (rewrite_mono n).2.1 n' h clause subject env m st b r hr

/-- The application of a sweep with more fuel gives the same result: the same
environment, the same automaton and the same trace. -/
theorem applySweep_mono (n n' : Nat) (h : n ≤ n') (pattern : Expr) (clauses : List Clause)
    (env : Env) (m : Automaton) (st : String) (b : Budget) (r : ClauseResult)
    (hr : applySweep n pattern clauses env m st b = some r) :
    applySweep n' pattern clauses env m st b = some r :=
  (rewrite_mono n).2.2.1 n' h pattern clauses env m st b r hr

/-- The firings of a sweep with more fuel give the same result: the same
collection, the same automaton and the same trace. -/
theorem sweepFirings_mono (n n' : Nat) (h : n ≤ n') (pattern : Expr)
    (firings : List (Env × Value)) (vars : List (String × String)) (clauses : List Clause)
    (env : Env) (m : Automaton) (st : String) (collected : List (String × List Value))
    (b : Budget) (r : List (String × List Value) × Automaton × Trace)
    (hr : sweepFirings n pattern firings vars clauses env m st collected b = some r) :
    sweepFirings n' pattern firings vars clauses env m st collected b = some r :=
  (rewrite_mono n).2.2.2 n' h pattern firings vars clauses env m st collected b r hr

end

end Quiver
