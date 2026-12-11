/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.GuardSound

/-!
# The clauses and the internal transitions

This module shows that the rewriting semantics keeps the internal transitions
of the automaton, when the clauses of the program do not touch them.

The statement is the one the cycle guard of `Quiver/Guard.lean` rests on: the
analysis of the rules tells whether the rules may insert or remove an internal
transition; when they may not, the internal transitions of the automaton are
the same before and after the rewriting, and so the closure of a state on them
never ends.

The proof is by induction on the budget of the rewriting.  The application of
the clauses, the application of a clause, the sweep and the firings of a sweep
form a mutual block, and the induction is a strong one, so that the four of
them are available at every budget below the one under consideration.

## The set variables of a sweep

A sweep collects the values its set variables match, and the names it binds
are the names of the set variables of the pattern: they begin with `%`, and so
the environment the sweep returns is sound.  The two lemmas of this module
that carry this fact are `rewriteSetVariables_sound` and `collectVars_sound`.
-/

namespace Quiver

/-! ## The properties of the rewriting -/

/-- The application of a list of clauses keeps the internal transitions of the
automaton, and binds nothing but variables. -/
def ClausesProp (fuel : Nat) (b : Budget) : Prop :=
  ∀ (clauses : List Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
    (r : ClauseResult),
    Env.Sound env →
    (∀ c ∈ clauses, clauseTouchesInternal c = false) →
    applyClauses fuel clauses subject env m st b = some r →
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m

/-- The application of a clause keeps the internal transitions of the
automaton, and binds nothing but variables. -/
def ClauseProp (fuel : Nat) (b : Budget) : Prop :=
  ∀ (clause : Clause) (subject : Value) (env : Env) (m : Automaton) (st : String)
    (r : ClauseResult),
    Env.Sound env →
    clauseTouchesInternal clause = false →
    applyClause fuel clause subject env m st b = some r →
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m

/-- The application of a sweep keeps the internal transitions of the automaton,
and binds nothing but variables. -/
def SweepProp (fuel : Nat) (b : Budget) : Prop :=
  ∀ (pattern : Expr) (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
    (r : ClauseResult),
    Env.Sound env →
    (∀ c ∈ clauses, clauseTouchesInternal c = false) →
    applySweep fuel pattern clauses env m st b = some r →
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m

/-- The firings of a sweep keep the internal transitions of the automaton. -/
def FiringsProp (fuel : Nat) (b : Budget) : Prop :=
  ∀ (pattern : Expr) (firings : List (Env × Value)) (vars : List (String × String))
    (clauses : List Clause) (env : Env) (m : Automaton) (st : String)
    (collected : List (String × List Value))
    (r : List (String × List Value) × Automaton × Trace),
    Env.Sound env →
    (∀ c ∈ clauses, clauseTouchesInternal c = false) →
    (∀ p ∈ vars, p.1.startsWith "%" = true) →
    (∀ p ∈ collected, p.1.startsWith "%" = true) →
    (∀ f ∈ firings, Env.Sound f.1) →
    sweepFirings fuel pattern firings vars clauses env m st collected b = some r →
    (∀ p ∈ r.1, p.1.startsWith "%" = true) ∧ internalTransitions r.2.1 = internalTransitions m

/-! ## The auxiliary facts -/

/-- The fresh variables of a sweep stand for set variables. -/
theorem freshFor_sound (name : String) (vars : List (String × String))
    (hv : ∀ p ∈ vars, p.1.startsWith "%" = true) (hn : name.startsWith "%" = true) :
    ∀ p ∈ (freshFor name vars).2, p.1.startsWith "%" = true := by
  cases hf : vars.find? (fun p => p.1 == name) with
  | none =>
      have h2 : (freshFor name vars).2 = (name, freshVariable name vars.length) :: vars := by
        simp [freshFor, hf]
      rw [h2]
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst hp
        exact hn
      · exact hv p hp
  | some x =>
      have h2 : (freshFor name vars).2 = vars := by
        simp [freshFor, hf]
      rw [h2]
      intro p hp
      exact hv p hp

/-- The rewriting of the set variables of a pattern keeps the names of the
fresh variables set variables. -/
theorem rewriteSetVariables_sound :
    ∀ (e : Expr) (env : Env) (vars : List (String × String)),
      (∀ p ∈ vars, p.1.startsWith "%" = true) →
      ∀ (e' : Expr) (vars' : List (String × String)),
        rewriteSetVariables e env vars = (e', vars') →
        ∀ p ∈ vars', p.1.startsWith "%" = true := by
  refine rewriteSetVariables.induct
    (motive_1 := fun e env vars =>
      (∀ p ∈ vars, p.1.startsWith "%" = true) →
      ∀ (e' : Expr) (vars' : List (String × String)),
        rewriteSetVariables e env vars = (e', vars') →
        ∀ p ∈ vars', p.1.startsWith "%" = true)
    (motive_2 := fun items env vars =>
      (∀ p ∈ vars, p.1.startsWith "%" = true) →
      ∀ (items' : List Expr) (vars' : List (String × String)),
        rewriteSeqVars items env vars = (items', vars') →
        ∀ p ∈ vars', p.1.startsWith "%" = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name env vars hcond hv e' vars' h
    have hn : name.startsWith "%" = true := by
      simp only [Bool.and_eq_true] at hcond
      exact hcond.1
    simp only [rewriteSetVariables] at h
    rw [ite_eq_left hcond] at h
    injection h with hx hy
    exact by simpa only [hy] using (freshFor_sound name vars hv hn)
  · intro name env vars hcond hv e' vars' h
    simp only [rewriteSetVariables] at h
    rw [ite_eq_right hcond] at h
    injection h with hx hy
    exact by simpa only [hy] using hv
  · intro varName inner env vars hcond ih hv e' vars' h
    have hn : varName.startsWith "%" = true := by
      simp only [Bool.and_eq_true] at hcond
      exact hcond.1
    simp only [rewriteSetVariables] at h
    rw [ite_eq_left hcond] at h
    have h1 : ∀ p ∈ (rewriteSetVariables inner env vars).snd, p.1.startsWith "%" = true := by
      exact ih hv _ _ rfl
    injection h with hx hy
    exact by simpa only [hy] using
      (freshFor_sound varName (rewriteSetVariables inner env vars).snd h1 hn)
  · intro varName inner env vars hcond ih hv e' vars' h
    simp only [rewriteSetVariables] at h
    rw [ite_eq_right hcond] at h
    have h1 : ∀ p ∈ (rewriteSetVariables inner env vars).snd, p.1.startsWith "%" = true := by
      exact ih hv _ _ rfl
    injection h with hx hy
    exact by simpa only [hy] using h1
  · intro l r env vars r1 ihl ihr hv e' vars' h
    simp only [rewriteSetVariables] at h
    have h1 : ∀ p ∈ (rewriteSetVariables l env vars).snd, p.1.startsWith "%" = true := by
      exact ihl hv _ _ rfl
    have h2 : ∀ p ∈ (rewriteSetVariables r env (rewriteSetVariables l env vars).snd).snd,
        p.1.startsWith "%" = true := by
      exact ihr h1 _ _ rfl
    injection h with hx hy
    exact by simpa only [hy] using h2
  · intro items env vars ih hv e' vars' h
    simp only [rewriteSetVariables] at h
    have h1 : ∀ p ∈ (rewriteSeqVars items env vars).snd, p.1.startsWith "%" = true := by
      exact ih hv _ _ rfl
    injection h with hx hy
    exact by simpa only [hy] using h1
  · intro l r env vars r1 ihl ihr hv e' vars' h
    simp only [rewriteSetVariables] at h
    have h1 : ∀ p ∈ (rewriteSetVariables l env vars).snd, p.1.startsWith "%" = true := by
      exact ihl hv _ _ rfl
    have h2 : ∀ p ∈ (rewriteSetVariables r env (rewriteSetVariables l env vars).snd).snd,
        p.1.startsWith "%" = true := by
      exact ihr h1 _ _ rfl
    injection h with hx hy
    exact by simpa only [hy] using h2
  · intro e env vars h1 h2 h3 h4 h5 hv e' vars' h
    rw [rewriteSetVariables.eq_6 e env vars h1 h2 h3 h4 h5] at h
    injection h with hx hy
    exact by simpa only [hy] using hv
  · intro env vars hv items' vars' h
    simp only [rewriteSeqVars] at h
    injection h with hx hy
    exact by simpa only [hy] using hv
  · intro e es env vars r ihe ihes hv items' vars' h
    simp only [rewriteSeqVars] at h
    have h1 : ∀ p ∈ (rewriteSetVariables e env vars).snd, p.1.startsWith "%" = true := by
      exact ihe hv _ _ rfl
    have h2 : ∀ p ∈ (rewriteSeqVars es env (rewriteSetVariables e env vars).snd).snd,
        p.1.startsWith "%" = true := by
      exact ihes h1 _ _ rfl
    injection h with hx hy
    exact by simpa only [hy] using h2

/-- The collection of a sweep keeps the names of the set variables. -/
theorem collectVars_sound : ∀ (vars : List (String × String)) (firingEnv : Env)
    (collected : List (String × List Value)),
    (∀ p ∈ vars, p.1.startsWith "%" = true) →
    (∀ p ∈ collected, p.1.startsWith "%" = true) →
    ∀ p ∈ collectVars vars firingEnv collected, p.1.startsWith "%" = true := by
  intro vars
  induction vars with
  | nil => intro firingEnv collected hv hc p hp; exact hc p hp
  | cons v vars ih =>
      rcases v with ⟨setVar, freshVar⟩
      intro firingEnv collected hv hc p hp
      have hvars : ∀ q ∈ vars, q.1.startsWith "%" = true := by
        intro q hq
        exact hv q (List.mem_cons_of_mem (setVar, freshVar) hq)
      simp only [collectVars] at hp
      cases hl : firingEnv.lookup freshVar with
      | none =>
          simp only [hl] at hp
          exact ih firingEnv collected hvars hc p hp
      | some value =>
          cases hf : collected.find? (fun q => q.1 == setVar) with
          | none =>
              simp only [hl, hf] at hp
              have hc1 : ∀ q ∈ collected ++ [(setVar, [value])], q.1.startsWith "%" = true := by
                intro q hq
                rcases List.mem_append.mp hq with hq | hq
                · exact hc q hq
                · simp only [List.mem_singleton] at hq
                  subst hq
                  exact hv (setVar, freshVar) (by simp)
              exact ih firingEnv (collected ++ [(setVar, [value])]) hvars hc1 p hp
          | some x =>
              rcases x with ⟨sv, items⟩
              simp only [hl, hf] at hp
              have hc1 : ∀ q ∈ collected.map
                  (fun q => if q.1 == sv then (sv, addToSet items value) else q),
                  q.1.startsWith "%" = true := by
                intro q hq
                rw [List.mem_map] at hq
                obtain ⟨q', hq', hqq⟩ := hq
                by_cases hc' : (q'.1 == sv) = true
                · have hsv : q'.1 = sv := of_decide_eq_true hc'
                  have hsv' : sv.startsWith "%" = true := by
                    rw [← hsv]
                    exact hc q' hq'
                  rw [ite_eq_left hc'] at hqq
                  subst hqq
                  exact hsv'
                · rw [ite_eq_right hc'] at hqq
                  subst hqq
                  exact hc q' hq'
              exact ih firingEnv _ hvars hc1 p hp

/-- A list of clauses that touches no internal transition has no clause that
touches one. -/
theorem clauses_any_false (clauses : List Clause)
    (h : clauses.any clauseTouchesInternal = false) :
    ∀ c ∈ clauses, clauseTouchesInternal c = false := by
  intro c hc
  have h2 := List.any_eq_false.mp h c hc
  cases hb : clauseTouchesInternal c with
  | false => rfl
  | true => simp [hb] at h2

/-- The firings of a sweep bind sound environments: the matching of a pattern
binds nothing but variables. -/
theorem firings_sound (m : Automaton) (rewritten : Expr) (env : Env) (hs : Env.Sound env) :
    ∀ f ∈ m.transitions.filterMap
        (fun t => match matchTerm rewritten (subject t) env with
          | some firingEnv => some (firingEnv, subject t)
          | none => none),
      Env.Sound f.1 := by
  intro f hf
  rw [List.mem_filterMap] at hf
  obtain ⟨t, ht, hff⟩ := hf
  cases hm : matchTerm rewritten (subject t) env with
  | none => simp [hm] at hff
  | some firingEnv =>
      simp [hm] at hff
      have hf' : f = (firingEnv, subject t) := hff.symm
      subst hf'
      exact matchTerm_sound rewritten (subject t) env firingEnv hs hm

/-- The environment of a sweep is sound: the set variables it binds are set
variables. -/
theorem sweep_env_sound (env : Env) (collected : List (String × List Value))
    (hs : Env.Sound env) (hc : ∀ p ∈ collected, p.1.startsWith "%" = true) :
    Env.Sound (env.merge (Env.ofBindings (collected.map fun p => (p.1, Value.set p.2)))) := by
  apply Env.merge_sound env (Env.ofBindings _)
  · exact hs
  · apply Env.ofBindings_sound
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    subst hpq
    exact Or.inr (hc q hq)

/-! ## The induction -/

/-- The four properties hold at every budget. -/
theorem rewriting_preserves_internal (b : Budget) : ∀ fuel : Nat,
    ClausesProp fuel b ∧ ClauseProp fuel b ∧ SweepProp fuel b ∧ FiringsProp fuel b := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih
  have hclauses : ClausesProp fuel b := by
    intro clauses subject env m st r hs hc h
    cases fuel with
    | zero =>
        simp only [applyClauses] at h
        exact absurd h (by simp)
    | succ n =>
        cases clauses with
        | nil =>
            simp only [applyClauses] at h
            have hr : r = ⟨env, m, []⟩ := Option.some.inj h.symm
            rw [hr]
            exact ⟨hs, rfl⟩
        | cons c clauses =>
            simp only [applyClauses] at h
            cases h1 : applyClause n c subject env m st b with
            | none =>
                simp only [h1] at h
                cases h
            | some r1 =>
                cases h2 : applyClauses n clauses subject r1.env r1.automaton st b with
                | none =>
                    simp only [h1, h2] at h
                    cases h
                | some r2 =>
                    simp only [h1, h2] at h
                    have hr : r = ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩ :=
                      Option.some.inj h.symm
                    rw [hr]
                    have hcl : clauseTouchesInternal c = false := hc c (by simp)
                    have hcc : ∀ c' ∈ clauses, clauseTouchesInternal c' = false := by
                      intro c' hc'
                      exact hc c' (by simp [hc'])
                    have h1' := (ih n (by omega)).2.1 c subject env m st r1 hs hcl h1
                    have h2' := (ih n (by omega)).1 clauses subject r1.env r1.automaton st r2
                      h1'.1 hcc h2
                    exact ⟨h2'.1, h2'.2.trans h1'.2⟩
  have hclause : ClauseProp fuel b := by
    intro clause subject env m st r hs hcl h
    cases fuel with
    | zero =>
        simp only [applyClause] at h
        exact absurd h (by simp)
    | succ n =>
        cases clause with
        | mk left right =>
            cases right with
            | wildcard =>
                simp only [applyClause] at h
                have ha : mayBeInternalKeyValue left = false := by
                  simpa [clauseTouchesInternal] using hcl
                exact applyRemoval_preserves left subject env m st r hs ha b h
            | rhs expr =>
                simp only [applyClause] at h
                have ha : mayBeInternalKeyValue expr = false := by
                  simpa [clauseTouchesInternal] using hcl
                exact applyInsertion_preserves expr left subject env m st r hs ha b h
            | block clauses =>
                simp only [applyClause] at h
                have hcc : ∀ c' ∈ clauses, clauseTouchesInternal c' = false := by
                  have hh : clauses.any clauseTouchesInternal = false := by
                    simpa [clauseTouchesInternal] using hcl
                  exact clauses_any_false clauses hh
                cases h1 : matchTerm left subject env with
                | none =>
                    simp only [h1] at h
                    have hr : r = ⟨env, m, []⟩ := Option.some.inj h.symm
                    rw [hr]
                    exact ⟨hs, rfl⟩
                | some env2 =>
                    have hs2 : Env.Sound env2 :=
                      matchTerm_sound left subject env env2 hs h1
                    cases h2 : applyClauses n clauses subject env2 m st b with
                    | none =>
                        simp only [h1, h2] at h
                        cases h
                    | some r2 =>
                        simp only [h1, h2] at h
                        have hr : r = ⟨r2.env, r2.automaton, r2.trace⟩ := Option.some.inj h.symm
                        rw [hr]
                        have h2' := (ih n (by omega)).1 clauses subject env2 m st r2 hs2 hcc h2
                        exact h2'
            | sweep clauses =>
                simp only [applyClause] at h
                have hcc : ∀ c' ∈ clauses, clauseTouchesInternal c' = false := by
                  have hh : clauses.any clauseTouchesInternal = false := by
                    simpa [clauseTouchesInternal] using hcl
                  exact clauses_any_false clauses hh
                exact (ih n (by omega)).2.2.1 left clauses env m st r hs hcc h
  have hsweep : SweepProp fuel b := by
    intro pattern clauses env m st r hs hcl h
    cases fuel with
    | zero =>
        simp only [applySweep] at h
        exact absurd h (by simp)
    | succ n =>
        let firings : List (Env × Value) := List.filterMap
              (fun t => match matchTerm (rewriteSetVariables pattern env []).fst (subject t) env with
                | some firingEnv => some (firingEnv, subject t)
                | none => none)
              m.transitions
        let vars : List (String × String) := (rewriteSetVariables pattern env []).snd
        let collected0 : List (String × List Value) :=
          List.map (fun p => (p.fst, ([] : List Value))) vars
        have h' : (match sweepFirings n pattern firings vars clauses env m st collected0 b with
              | none => none
              | some (collected, m1, tr) =>
                some ⟨env.merge (Env.ofBindings (List.map (fun p => (p.fst, Value.set p.snd)) collected)),
                  m1, tr⟩)
            = some r := h
        have hvars : ∀ p ∈ vars, p.1.startsWith "%" = true := by
          exact rewriteSetVariables_sound pattern env [] (by simp) _ _ rfl
        have hcollected0 : ∀ p ∈ collected0, p.1.startsWith "%" = true := by
          intro p hp
          rw [List.mem_map] at hp
          obtain ⟨q, hq, hpq⟩ := hp
          subst hpq
          exact hvars q hq
        have hfir : ∀ f ∈ firings, Env.Sound f.1 :=
          firings_sound m (rewriteSetVariables pattern env []).fst env hs
        cases h1 : sweepFirings n pattern firings vars clauses env m st collected0 b with
        | none =>
            simp only [h1] at h'
            cases h'
        | some res =>
            simp only [h1] at h'
            have hr : r = ⟨env.merge (Env.ofBindings (res.1.map fun p => (p.1, Value.set p.2))),
                res.2.1, res.2.2⟩ := Option.some.inj h'.symm
            rw [hr]
            have hrec := (ih n (by omega)).2.2.2 pattern firings vars clauses env m st collected0
              res hs hcl hvars hcollected0 hfir h1
            have henv : Env.Sound (env.merge (Env.ofBindings (res.1.map fun p => (p.1, Value.set p.2)))) :=
              sweep_env_sound env res.1 hs hrec.1
            exact ⟨henv, hrec.2⟩
  have hfirings : FiringsProp fuel b := by
    intro pattern firings vars clauses env m st collected r hs hcl hvars hcollected hfirings h
    cases fuel with
    | zero =>
        simp only [sweepFirings] at h
        exact absurd h (by simp)
    | succ n =>
        cases firings with
        | nil =>
            simp only [sweepFirings] at h
            have hr : r = (collected, m, []) := Option.some.inj h.symm
            rw [hr]
            exact ⟨hcollected, rfl⟩
        | cons f firings =>
            rcases f with ⟨firingEnv, term⟩
            simp only [sweepFirings] at h
            have hcollected1 : ∀ p ∈ collectVars vars firingEnv collected,
                p.1.startsWith "%" = true :=
              collectVars_sound vars firingEnv collected hvars hcollected
            have hscope : Env.Sound
                ((env.merge (Env.ofBindings
                  ((collectVars vars firingEnv collected).map fun p => (p.1, Value.set p.2)))).merge firingEnv) := by
              apply Env.merge_sound
              · exact sweep_env_sound env (collectVars vars firingEnv collected) hs hcollected1
              · exact hfirings (firingEnv, term) (by simp)
            cases h1 : applyClauses n clauses term
                ((env.merge (Env.ofBindings
                  ((collectVars vars firingEnv collected).map fun p => (p.1, Value.set p.2)))).merge firingEnv)
                m st b with
            | none => simp [h1] at h
            | some r1 =>
                cases h2 : sweepFirings n pattern firings vars clauses env r1.automaton st
                    (collectVars vars firingEnv collected) b with
                | none => simp [h1, h2] at h
                | some r2 =>
                    simp only [h1, h2] at h
                    have hr : r = (r2.1, r2.2.1, [traceSweep pattern term] ++ r1.trace ++ r2.2.2) :=
                      Option.some.inj h.symm
                    rw [hr]
                    have hfirings' : ∀ g ∈ firings, Env.Sound g.1 := by
                      intro g hg
                      exact hfirings g (List.mem_cons_of_mem (firingEnv, term) hg)
                    have hrec := (ih n (by omega)).2.2.2 pattern firings vars clauses env
                      r1.automaton st (collectVars vars firingEnv collected) r2
                      hs hcl hvars hcollected1 hfirings' h2
                    have h1' := (ih n (by omega)).1 clauses term
                        ((env.merge (Env.ofBindings
                          ((collectVars vars firingEnv collected).map fun p => (p.1, Value.set p.2)))).merge firingEnv)
                        m st r1 hscope hcl h1
                    exact ⟨hrec.1, hrec.2.trans h1'.2⟩
  exact ⟨hclauses, hclause, hsweep, hfirings⟩

/-! ## The theorems -/

@[expose] public section

/-- The rules of a program that touch no internal transition. -/
def RulesSound (rules : List Rule) : Prop :=
  ∀ r ∈ rules, ∀ c ∈ r.clauses, clauseTouchesInternal c = false

/-- A list whose predicate is never true has the predicate false. -/
theorem any_false_of_not_true {α : Type} (p : α → Bool) (l : List α)
    (h : ¬(l.any p = true)) : l.any p = false := by
  cases hb : l.any p with
  | false => rfl
  | true => simp [hb] at h

/--
When the analysis of the rules rules the internal marker out, no rule of them
touches an internal transition.
-/
theorem rulesSound_of_analysis (rules : List Rule)
    (h : mayRewriteInternalTransition rules = false) : RulesSound rules := by
  intro r hr c hc
  have h2 : r.clauses.any clauseTouchesInternal = false :=
    any_false_of_not_true _ _ (List.any_eq_false.mp h r hr)
  have h3 := List.any_eq_false.mp h2 c hc
  cases hb : clauseTouchesInternal c with
  | false => rfl
  | true => simp [hb] at h3

/--
The application of a list of clauses keeps the internal transitions of the
automaton, when no clause of the list touches them.
-/
theorem applyClauses_preserves (fuel : Nat) (clauses : List Clause) (subject : Value)
    (env : Env) (m : Automaton) (st : String) (r : ClauseResult)
    (hs : Env.Sound env)
    (hc : ∀ c ∈ clauses, clauseTouchesInternal c = false)
    (b : Budget)
    (h : applyClauses fuel clauses subject env m st b = some r) :
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m :=
  (rewriting_preserves_internal b fuel).1 clauses subject env m st r hs hc h

/--
The firing of a rule keeps the internal transitions of the automaton, when no
clause of the rule touches them.
-/
theorem tryFireRule_preserves (rule : Rule) (subject : Value) (st : String) (m : Automaton)
    (r : ClauseResult)
    (hc : ∀ c ∈ rule.clauses, clauseTouchesInternal c = false)
    (b : Budget)
    (h : tryFireRule rule subject st m b = some r) :
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m := by
  simp only [tryFireRule] at h
  by_cases h1 : (!typeCompatibleImpl rule.pattern subject) = true
  · rw [ite_eq_left h1] at h
    cases h
  · rw [ite_eq_right h1] at h
    cases h2 : matchTerm rule.pattern subject Env.nil with
    | none =>
        simp only [h2] at h
        cases h
    | some env =>
        have hsenv : Env.Sound env :=
          matchTerm_sound rule.pattern subject Env.nil env Env.sound_nil h2
        cases h3 : guardHolds rule.guard env st m b with
        | none =>
            simp only [h2, h3] at h
            cases h
        | some g =>
            rcases g with ⟨gb, tr⟩
            cases gb with
            | false =>
                simp only [h2, h3] at h
                cases h
            | true =>
                simp only [h2, h3] at h
                cases h4 : applyClauses b.rewriteFuel rule.clauses subject env m st b with
                | none =>
                    simp only [h4] at h
                    cases h
                | some r1 =>
                    simp only [h4] at h
                    have hr : r = ⟨r1.env, r1.automaton,
                        tr ++ r1.trace ++ [traceRuleFired rule.pattern]⟩ := Option.some.inj h.symm
                    rw [hr]
                    exact applyClauses_preserves b.rewriteFuel rule.clauses subject env m st r1
                      hsenv hc b h4

/--
The firing of the first rule that matches keeps the internal transitions of
the automaton, when no rule touches them.
-/
theorem fireOnce_preserves (b : Budget) : ∀ (rules : List Rule) (subject : Value) (st : String)
    (m : Automaton) (r : ClauseResult),
    RulesSound rules →
    fireOnce rules subject st m b = some r →
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m := by
  intro rules
  induction rules with
  | nil => intro subject st m r hs h; simp [fireOnce] at h
  | cons rule rules ih =>
      intro subject st m r hs h
      simp only [fireOnce] at h
      cases h1 : tryFireRule rule subject st m b with
      | none =>
          simp only [h1] at h
          exact ih subject st m r (fun r' hr' c hc' => hs r' (List.mem_cons_of_mem rule hr') c hc') h
      | some r1 =>
          simp only [h1] at h
          have hr : r = r1 := Option.some.inj h.symm
          rw [hr]
          exact tryFireRule_preserves rule subject st m r1
            (fun c hc' => hs rule (by simp) c hc') b h1

/--
The firing of every rule that matches keeps the internal transitions of the
automaton, when no rule touches them.
-/
theorem fireAll_preserves (b : Budget) : ∀ (rules : List Rule) (subject : Value) (st : String)
    (m : Automaton) (res : List Env × Automaton × Trace),
    RulesSound rules →
    fireAll rules subject st m b = some res →
    internalTransitions res.2.1 = internalTransitions m := by
  intro rules
  induction rules with
  | nil => intro subject st m res hs h; simp [fireAll] at h
  | cons rule rules ih =>
      intro subject st m res hs h
      simp only [fireAll] at h
      cases h1 : tryFireRule rule subject st m b with
      | none =>
          simp only [h1] at h
          exact ih subject st m res (fun r' hr' c hc' => hs r' (List.mem_cons_of_mem rule hr') c hc') h
      | some r1 =>
          simp only [h1] at h
          have hrule := tryFireRule_preserves rule subject st m r1
            (fun c hc' => hs rule (by simp) c hc') b h1
          cases h2 : fireAll rules subject st r1.automaton b with
          | none =>
              simp only [h2] at h
              have hr : res = ([r1.env], r1.automaton, r1.trace) := Option.some.inj h.symm
              rw [hr]
              exact hrule.2
          | some res2 =>
              simp only [h2] at h
              have hr : res = (r1.env :: res2.1, res2.2.1, r1.trace ++ res2.2.2) :=
                Option.some.inj h.symm
              rw [hr]
              have hrec := ih subject st r1.automaton res2
                (fun r' hr' c hc' => hs r' (List.mem_cons_of_mem rule hr') c hc') h2
              exact hrec.trans hrule.2

/--
The repetition of the rules keeps the internal transitions of the automaton,
when no rule touches them.
-/
theorem repeatFire_preserves (b : Budget) : ∀ (limit : Nat) (rules : List Rule) (subject : Value) (st : String)
    (m : Automaton) (res : Automaton × Trace),
    RulesSound rules →
    repeatFire limit rules subject st m b = some res →
    internalTransitions res.1 = internalTransitions m := by
  intro limit
  induction limit with
  | zero => intro rules subject st m res hs h; simp [repeatFire] at h
  | succ n ih =>
      intro rules subject st m res hs h
      simp only [repeatFire] at h
      cases h1 : fireOnce rules subject st m b with
      | none =>
          simp only [h1] at h
          cases h
      | some r1 =>
          simp only [h1] at h
          have hone := fireOnce_preserves b rules subject st m r1 hs h1
          cases h2 : repeatFire n rules subject st r1.automaton b with
          | none =>
              simp only [h2] at h
              have hr : res = (r1.automaton, r1.trace) := Option.some.inj h.symm
              rw [hr]
              exact hone.2
          | some res2 =>
              simp only [h2] at h
              have hr : res = (res2.1, r1.trace ++ res2.2) := Option.some.inj h.symm
              rw [hr]
              have hrec := ih rules subject st r1.automaton res2 hs h2
              exact hrec.trans hone.2

/--
The rewrite step keeps the internal transitions of the automaton, when no rule
of the strategy touches them.
-/
theorem rewriteStep_preserves (kind : StrategyKind) (limit : Nat) (rules : List Rule)
    (subject : Value) (st : String) (m : Automaton) (res : StepResult)
    (hs : RulesSound rules)
    (b : Budget)
    (h : rewriteStep kind limit rules subject st m b = res) :
    internalTransitions res.automaton = internalTransitions m := by
  simp only [rewriteStep] at h
  cases kind with
  | first =>
      cases h1 : fireOnce rules subject st m b with
      | none =>
          simp only [h1] at h
          have hr : res = ⟨m, false, false, []⟩ := h.symm
          rw [hr]
      | some r1 =>
          simp only [h1] at h
          have hr : res = ⟨r1.automaton, true, true, r1.trace⟩ := h.symm
          rw [hr]
          exact (fireOnce_preserves b rules subject st m r1 hs h1).2
  | all =>
      cases h1 : fireAll rules subject st m b with
      | none =>
          simp only [h1] at h
          have hr : res = ⟨m, false, false, []⟩ := h.symm
          rw [hr]
      | some res1 =>
          simp only [h1] at h
          have hr : res = ⟨res1.2.1, true, true, res1.2.2⟩ := h.symm
          rw [hr]
          exact fireAll_preserves b rules subject st m res1 hs h1
  | «repeat» =>
      cases h1 : repeatFire limit rules subject st m b with
      | none =>
          simp only [h1] at h
          have hr : res = ⟨m, false, true, []⟩ := h.symm
          rw [hr]
      | some res1 =>
          simp only [h1] at h
          have hr : res = ⟨res1.1, true, true, res1.2⟩ := h.symm
          rw [hr]
          exact repeatFire_preserves b limit rules subject st m res1 hs h1

end

end Quiver
