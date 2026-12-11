/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Budget
public import Quiver.Eval
public import Quiver.Match
public import Quiver.Render

public import Mathlib.Data.Nat.Init

/-!
# The rewriting semantics of Quiver

This module gives the clauses of Definition "a clause", the sweep of the
section "The sweep" of the language reference, the firing of a rule, and the
rewrite step, the rewrite relation and the trajectory of the paper's Section
"The rewriting semantics".

The interpreter of the reference implementation mutates the automaton in
place; the Lean model returns a new automaton instead, which is the same thing
under the immutable representation of Lean.

## The budget of a clause application

The application of the clauses is not structurally recursive: the body of a
sweep is applied once per matching transition, and it may itself contain a
sweep.  The application therefore carries a budget, which every clause and
every firing consumes one unit of.  The budget is large enough for every
program of the distribution.

The budget of the application is the fuel of the rewriting of the record
`Budget` of the module `Quiver/Budget.lean`, and the budget of the evaluation
of the terms of the clauses is the fuel of the evaluation of the same record.
The two budgets are spent by different parts of the application, and so they
are two fields of the record.

## The trace

The rewriting semantics returns the trace of the application as well as the
automaton that results from it, so that the traces of the reference
implementation can be reproduced.  The lines of the trace are the ones of the
reference implementation, and they are built by `Quiver.Render`.
-/

namespace Quiver

@[expose] public section

/--
The outcome of the application of a set of clauses: the environment, the
automaton, and the trace of the application.
-/
structure ClauseResult where
  /-- The environment after the application. -/
  env : Env
  /-- The automaton after the application. -/
  automaton : Automaton
  /-- The trace of the application, in order. -/
  trace : Trace

/--
The outcome of a rewrite step: the automaton that results, whether a rule
fired, and the trace of the step.
-/
structure StepResult where
  /-- The automaton after the step. -/
  automaton : Automaton
  /-- Whether a rule fired. -/
  fired : Bool
  /--
  Whether the target state of the transition is resolved again, after the
  clauses have run.

  The `first` and `all` strategies resolve the target again when a rule
  fired; the `repeat` strategy always resolves it again.
  -/
  reresolve : Bool
  /-- The trace of the step, in order. -/
  trace : Trace

/-! ## The sweep -/

/--
The fresh variable that stands for a set variable in a sweep.

The name carries a character an identifier may not contain, so it cannot
clash with a variable of the program.
-/
def freshVariable (name : String) (index : Nat) : String :=
  "$" ++ (name.drop 1) ++ "#" ++ toString index

/--
The fresh variable that stands for a set variable, and the list of the fresh
variables so far.

A set variable that is already met keeps the fresh variable it was given.
-/
def freshFor (name : String) (vars : List (String × String)) : String × List (String × String) :=
  match vars.find? (fun p => p.1 == name) with
  | some (_, fresh) => (fresh, vars)
  | none => (freshVariable name vars.length, (name, freshVariable name vars.length) :: vars)

mutual

/--
Rewrites the set variables of a sweep pattern, so that the sweep collects
the values they match instead of binding them.

A set variable that is already bound is left alone: it matches the elements
of the set it is bound to, as any other bound set variable does.

The third argument carries the fresh variables that stand for the set
variables, in the order they were met.
-/
def rewriteSetVariables : Expr → Env → List (String × String) → Expr × List (String × String)
  | .sym name, env, vars =>
      if name.startsWith "%" && (env.lookup name).isNone then
        let r := freshFor name vars
        (.sym r.1, r.2)
      else
        (.sym name, vars)
  | .bind varName e, env, vars =>
      let r := rewriteSetVariables e env vars
      if varName.startsWith "%" && (env.lookup varName).isNone then
        let r2 := freshFor varName r.2
        (.bind r2.1 r.1, r2.2)
      else
        (.bind varName r.1, r.2)
  | .pair l r, env, vars =>
      let r1 := rewriteSetVariables l env vars
      let r2 := rewriteSetVariables r env r1.2
      (.pair r1.1 r2.1, r2.2)
  | .seq items, env, vars =>
      let r := rewriteSeqVars items env vars
      (.seq r.1, r.2)
  | .arrow l r, env, vars =>
      let r1 := rewriteSetVariables l env vars
      let r2 := rewriteSetVariables r env r1.2
      (.arrow r1.1 r2.1, r2.2)
  | e, _, vars => (e, vars)

/-- Rewrites the set variables of the items of a sequence pattern. -/
def rewriteSeqVars : List Expr → Env → List (String × String) → List Expr × List (String × String)
  | [], _, vars => ([], vars)
  | e :: es, env, vars =>
      let r := rewriteSetVariables e env vars
      let r2 := rewriteSeqVars es env r.2
      (r.1 :: r2.1, r2.2)

end

/--
Adds the values the fresh variables of a sweep match to the collection.

The collection is a set: the values keep the order they were added in, and
there are no repetitions.
-/
def collectVars : List (String × String) → Env → List (String × List Value) → List (String × List Value)
  | [], _, collected => collected
  | (setVar, freshVar) :: vars, firingEnv, collected =>
      let collected1 := match firingEnv.lookup freshVar with
        | some value =>
            match collected.find? (fun p => p.1 == setVar) with
            | some (sv, items) =>
                collected.map fun p => if p.1 == sv then (sv, addToSet items value) else p
            | none => collected ++ [(setVar, [value])]
        | none => collected
      collectVars vars firingEnv collected1

/-! ## The elementary actions -/

/--
The removal action of a clause: it removes the transitions denoted by the
key of the left-hand side.

The budget is the budget of the run: the evaluation of the left-hand side
spends its fuel of evaluation.
-/
def applyRemoval : Expr → Value → Env → Automaton → String → optParam Budget defaultBudget →
    Option ClauseResult
  | left, subject, env, m, st, b =>
      match matchTerm left subject env with
      | none => none
      | some currentEnv =>
          match eval left currentEnv st m b with
          | none => none
          | some (v, m1, tr) =>
              match transitionKey v with
              | none => some ⟨currentEnv, m1, tr⟩
              | some key =>
                  some ⟨currentEnv, removeTransition m1 key,
                    tr ++ [traceRemove key.source key.labels]⟩

/--
The insertion action of a clause: it inserts the transitions denoted by
the right-hand side.

The budget is the budget of the run: the evaluation of the right-hand side
spends its fuel of evaluation.
-/
def applyInsertion : Expr → Expr → Value → Env → Automaton → String → optParam Budget defaultBudget →
    Option ClauseResult
  | expr, left, subject, env, m, st, b =>
      match matchTerm left subject env with
      | none => none
      | some currentEnv =>
          match eval expr currentEnv st m b with
          | none => none
          | some (v, m1, tr) =>
              let ts := transitionsOf v
              let lines := ts.map fun t => traceInsert t.source t.label t.target t.value
              some ⟨currentEnv, insertTransitions m1 ts, tr ++ lines⟩

/-! ## The clauses -/

mutual

/--
Executes a list of clauses against a subject, threading an environment and
growing the automaton as the clauses insert and remove transitions.

The first argument is the budget of the application, and the last one is the
budget of the run: the clauses spend the first, and the evaluation of their
terms spends the fuel of evaluation of the last.
-/
def applyClauses : Nat → List Clause → Value → Env → Automaton → String →
    optParam Budget defaultBudget → Option ClauseResult
  | 0, _, _, _, _, _, _ => none
  | _+1, [], _, env, m, _, _ => some ⟨env, m, []⟩
  | n+1, clause :: clauses, subject, env, m, st, b =>
      match applyClause n clause subject env m st b with
      | none => none
      | some r1 =>
          match applyClauses n clauses subject r1.env r1.automaton st b with
          | none => none
          | some r2 => some ⟨r2.env, r2.automaton, r1.trace ++ r2.trace⟩

/--
Executes one clause: refines the environment by matching its left pattern,
then performs its right-hand side action against the automaton.

A clause whose left pattern does not match the subject is skipped, and the
environment is left untouched: this is the discipline of term rewriting,
where a rule body is a sequence of guarded equations.

A sweep is the exception: its left pattern is matched against the
transitions of the automaton, not against the subject of the rule, and its
body runs once per matching transition.
-/
def applyClause : Nat → Clause → Value → Env → Automaton → String →
    optParam Budget defaultBudget → Option ClauseResult
  | 0, _, _, _, _, _, _ => none
  | n+1, .mk left right, subject, env, m, st, b =>
      match right with
      | .sweep clauses => applySweep n left clauses env m st b
      | .wildcard => applyRemoval left subject env m st b
      | .rhs expr => applyInsertion expr left subject env m st b
      | .block clauses =>
          match matchTerm left subject env with
          | none => some ⟨env, m, []⟩
          | some env2 =>
              match applyClauses n clauses subject env2 m st b with
              | none => none
              | some r => some ⟨r.env, r.automaton, r.trace⟩

/--
Runs a sweep: matches its pattern against every transition of the automaton
and runs the nested clauses once per matching transition.

The transitions that match are collected *before* the first firing, so the
sweep sees the automaton as it was when it started; the actions of the
firings, on the other hand, apply to the live automaton.  A transition that
an earlier firing removed is simply not there when a later firing looks for
it.

Each firing starts from the environment of the enclosing clause, extended
with the bindings of the sweep's pattern: the bindings of one firing do not
leak into the next.

A **set variable** of the pattern is the exception: it *collects* the values
it matches across the firings, and the collection is a set.  The pattern is
rewritten before it is matched, so that the set variable matches the value
at its position instead of a set.  Inside a firing, the set variable is
bound to the values collected so far; after the sweep, it is bound to the
whole collection, which the clauses that follow the sweep may use.
-/
def applySweep : Nat → Expr → List Clause → Env → Automaton → String →
    optParam Budget defaultBudget → Option ClauseResult
  | 0, _, _, _, _, _, _ => none
  | n+1, pattern, clauses, env, m, st, b =>
      let (rewritten, vars) := rewriteSetVariables pattern env []
      let firings := m.transitions.filterMap fun t =>
        match matchTerm rewritten (subject t) env with
        | some firingEnv => some (firingEnv, subject t)
        | none => none
      let collected0 := vars.map fun p => (p.1, ([] : List Value))
      match sweepFirings n pattern firings vars clauses env m st collected0 b with
      | none => none
      | some (collected, m1, tr) =>
          let bindings := collected.map fun p => (p.1, Value.set p.2)
          some ⟨env.merge (Env.ofBindings bindings), m1, tr⟩

/-- Runs the firings of a sweep, collecting the values of the set variables. -/
def sweepFirings : Nat → Expr → List (Env × Value) → List (String × String) → List Clause → Env → Automaton →
    String → List (String × List Value) → optParam Budget defaultBudget →
    Option (List (String × List Value) × Automaton × Trace)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | _+1, _, [], _, _, _, m, _, collected, _ => some (collected, m, [])
  | n+1, pattern, (firingEnv, term) :: firings, vars, clauses, env, m, st, collected, b =>
      let collected1 := collectVars vars firingEnv collected
      let firingScope :=
        (env.merge (Env.ofBindings (collected1.map fun p => (p.1, Value.set p.2)))).merge firingEnv
      match applyClauses n clauses term firingScope m st b with
      | none => none
      | some r =>
          match sweepFirings n pattern firings vars clauses env r.automaton st collected1 b with
          | none => none
          | some (collected2, m2, tr2) =>
              some (collected2, m2, [traceSweep pattern term] ++ r.trace ++ tr2)

end

/-! ## The firing of the rules -/

/--
The guard of a rule holds when the rule has no guard, or when the guard
evaluates to a true value.

The result is nothing when the evaluation of the guard failed.

The budget is the budget of the run: the evaluation of the guard spends its
fuel of evaluation.
-/
def guardHolds : Option Expr → Env → String → Automaton → optParam Budget defaultBudget →
    Option (Bool × Trace)
  | none, _, _, _, _ => some (true, [])
  | some guard, env, st, m, b =>
      match eval guard env st m b with
      | some (v, _, tr) => some (truthValue v, tr)
      | none => none

/--
Attempts to fire one rule against a subject: checks the pattern's type,
matches it, evaluates the guard, and applies the clauses on success.

The pattern of a rule is matched with an *empty* environment, which is what
makes the type-safe discipline of Theorem `Quiver.TypeSafe.typeSafe` hold.

The trace of the firing ends with the line that names the rule that fired.

The budget is the budget of the run: the application of the clauses spends
its fuel of rewriting, and the evaluation of the guard spends its fuel of
evaluation.
-/
def tryFireRule : Rule → Value → String → Automaton → optParam Budget defaultBudget →
    Option ClauseResult
  | .mk pattern guard clauses, subject, st, m, b =>
      if !typeCompatibleImpl pattern subject then none
      else
        match matchTerm pattern subject Env.nil with
        | none => none
        | some env =>
            match guardHolds guard env st m b with
            | none => none
            | some (false, _) => none
            | some (true, tr) =>
                match applyClauses b.rewriteFuel clauses subject env m st b with
                | none => none
                | some r => some ⟨r.env, r.automaton, tr ++ r.trace ++ [traceRuleFired pattern]⟩

/--
Fires the first rule of the list that matches the subject.

The rules are tried in source order, and the first one that matches fires
once.
-/
def fireOnce : List Rule → Value → String → Automaton → optParam Budget defaultBudget →
    Option ClauseResult
  | [], _, _, _, _ => none
  | rule :: rules, subject, st, m, b =>
      match tryFireRule rule subject st m b with
      | some result => some result
      | none => fireOnce rules subject st m b

/--
Fires every rule of the list that matches the subject, in order.

Each firing acts on the automaton the earlier firings left behind.
-/
def fireAll : List Rule → Value → String → Automaton → optParam Budget defaultBudget →
    Option (List Env × Automaton × Trace)
  | [], _, _, _, _ => none
  | rule :: rules, subject, st, m, b =>
      match tryFireRule rule subject st m b with
      | none => fireAll rules subject st m b
      | some r =>
          match fireAll rules subject st r.automaton b with
          | none => some ([r.env], r.automaton, r.trace)
          | some (envs, m1, tr) => some (r.env :: envs, m1, r.trace ++ tr)

/--
Re-applies the first matching rule until no rule matches or the iteration
limit is reached: a fixed-point / normal-form loop.

The subject of the repetitions is fixed: the rule is matched against the
same transition on every repetition, and every repetition sees the same
bindings.  The rule itself is chosen again on every repetition, so a guard
that consults the automaton may let another rule fire.

The result is nothing when no rule fired at all.
-/
def repeatFire : Nat → List Rule → Value → String → Automaton → optParam Budget defaultBudget →
    Option (Automaton × Trace)
  | 0, _, _, _, _, _ => none
  | n+1, rules, subject, st, m, b =>
      match fireOnce rules subject st m b with
      | none => none
      | some r =>
          match repeatFire n rules subject st r.automaton b with
          | none => some (r.automaton, r.trace)
          | some (m1, tr) => some (m1, r.trace ++ tr)

/--
The rewrite step of Definition "the rewrite step": the automaton that
results from the application, in the order the strategy prescribes, of the
clauses of the rules that fire against the subject.

When no rule fires, the automaton is itself.

The budget is the budget of the run: the rules spend its fuel of rewriting,
and the evaluation of their terms spends its fuel of evaluation.
-/
def rewriteStep : StrategyKind → Nat → List Rule → Value → String → Automaton →
    optParam Budget defaultBudget → StepResult
  | .first, _, rules, subject, st, m, b =>
      match fireOnce rules subject st m b with
      | none => ⟨m, false, false, []⟩
      | some r => ⟨r.automaton, true, true, r.trace⟩
  | .all, _, rules, subject, st, m, b =>
      match fireAll rules subject st m b with
      | none => ⟨m, false, false, []⟩
      | some (_, m1, tr) => ⟨m1, true, true, tr⟩
  | .repeat, limit, rules, subject, st, m, b =>
      match repeatFire limit rules subject st m b with
      | none => ⟨m, false, true, []⟩
      | some (m1, tr) => ⟨m1, true, true, tr⟩

/--
The rewrite step of a strategy at a transition of an automaton.
-/
def rewriteStepAt (s : Strategy) (m : Automaton) (t : Transition)
    (b : optParam Budget defaultBudget) : StepResult :=
  rewriteStep s.kind s.maxIterations s.rules (subject t) t.source m b

/-! ## The budget of the application of the clauses -/

/--
A flat clause is one whose action is a removal or an insertion: it applies
no clause of its own, and so the budget of the application is spent by it in
the one unit every clause spends.
-/
def FlatClause (c : Clause) : Prop :=
  match c with
  | .mk _ .wildcard => True
  | .mk _ (.rhs _) => True
  | .mk _ _ => False

/--
The application of a flat clause does not depend on the budget, as long as the
budget is not exhausted: the clause applies a removal or an insertion, and
neither of them spends the budget.
-/
theorem applyClause_flat (f f' : Nat) (hf : 0 < f) (hf' : 0 < f') (c : Clause)
    (hflat : FlatClause c) (subject : Value) (env : Env) (m : Automaton) (st : String)
    (b : optParam Budget defaultBudget) :
    applyClause f c subject env m st b = applyClause f' c subject env m st b := by
  cases f with
  | zero => omega
  | succ f =>
      cases f' with
      | zero => omega
      | succ f' =>
          cases c with
          | mk left right =>
              cases right with
              | wildcard => simp only [applyClause]
              | rhs expr => simp only [applyClause]
              | block clauses => simp [FlatClause] at hflat
              | sweep clauses => simp [FlatClause] at hflat

/--
The application of a list of flat clauses does not depend on the budget, as
long as the budget is enough for the clauses.

The budget bounds the application, and it does not change what the
application does: the clauses are applied in the same order, and they apply
the same actions.  This is what lets the theorems of the formalisation take
the budget of the run as a parameter, and compute the application of the
clauses with the default budget.
-/
theorem applyClauses_flat (f : Nat) :
    ∀ (clauses : List Clause) (subject : Value) {env : Env} {m : Automaton} (st : String)
      (b : optParam Budget defaultBudget),
      (∀ c ∈ clauses, FlatClause c) →
      clauses.length + 1 ≤ f →
      ∀ (f' : Nat), clauses.length + 1 ≤ f' →
        applyClauses f clauses subject env m st b
          = applyClauses f' clauses subject env m st b := by
  induction f using Nat.strong_induction_on with
  | ind f ih =>
      intro clauses subject env m st b hflat hf f' hf'
      cases f with
      | zero => omega
      | succ n =>
          cases clauses with
          | nil =>
              cases f' with
              | zero => omega
              | succ f' => simp only [applyClauses]
          | cons c cs =>
              cases f' with
              | zero => omega
              | succ f' =>
                  have hfc : FlatClause c := hflat c List.mem_cons_self
                  have hfcs : ∀ c' ∈ cs, FlatClause c' :=
                    fun c' hc' => hflat c' (List.mem_cons_of_mem c hc')
                  have hlen : (c :: cs).length = cs.length + 1 := by simp
                  have hn : cs.length + 1 ≤ n := by omega
                  have hf' : cs.length + 1 ≤ f' := by omega
                  simp only [applyClauses]
                  rw [applyClause_flat n f' (by omega) (by omega) c hfc subject env m st b]
                  simp only [ih n (by omega) cs subject st b hfcs hn f' hf']

/--
The rewrite relation of Definition "the rewrite relation": `m →s m'` when
`m'` is the rewrite step of the strategy `s` at some transition of `m`.
-/
def RewriteRel (s : Strategy) (m m' : Automaton) : Prop :=
  ∃ t ∈ m.transitions, m' = (rewriteStepAt s m t).automaton

/--
A trajectory of Definition "the trajectory of a run": a finite sequence of
automata, each one the rewrite step of the previous one.
-/
def IsTrajectory (s : Strategy) : List Automaton → Prop
  | [] => False
  | [_] => True
  | m :: m' :: rest => RewriteRel s m m' ∧ IsTrajectory s (m' :: rest)

/--
The trajectory of a run of the strategy `s` on the automaton `m`: the
automata the run goes through, up to the limit of steps.

The run rewrites the first transition of the automaton at every step, which
is enough to exhibit the behaviour of the rewriting semantics.
-/
def trajectory : Strategy → Nat → Automaton → List Automaton
  | _, 0, m => [m]
  | s, n+1, m =>
      match m.transitions with
      | [] => [m]
      | t :: _ =>
          let m' := (rewriteStepAt s m t).automaton
          m :: trajectory s n m'

end

end Quiver
