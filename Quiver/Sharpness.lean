/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Match
public import Quiver.Eval
public import Quiver.EvalMono
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.RewriteMono
public import Quiver.Recognize
public import Quiver.Unbounded

public import Mathlib.Data.Nat.Init

/-!
# The thresholds of the termination are necessary

The definition of the termination of the unbounded computation, `Terminates`,
asks for two thresholds: one for the fuel of the evaluation and one for the
fuel of the rewriting.  The thresholds are a condition on the program, and not
on the machine it encodes, and this module shows that they cannot be dropped:
there is a program whose run terminates with every budget whose fuels are
above the thresholds, and whose run does *not* terminate with any budget whose
fuel of the rewriting is below its threshold — whatever the number of
transitions the run is allowed to follow.

The program of the witness has one state, with an internal transition that
leaves the state for itself, and one rule, which removes that transition.  The
closure of the state follows the internal transition, and it ends only when
the rule has removed it.  The rule removes the transition through a clause,
and the application of a clause spends one unit of the fuel of the rewriting,
so the rule needs a fuel of two: the number of the clauses of the rule, plus
one.  With a smaller fuel the rule does not fire, the internal transition
stays, and the closure of the state never ends.

The module gives the program, the two halves of the statement — the run
terminates above the threshold, and never terminates below it — and the
theorem that the thresholds of `Terminates` are necessary.
-/

namespace Quiver

@[expose] public section

/-! ## The program of the witness -/

/--
The automaton of the witness: a single state, which is accepting, with an
internal transition that leaves the state for itself.
-/
def sharpAutomaton : Automaton :=
  .mk "q0" ["q0"] ["q0"] [.mk "q0" .internal "q0" (.int 0)] 0

/-- The internal transition of the automaton of the witness. -/
def sharpTransition : Transition := .mk "q0" .internal "q0" (.int 0)

/-- The automaton of the witness after the rule has removed the internal
transition. -/
def sharpRemoved : Automaton := .mk "q0" ["q0"] ["q0"] [] 0

/-- The left-hand side of the clause of the rule: it denotes the internal
transition of the state `q0`, and so the clause removes it. -/
def sharpLeft : Expr := .pair (.pair (.sym "q0") .epsilon) .wildcard

/-- The clause of the rule of the witness: it removes the internal transition
of the state `q0`. -/
def sharpClause : Clause := .mk sharpLeft .wildcard

/-- The pattern of the rule of the witness: it matches any transition. -/
def sharpPattern : Expr := .pair .wildcard .wildcard

/-- The rule of the witness: it matches any transition, and its clause
removes the internal transition of the state `q0`. -/
def sharpRule : Rule :=
  { pattern := sharpPattern, guard := none, clauses := [sharpClause] }

/-- The strategy of the witness: it holds the rule of the witness, and it
fires the first rule that matches. -/
def sharpStrategy : Option Strategy :=
  some { label := "default", kind := .first, maxIterations := defaultMaxIterations,
         rules := [sharpRule] }

/-- The budget of the witness: the fuel of the evaluation is the fuel the
removal needs, and the fuel of the rewriting is the fuel the application of
the clause of the rule needs. -/
def sharpBudget : Budget := { evalFuel := 3, rewriteFuel := 2, maxSteps := 2 }

/-! ## The facts about the program of the witness -/

/-- The internal transition of the automaton of the witness is the one the
closure of the state follows. -/
theorem sharp_lookup : lookup sharpAutomaton "q0" .internal = some sharpTransition := rfl

/-- The automaton of the witness has no internal transition once the rule has
fired. -/
theorem sharp_lookupRemoved : lookup sharpRemoved "q0" .internal = none := rfl

/-- The pattern of the rule of the witness matches the subject of the internal
transition. -/
theorem sharp_match : matchTerm sharpPattern (subject sharpTransition) Env.nil = some Env.nil := rfl

/-- The pattern of the rule of the witness is type-compatible with the subject
of the internal transition. -/
theorem sharp_typeCompatible :
    typeCompatibleImpl sharpPattern (subject sharpTransition) = true := rfl

/-- The name of the state of the witness is not a variable. -/
theorem sharp_startsWith_dollar : "q0".startsWith "$" = false := by native_decide

/-- The name of the state of the witness is not a set variable. -/
theorem sharp_startsWith_percent : "q0".startsWith "%" = false := by native_decide

/-- The left-hand side of the clause of the rule matches the subject of the
internal transition. -/
theorem sharp_clauseMatch :
    matchTerm sharpLeft (subject sharpTransition) Env.nil = some Env.nil := by
  simp [sharpLeft, sharpTransition, subject, Value.symbolOf, matchTerm, matchSym,
    matchLiteralSymbol, matchEpsilon, sharp_startsWith_dollar,
    sharp_startsWith_percent]

/-- The value of the left-hand side of the clause of the rule: the key of the
internal transition, followed by the wildcard. -/
def sharpKey : Value :=
  .pair (.pair (.symbol (.symbol "q0")) (.symbol .internal)) (.symbol (.symbol "_"))

/-- The evaluation of the left-hand side of the clause of the rule needs three
units of fuel, and it gives the key of the internal transition. -/
theorem sharp_eval : evalExpr 3 sharpLeft Env.nil "q0" sharpAutomaton
    = some (sharpKey, sharpAutomaton, []) := rfl

/-- The removal of the internal transition leaves the automaton of the witness
without transitions. -/
theorem sharp_remove : removeTransition sharpAutomaton ⟨"q0", [.internal]⟩ = sharpRemoved := rfl

/-- The result of the application of the clause of the rule of the witness. -/
def sharpResult : ClauseResult :=
  ⟨Env.nil, sharpRemoved, [traceRemove "q0" [.internal]]⟩

/-- The application of the clause of the rule of the witness succeeds with the
fuel of the rewriting the application needs, which is the number of the
clauses of the rule, plus one. -/
theorem sharp_apply : applyClauses 2 [sharpClause] (subject sharpTransition) Env.nil sharpAutomaton
    "q0" sharpBudget = some sharpResult := by
  simp only [applyClauses, applyClause, applyRemoval, eval, sharpClause, sharpBudget,
    sharp_clauseMatch]
  rw [sharp_eval]
  simp only [sharpKey, transitionKey, transitionKeyOfKey, transitionKeyOfSrc,
    symbolLabels, Label.text, sharp_remove, Option.map_some, traceRemove, sharpResult,
    List.nil_append, List.append_nil]

/-! ## The rule does not fire when the fuel of the rewriting is too small -/

/--
The application of a non-empty list of clauses fails when the fuel of the
rewriting is one unit or less: the application spends one unit of the fuel per
clause, and the last clause of the list needs one unit more.
-/
theorem applyClauses_none_of_rewriteFuel_le_one {clauses : List Clause} {subject : Value}
    {env : Env} {m : Automaton} {st : String} {b : Budget}
    (h : b.rewriteFuel ≤ 1) (hc : clauses ≠ []) :
    applyClauses b.rewriteFuel clauses subject env m st b = none := by
  have hcases : b.rewriteFuel = 0 ∨ b.rewriteFuel = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]
    rfl
  · rw [h1]
    cases clauses with
    | nil => exact absurd rfl hc
    | cons c cs => rfl

/--
A rule whose clauses are not empty does not fire when the fuel of the
rewriting is too small: the application of its clauses fails, and so the rule
does not fire.
-/
theorem tryFireRule_none_of_rewriteFuel_le_one {pattern : Expr} {guard : Option Expr}
    {clauses : List Clause} {subject : Value} {st : String} {m : Automaton} {b : Budget}
    (h : b.rewriteFuel ≤ 1) (hc : clauses ≠ []) :
    tryFireRule ⟨pattern, guard, clauses⟩ subject st m b = none := by
  simp only [tryFireRule]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl
      · rw [applyClauses_none_of_rewriteFuel_le_one h hc]

/--
The rule of the witness does not fire when the fuel of the rewriting is too
small.
-/
theorem sharp_noFire (b : Budget) (h : b.rewriteFuel ≤ 1) :
    tryFireRule sharpRule (subject sharpTransition) "q0" sharpAutomaton b = none :=
  tryFireRule_none_of_rewriteFuel_le_one h (by simp)

/--
The step of the witness on its internal transition leaves the automaton
unchanged when the fuel of the rewriting is too small: the rule does not fire,
and the internal transition stays.
-/
theorem sharp_step_unchanged (b : Budget) (h : b.rewriteFuel ≤ 1) :
    (step "q0" .internal sharpAutomaton sharpStrategy b).nextState = some "q0" ∧
    (step "q0" .internal sharpAutomaton sharpStrategy b).automaton = sharpAutomaton := by
  have hrule : tryFireRule sharpRule (subject sharpTransition) "q0" sharpAutomaton b = none :=
    sharp_noFire b h
  constructor
  · simp only [step, sharpStrategy, sharp_lookup, rewriteStep, fireOnce]
    simp only [hrule]
    simp [sharpTransition]
  · simp only [step, sharpStrategy, sharp_lookup, rewriteStep, fireOnce]
    simp only [hrule]

/--
The closure of the state of the witness never ends when the fuel of the
rewriting is too small: the internal transition stays, and the closure follows
it for ever.
-/
theorem sharp_close_none (b : Budget) (h : b.rewriteFuel ≤ 1) :
    ∀ (fuel : Nat), closeInternally fuel "q0" sharpAutomaton sharpStrategy b = none := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ n ih =>
    have hstep := sharp_step_unchanged b h
    simp only [closeInternally, sharp_lookup, hstep.1, hstep.2, ih]

/--
The run of the witness does not terminate when the fuel of the rewriting is
too small, whatever the number of transitions the run is allowed to follow.
-/
theorem sharp_recognizeAux_none (b : Budget) (h : b.rewriteFuel ≤ 1) (F : Nat) :
    recognizeAux F [] "q0" sharpAutomaton sharpStrategy (b.withMaxSteps F) = none := by
  cases F with
  | zero => rfl
  | succ n =>
    have hclose : closeInternally (n+1) "q0" sharpAutomaton sharpStrategy (b.withMaxSteps (n+1))
        = none := sharp_close_none (b.withMaxSteps (n+1)) h (n+1)
    simp only [recognizeAux]
    simp only [hclose]

/--
The run of the witness does not terminate when the fuel of the rewriting is
too small, whatever the number of transitions the run is allowed to follow.
-/
theorem sharp_acceptedResult_none (b : Budget) (h : b.rewriteFuel ≤ 1) (F : Nat) :
    acceptedResult [] sharpAutomaton sharpStrategy (b.withMaxSteps F) = none := by
  have hrec := sharp_recognizeAux_none b h F
  show (recognizeAux F [] "q0" sharpAutomaton sharpStrategy (b.withMaxSteps F)).map Prod.fst = none
  rw [hrec]
  rfl

/-! ## The rule fires when the fuels are large enough -/

/--
The evaluation of the left-hand side of the clause of the rule succeeds with
every fuel of the evaluation above the fuel it needs, and it gives the same
value.
-/
theorem sharp_eval_mono (b : Budget) (h : 3 ≤ b.evalFuel) :
    evalExpr b.evalFuel sharpLeft Env.nil "q0" sharpAutomaton
      = some (sharpKey, sharpAutomaton, []) :=
  evalExpr_mono 3 b.evalFuel h sharpLeft Env.nil "q0" sharpAutomaton
    (sharpKey, sharpAutomaton, []) sharp_eval

/--
The application of the clause of the rule succeeds with every fuel of the
rewriting above the fuel it needs, and it gives the same result.
-/
theorem sharp_apply_mono (b : Budget) (he : 3 ≤ b.evalFuel) (hr : 2 ≤ b.rewriteFuel) :
    applyClauses b.rewriteFuel [sharpClause] (subject sharpTransition) Env.nil sharpAutomaton "q0" b
      = some sharpResult := by
  have h2 : applyClauses 2 [sharpClause] (subject sharpTransition) Env.nil sharpAutomaton "q0" b
      = some sharpResult := by
    simp only [applyClauses, applyClause, applyRemoval, eval, sharpClause, sharp_clauseMatch]
    rw [sharp_eval_mono b he]
    simp only [sharpKey, transitionKey, transitionKeyOfKey, transitionKeyOfSrc,
      symbolLabels, Label.text, sharp_remove, Option.map_some, traceRemove, sharpResult,
      List.nil_append, List.append_nil]
  exact applyClauses_mono 2 b.rewriteFuel hr [sharpClause] (subject sharpTransition) Env.nil
    sharpAutomaton "q0" b sharpResult h2

/--
The step of the witness on its internal transition removes the internal
transition when the fuels of the run are large enough.
-/
theorem sharp_step_removed (b : Budget) (he : 3 ≤ b.evalFuel) (hr : 2 ≤ b.rewriteFuel) :
    (step "q0" .internal sharpAutomaton sharpStrategy b).nextState = some "q0" ∧
    (step "q0" .internal sharpAutomaton sharpStrategy b).automaton = sharpRemoved := by
  have happly := sharp_apply_mono b he hr
  have hrule : tryFireRule sharpRule (subject sharpTransition) "q0" sharpAutomaton b
      = some ⟨Env.nil, sharpRemoved,
          [traceRemove "q0" [.internal]] ++ [traceRuleFired sharpPattern]⟩ := by
    simp only [tryFireRule, sharp_typeCompatible, sharp_match, guardHolds, happly,
      Bool.not_true, sharpResult, sharpRule]
    simp
  constructor
  · simp only [step, sharpStrategy, sharp_lookup, rewriteStep, fireOnce, hrule,
      sharp_lookupRemoved, ite_self]
    simp [sharpTransition]
  · simp only [step, sharpStrategy, sharp_lookup, rewriteStep, fireOnce, hrule,
      sharp_lookupRemoved, ite_self]

/--
The run of the witness terminates when the fuels of the run are large enough:
the rule removes the internal transition, the closure of the state ends, and
the run accepts the empty word.
-/
theorem sharp_acceptedResult (b : Budget) (he : 3 ≤ b.evalFuel) (hr : 2 ≤ b.rewriteFuel) :
    acceptedResult [] sharpAutomaton sharpStrategy (b.withMaxSteps 2) = some true := by
  have he' : 3 ≤ (b.withMaxSteps 2).evalFuel := by simp [Budget.withMaxSteps]; omega
  have hr' : 2 ≤ (b.withMaxSteps 2).rewriteFuel := by simp [Budget.withMaxSteps]; omega
  have hstep := sharp_step_removed (b.withMaxSteps 2) he' hr'
  have hclose : closeInternally 2 "q0" sharpAutomaton sharpStrategy (b.withMaxSteps 2)
      = some (1, "q0", sharpRemoved,
          (step "q0" .internal sharpAutomaton sharpStrategy (b.withMaxSteps 2)).trace ++ []) := by
    simp only [closeInternally, sharp_lookup, hstep.1, hstep.2, closeInternally,
      sharp_lookupRemoved, List.append_nil, Nat.reduceAdd]
  have hloop : recognizeLoop 1 [] "q0" sharpRemoved sharpStrategy (b.withMaxSteps 2)
      = some (true, []) := rfl
  show (recognizeAux 2 [] "q0" sharpAutomaton sharpStrategy (b.withMaxSteps 2)).map Prod.fst
      = some true
  simp only [recognizeAux, Nat.reduceAdd, hclose]
  simp only [hloop]
  rfl

/-! ## The thresholds of the termination are necessary -/

/--
The thresholds of the definition of `Terminates` are necessary.

There is a program whose run terminates with every budget whose fuels are
above the thresholds of the program, and whose run does not terminate with
any budget whose fuel of the rewriting is below the threshold of the program:
the definition of `Terminates` cannot drop its thresholds, and say that the
run terminates with every budget.
-/
theorem Terminates_needs_thresholds :
    ∃ (input : List String) (m : Automaton) (s : Option Strategy),
      Terminates input m s ∧
      ¬ (∀ (b : Budget), ∃ (F : Nat) (r : Bool),
          acceptedResult input m s (b.withMaxSteps F) = some r) := by
  refine ⟨[], sharpAutomaton, sharpStrategy, ?_, ?_⟩
  · refine ⟨3, 2, ?_⟩
    intro b he hr
    exact ⟨2, true, sharp_acceptedResult b he hr⟩
  · intro h
    obtain ⟨F, r, hF⟩ := h { evalFuel := 3, rewriteFuel := 1, maxSteps := 0 }
    have hnone : acceptedResult [] sharpAutomaton sharpStrategy
        (Budget.withMaxSteps { evalFuel := 3, rewriteFuel := 1, maxSteps := 0 } F) = none :=
      sharp_acceptedResult_none { evalFuel := 3, rewriteFuel := 1, maxSteps := 0 } (by decide) F
    rw [hnone] at hF
    cases hF

end

end Quiver
