/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Match
public import Quiver.Rewrite

/-!
# The type-safe discipline

This module formalizes Theorem "the type-safe discipline" of the paper, and
the two remarks that follow it.

The theorem says:

> Let $\pi$ be the pattern of a rule and $t$ the subject of a step.  If the
> head type of $\pi$ is neither $\mathit{Any}$ nor the head type of $t$, the
> rule does not fire at that step.

The proof of the paper is that the head type of a pattern is determined by
its root form, and that a pattern rooted at a symbol matches a symbol and
nothing else, and likewise for the other root forms.  The Lean proof follows
the same line: `matchTerm_none_of_headType_ne` shows that the matching of a
pattern against a subject of a different head type fails, and `typeSafe`
concludes that the rule does not fire.

The empty environment matters, and the paper says why: "the environment of a
rule is empty when the rule is consulted, so a set variable of a rule is
unbound and matches a set".  A set variable that is *bound* matches the
elements of the set it is bound to, whatever their type, so the theorem is
about the empty environment — which is the environment the rules are consulted
with.

The module also proves the two remarks of the paper:

* the check the interpreter performs is redundant (`typeCompatible_eq`): the
  runtime type tags of the interpreter and the head types of the paper
  agree;
* the grouping of the rules by head type is an optimization only
  (`firable_is_kept` and `discarded_does_not_fire`): a rule that fires is
  always kept by the index, and a rule the index discards would not have
  fired anyway.
-/

namespace Quiver

@[expose] public section

/-! ## A small tool for the `decide` propositions -/

/--
Two equivalent propositions have the same `decide` value.

The lemma is the bridge between the Boolean style of the reference
implementation, which compares values with `==`, and the propositional style
of the proofs.
-/
theorem decide_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  cases hp : decide p with
  | false =>
      have hp' : ¬p := of_decide_eq_false hp
      cases hq : decide q with
      | false => rfl
      | true =>
          have hq' : q := of_decide_eq_true hq
          exact absurd (h.mpr hq') hp'
  | true =>
      have hp' : p := of_decide_eq_true hp
      cases hq : decide q with
      | false =>
          have hq' : ¬q := of_decide_eq_false hq
          exact absurd (h.mp hp') hq'
      | true => rfl

/--
The head type of a subject differs from the head type of a pattern, so it
differs from the head type the pattern is known to have.
-/
theorem subjectHeadType_ne_of (p : Expr) (t : Value) (h : HeadType)
    (hp : patternHeadType p = h)
    (h2 : patternHeadType p ≠ valueHeadType t) : valueHeadType t ≠ h := by
  intro he
  apply h2
  rw [hp, he]

/-! ## The matching fails when the head types differ -/

/--
A set variable that is not bound matches a set, and nothing else.

The subject is not a set, so the matching fails.
-/
theorem matchSetVariable_nil_none (name : String) (t : Value)
    (h : valueHeadType t ≠ .set) : matchSetVariable name t Env.nil = none := by
  cases t with
  | set items => simp [valueHeadType] at h
  | symbol l => rfl
  | int n => rfl
  | bool b => rfl
  | pair a b => rfl
  | seq items => rfl
  | func p b e => rfl
  | automaton m => rfl

/--
A literal symbol matches a symbol, and nothing else.

The subject is not a symbol, so the matching fails.
-/
theorem matchLiteralSymbol_none (name : String) (t : Value)
    (h : valueHeadType t ≠ .symbol) : matchLiteralSymbol name t Env.nil = none := by
  cases t with
  | symbol l => simp [valueHeadType] at h
  | int n => rfl
  | bool b => rfl
  | pair a b => rfl
  | seq items => rfl
  | func p b e => rfl
  | automaton m => rfl
  | set items => rfl

/--
The reserved word `epsilon` matches the internal marker, and nothing else.

The subject is not a symbol, so the matching fails.
-/
theorem matchEpsilon_none (t : Value)
    (h : valueHeadType t ≠ .symbol) : matchEpsilon t Env.nil = none := by
  cases t with
  | symbol l => simp [valueHeadType] at h
  | int n => rfl
  | bool b => rfl
  | pair a b => rfl
  | seq items => rfl
  | func p b e => rfl
  | automaton m => rfl
  | set items => rfl

/--
An integer literal matches an integer, and nothing else.

The subject is not an integer, so the matching fails.
-/
theorem matchInt_none (n : Int) (t : Value)
    (h : valueHeadType t ≠ .int) : matchInt n t Env.nil = none := by
  cases t with
  | symbol l => rfl
  | int m => simp [valueHeadType] at h
  | bool b => rfl
  | pair a b => rfl
  | seq items => rfl
  | func p b e => rfl
  | automaton m => rfl
  | set items => rfl

/--
A boolean literal matches a boolean, and nothing else.

The subject is not a boolean, so the matching fails.
-/
theorem matchBool_none (b : Bool) (t : Value)
    (h : valueHeadType t ≠ .bool) : matchBool b t Env.nil = none := by
  cases t with
  | symbol l => rfl
  | int n => rfl
  | bool c => simp [valueHeadType] at h
  | pair a b => rfl
  | seq items => rfl
  | func p b e => rfl
  | automaton m => rfl
  | set items => rfl

/--
**The core of the type-safe discipline.**

The matching of a pattern whose head type is neither `Any` nor the head type
of the subject fails.

The proof is the proof of the paper: the head type of a pattern is
determined by its root form, and the root form decides what the pattern
matches.  The induction on the pattern is structural: the only case that
needs it is the binding, whose head type is the head type of the term it
binds.
-/
theorem matchTerm_none_of_headType_ne (p : Expr) (t : Value) :
    patternHeadType p ≠ .any →
    patternHeadType p ≠ valueHeadType t →
      matchTerm p t Env.nil = none := by
  induction p using Expr.rec (motive_2 := fun _ => True) with
  | sym name =>
      intro h1 h2
      by_cases hc : name == "_" || name.startsWith "$"
      · -- the wildcard and the variables have the head type `Any`
        simp [patternHeadType, hc] at h1
      · have hc1 : name ≠ "_" := by
          intro he
          apply hc
          simp [he]
        have hc2 : ¬ name.startsWith "$" := by
          intro he
          apply hc
          simp [he]
        by_cases hd : name.startsWith "%"
        · -- a set variable matches a set, and nothing else
          have hh : patternHeadType (.sym name) = .set := by
            simp [patternHeadType, hc, hd]
          have hstep : matchTerm (.sym name) t Env.nil = matchSetVariable name t Env.nil := by
            simp [matchTerm, matchSym, hc1, hc2, hd]
          rw [hstep]
          exact matchSetVariable_nil_none name t (subjectHeadType_ne_of (.sym name) t .set hh h2)
        · -- a literal symbol matches a symbol, and nothing else
          have hh : patternHeadType (.sym name) = .symbol := by
            simp [patternHeadType, hc, hd]
          have hstep : matchTerm (.sym name) t Env.nil = matchLiteralSymbol name t Env.nil := by
            simp [matchTerm, matchSym, hc1, hc2, hd]
          rw [hstep]
          exact matchLiteralSymbol_none name t (subjectHeadType_ne_of (.sym name) t .symbol hh h2)
  | epsilon =>
      intro h1 h2
      exact matchEpsilon_none t (subjectHeadType_ne_of .epsilon t .symbol rfl h2)
  | pair l r ihl ihr =>
      intro h1 h2
      cases t with
      | pair a b => simp [patternHeadType, valueHeadType] at h2
      | symbol l => rfl
      | int n => rfl
      | bool b => rfl
      | seq items => rfl
      | func p b e => rfl
      | automaton m => rfl
      | set items => rfl
  | seq items ih =>
      intro h1 h2
      cases t with
      | seq vs => simp [patternHeadType, valueHeadType] at h2
      | symbol l => rfl
      | int n => rfl
      | bool b => rfl
      | pair a b => rfl
      | func p b e => rfl
      | automaton m => rfl
      | set items => rfl
  | arrow l r ihl ihr =>
      intro h1 h2
      cases t with
      | pair a b => simp [patternHeadType, valueHeadType] at h2
      | symbol l => rfl
      | int n => rfl
      | bool b => rfl
      | seq items => rfl
      | func p b e => rfl
      | automaton m => rfl
      | set items => rfl
  | plus l r ihl ihr =>
      intro _ _
      rfl
  | minus l r ihl ihr =>
      intro _ _
      rfl
  | int n =>
      intro h1 h2
      cases t with
      | int m => simp [patternHeadType, valueHeadType] at h2
      | symbol l => rfl
      | bool b => rfl
      | pair a b => rfl
      | seq items => rfl
      | func p b e => rfl
      | automaton m => rfl
      | set items => rfl
  | bind name e iha =>
      intro h1 h2
      have h1' : patternHeadType e ≠ .any := by simpa [patternHeadType] using h1
      have h2' : patternHeadType e ≠ valueHeadType t := by simpa [patternHeadType] using h2
      have h := iha h1' h2'
      simp [matchTerm, h]
  | wildcard =>
      intro h1 h2
      simp [patternHeadType] at h1
  | bool b =>
      intro h1 h2
      cases t with
      | bool c => simp [patternHeadType, valueHeadType] at h2
      | symbol l => rfl
      | int n => rfl
      | pair a b => rfl
      | seq items => rfl
      | func p b e => rfl
      | automaton m => rfl
      | set items => rfl
  | lam params body ihbody =>
      intro _ _
      rfl
  | app fn arg ihfn iharg =>
      intro _ _
      rfl
  | emit e ihe =>
      intro h1 h2
      simp [patternHeadType] at h1
  | stateRef =>
      intro h1 h2
      simp [patternHeadType] at h1
  | transitionsFrom s ihs =>
      intro h1 h2
      simp [patternHeadType] at h1
  | targetsFrom s ihs =>
      intro h1 h2
      simp [patternHeadType] at h1
  | symbolsFrom s ihs =>
      intro h1 h2
      simp [patternHeadType] at h1
  | isEmpty e ihe =>
      intro h1 h2
      simp [patternHeadType] at h1
  | size e ihe =>
      intro h1 h2
      simp [patternHeadType] at h1
  | setOf e ihe =>
      intro h1 h2
      simp [patternHeadType] at h1
  | union l r ihl ihr =>
      intro h1 h2
      simp [patternHeadType] at h1
  | intersection l r ihl ihr =>
      intro h1 h2
      simp [patternHeadType] at h1
  | difference l r ihl ihr =>
      intro h1 h2
      simp [patternHeadType] at h1
  | contains s e ihs ihe =>
      intro h1 h2
      simp [patternHeadType] at h1
  | cloneAutomaton =>
      intro h1 h2
      simp [patternHeadType] at h1
  | freshState =>
      intro h1 h2
      simp [patternHeadType] at h1
  | nil => trivial
  | cons h t ihH ihT => trivial

/-! ## The runtime tags and the head types -/

/--
The runtime type tag of a value is its head type.
-/
theorem valueType_toHeadType (v : Value) : (valueType v).toHeadType = valueHeadType v := by
  cases v <;> rfl

/-- The head type of a runtime type tag determines the tag. -/
theorem toHeadType_injective (a b : VType) (h : a.toHeadType = b.toHeadType) : a = b := by
  cases a <;> cases b <;> simp_all [VType.toHeadType]

/--
A pattern matches a subject of any type exactly when its head type is `Any`.
-/
theorem patternType_none_iff (p : Expr) :
    patternType p = none ↔ patternHeadType p = .any := by
  induction p using Expr.rec (motive_2 := fun _ => True) with
  | sym name =>
      by_cases hc : name == "_" || name.startsWith "$"
      · simp [patternType, patternHeadType, hc]
      · by_cases hd : name.startsWith "%"
        · simp [patternType, patternHeadType, hc, hd]
        · simp [patternType, patternHeadType, hc, hd]
  | epsilon => simp [patternType, patternHeadType]
  | pair l r ihl ihr => simp [patternType, patternHeadType]
  | seq items ih => simp [patternType, patternHeadType]
  | arrow l r ihl ihr => simp [patternType, patternHeadType]
  | plus l r ihl ihr => simp [patternType, patternHeadType]
  | minus l r ihl ihr => simp [patternType, patternHeadType]
  | int n => simp [patternType, patternHeadType]
  | bind name e iha => simp [patternType, patternHeadType, iha]
  | wildcard => simp [patternType, patternHeadType]
  | bool b => simp [patternType, patternHeadType]
  | lam params body ihbody => simp [patternType, patternHeadType]
  | app fn arg ihfn iharg => simp [patternType, patternHeadType]
  | emit e ihe => simp [patternType, patternHeadType]
  | stateRef => simp [patternType, patternHeadType]
  | transitionsFrom s ihs => simp [patternType, patternHeadType]
  | targetsFrom s ihs => simp [patternType, patternHeadType]
  | symbolsFrom s ihs => simp [patternType, patternHeadType]
  | isEmpty e ihe => simp [patternType, patternHeadType]
  | size e ihe => simp [patternType, patternHeadType]
  | setOf e ihe => simp [patternType, patternHeadType]
  | union l r ihl ihr => simp [patternType, patternHeadType]
  | intersection l r ihl ihr => simp [patternType, patternHeadType]
  | difference l r ihl ihr => simp [patternType, patternHeadType]
  | contains s e ihs ihe => simp [patternType, patternHeadType]
  | cloneAutomaton => simp [patternType, patternHeadType]
  | freshState => simp [patternType, patternHeadType]
  | nil => trivial
  | cons h t ihH ihT => trivial

/--
The runtime type tag of a pattern is the head type of the pattern.
-/
theorem patternType_some_head (p : Expr) (tp : VType) (h : patternType p = some tp) :
    tp.toHeadType = patternHeadType p := by
  induction p using Expr.rec (motive_2 := fun _ => True) with
  | sym name =>
      by_cases hc : name == "_" || name.startsWith "$"
      · -- the pattern matches a subject of any type: it has no runtime tag
        simp [patternType, hc] at h
      · by_cases hd : name.startsWith "%"
        · have hh : patternType (.sym name) = some .set := by simp [patternType, hc, hd]
          have htp : tp = .set := (Option.some.inj (hh.symm.trans h)).symm
          rw [htp]
          simp [VType.toHeadType, patternHeadType, hc, hd]
        · have hh : patternType (.sym name) = some .symbol := by simp [patternType, hc, hd]
          have htp : tp = .symbol := (Option.some.inj (hh.symm.trans h)).symm
          rw [htp]
          simp [VType.toHeadType, patternHeadType, hc, hd]
  | epsilon =>
      have hh : patternType (.epsilon) = some .symbol := by simp [patternType]
      have htp : tp = .symbol := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | pair l r ihl ihr =>
      have hh : patternType (.pair l r) = some .pair := by simp [patternType]
      have htp : tp = .pair := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | seq items ih =>
      have hh : patternType (.seq items) = some .seq := by simp [patternType]
      have htp : tp = .seq := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | arrow l r ihl ihr =>
      have hh : patternType (.arrow l r) = some .pair := by simp [patternType]
      have htp : tp = .pair := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | plus l r ihl ihr =>
      have hh : patternType (.plus l r) = some .int := by simp [patternType]
      have htp : tp = .int := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | minus l r ihl ihr =>
      have hh : patternType (.minus l r) = some .int := by simp [patternType]
      have htp : tp = .int := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | int n =>
      have hh : patternType (.int n) = some .int := by simp [patternType]
      have htp : tp = .int := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | bind name e iha =>
      exact iha h
  | wildcard =>
      simp [patternType] at h
  | bool b =>
      have hh : patternType (.bool b) = some .bool := by simp [patternType]
      have htp : tp = .bool := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | lam params body ihbody =>
      have hh : patternType (.lam params body) = some .func := by simp [patternType]
      have htp : tp = .func := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | app fn arg ihfn iharg =>
      have hh : patternType (.app fn arg) = some .func := by simp [patternType]
      have htp : tp = .func := (Option.some.inj (hh.symm.trans h)).symm
      rw [htp]
      simp [VType.toHeadType, patternHeadType]
  | emit e ihe =>
      simp [patternType] at h
  | stateRef =>
      simp [patternType] at h
  | transitionsFrom s ihs =>
      simp [patternType] at h
  | targetsFrom s ihs =>
      simp [patternType] at h
  | symbolsFrom s ihs =>
      simp [patternType] at h
  | isEmpty e ihe =>
      simp [patternType] at h
  | size e ihe =>
      simp [patternType] at h
  | setOf e ihe =>
      simp [patternType] at h
  | union l r ihl ihr =>
      simp [patternType] at h
  | intersection l r ihl ihr =>
      simp [patternType] at h
  | difference l r ihl ihr =>
      simp [patternType] at h
  | contains s e ihs ihe =>
      simp [patternType] at h
  | cloneAutomaton =>
      simp [patternType] at h
  | freshState =>
      simp [patternType] at h
  | nil => trivial
  | cons h t ihH ihT => trivial

/-! ## The check of the interpreter is redundant -/

/--
The type check the interpreter performs is the type compatibility of the
paper.

The interpreter groups the rules by the *runtime* type tag of their pattern
and consults only the group of the subject's runtime type tag; the paper
groups them by the *head* type.  The two notions agree on every pattern and
every value, so the check of the interpreter is exactly the compatibility of
the paper, and the theorem of the paper makes it redundant.
-/
theorem typeCompatible_eq (p : Expr) (t : Value) :
    typeCompatibleImpl p t = typeCompatible p t := by
  cases hp : patternType p with
  | none =>
      have h1 : patternHeadType p = .any := (patternType_none_iff p).mp hp
      have hL : typeCompatibleImpl p t = true := by simp [typeCompatibleImpl, hp]
      have hR : typeCompatible p t = true := by simp [typeCompatible, h1]
      rw [hL, hR]
  | some tp =>
      have h2 : tp.toHeadType = patternHeadType p := patternType_some_head p tp hp
      have h2' : patternHeadType p = tp.toHeadType := h2.symm
      have h3 : patternHeadType p ≠ .any := by
        intro ha
        have hn : patternType p = none := (patternType_none_iff p).mpr ha
        rw [hp] at hn
        contradiction
      have h3' : tp.toHeadType ≠ .any := by
        intro ha
        apply h3
        rw [h2', ha]
      have h4 : (tp = valueType t) ↔ (tp.toHeadType = (valueType t).toHeadType) := by
        constructor
        · intro hh
          rw [hh]
        · intro hh
          exact toHeadType_injective _ _ hh
      have hL : typeCompatibleImpl p t = decide (tp = valueType t) := by
        simp [typeCompatibleImpl, hp]
      have hR : typeCompatible p t = decide (tp.toHeadType = (valueType t).toHeadType) := by
        simp [typeCompatible, h2', h3', (valueType_toHeadType t).symm]
      rw [hL, hR]
      exact decide_eq_of_iff h4

/--
The type check of the interpreter holds exactly when the head types agree.
-/
theorem typeCompatibleImpl_eq_true_iff (p : Expr) (t : Value) :
    typeCompatibleImpl p t = true ↔
      patternHeadType p = .any ∨ patternHeadType p = valueHeadType t := by
  rw [typeCompatible_eq]
  simp only [typeCompatible]
  rw [decide_eq_true_eq]

/-! ## The type-safe discipline -/

/--
**Theorem "the type-safe discipline".**

Let `rule` be a rule and `subject` the subject of a step.  If the head type
of the pattern of the rule is neither `Any` nor the head type of the subject,
the rule does not fire at that step.
-/
theorem typeSafe (rule : Rule) (subject : Value) (st : String) (m : Automaton)
    (h1 : patternHeadType rule.pattern ≠ .any)
    (h2 : patternHeadType rule.pattern ≠ valueHeadType subject) :
    tryFireRule rule subject st m = none := by
  have hcomp : typeCompatibleImpl rule.pattern subject = false := by
    cases hb : typeCompatibleImpl rule.pattern subject with
    | false => rfl
    | true =>
        have h3 : ¬ (patternHeadType rule.pattern = .any ∨
                     patternHeadType rule.pattern = valueHeadType subject) := by
          simp [h1, h2]
        have h4 := (typeCompatibleImpl_eq_true_iff rule.pattern subject).mp hb
        exact False.elim (absurd h4 h3)
  simp [tryFireRule, hcomp]

/--
The matching of the pattern of a rule against the subject of a step fails
when the head types differ, which is the statement the proof of the paper
makes.
-/
theorem typeSafe_match (rule : Rule) (subject : Value)
    (h1 : patternHeadType rule.pattern ≠ .any)
    (h2 : patternHeadType rule.pattern ≠ valueHeadType subject) :
    matchTerm rule.pattern subject Env.nil = none :=
  matchTerm_none_of_headType_ne rule.pattern subject h1 h2

/-! ## The grouping of the rules is an optimization only -/

/--
No pattern has the head type `Automaton`: the automaton is the value of
`clone-automaton()`, and a pattern that calls a primitive never matches.
-/
theorem patternHeadType_ne_automaton (p : Expr) : patternHeadType p ≠ .automaton := by
  have h : ∀ (q : Expr), decide (patternHeadType q = .automaton) = false := by
    intro q
    induction q using Expr.rec (motive_2 := fun _ => True) with
    | sym name =>
        by_cases hc : name == "_" || name.startsWith "$"
        · simp [patternHeadType, hc]
        · by_cases hd : name.startsWith "%"
          · simp [patternHeadType, hc, hd]
          · simp [patternHeadType, hc, hd]
    | bind name e iha => exact iha
    | nil => trivial
    | cons h t ihH ihT => trivial
    | _ => simp [patternHeadType]
  intro hh
  have hx := h p
  simp [hh] at hx

/--
A pattern and a subject of the same head type have the same head key.

The head key is the head type, with the automaton folded into the functions;
no pattern has the head type of an automaton, so the folding changes nothing
on the pattern side.
-/
theorem headKey_eq_of_headType_eq (p : Expr) (t : Value)
    (h : patternHeadType p = valueHeadType t) :
    patternHeadKey p = subjectHeadKey t := by
  simp only [patternHeadKey, subjectHeadKey]
  rw [h]

/--
A rule that fires on a subject is kept by the rule index.

This is the statement that the grouping of the rules is an optimization: the
index consults the rules of the bucket of the subject, and every rule that
fires belongs to that bucket.
-/
theorem firable_is_kept (r : Rule) (subject : Value) (st : String) (m : Automaton)
    (h : tryFireRule r subject st m ≠ none) :
    patternHeadKey r.pattern = subjectHeadKey subject
      ∨ patternHeadKey r.pattern = .any := by
  have hcomp : typeCompatibleImpl r.pattern subject = true := by
    cases hb : typeCompatibleImpl r.pattern subject with
    | true => rfl
    | false =>
        have hx : tryFireRule r subject st m = none := by simp [tryFireRule, hb]
        exact False.elim (absurd hx h)
  have hh := (typeCompatibleImpl_eq_true_iff r.pattern subject).mp hcomp
  rcases hh with hh | hh
  · right
    simp [patternHeadKey, hh]
  · left
    exact headKey_eq_of_headType_eq r.pattern subject hh

/--
A rule the index discards would not have fired anyway.

The index discards the rules whose pattern has a head key that differs from
the head key of the subject; such a rule has a head type that differs from
the head type of the subject, and therefore does not fire.
-/
theorem discarded_does_not_fire (r : Rule) (subject : Value) (st : String) (m : Automaton)
    (h1 : patternHeadKey r.pattern ≠ subjectHeadKey subject)
    (h2 : patternHeadKey r.pattern ≠ .any) :
    tryFireRule r subject st m = none := by
  by_cases h3 : patternHeadType r.pattern = .any
  · -- a pattern of head type `Any` is kept by the index; nothing to show
    have hx : patternHeadKey r.pattern = .any := by simp [patternHeadKey, h3]
    exact absurd hx h2
  · have h4 : patternHeadType r.pattern ≠ valueHeadType subject := by
      intro hh
      exact h1 (headKey_eq_of_headType_eq r.pattern subject hh)
    exact typeSafe r subject st m h3 h4

end

end Quiver
