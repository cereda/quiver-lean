/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Guard
public import Quiver.Match
public import Quiver.Eval
public import Quiver.Rewrite
public import Quiver.Recognize
public import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-
# The soundness of the cycle guard

This module proves that the guard of `Quiver.Guard` is sound: a program whose
internal transitions contain a cycle that the rules cannot break never
accepts.

The proof has three parts.

* The **environment**.  The clauses of a rule run in an environment that binds
  only variables and set variables, and the matching of a pattern introduces
  no other name.  This is what lets the analysis of the rules treat a literal
  symbol as a symbol that is not the internal marker: the environment binds no
  literal name, and so a literal name denotes the symbol it is written with.

* The **analysis**.  When the analysis says that no rule may insert or remove
  an internal transition, no clause of the rules does: the value a clause
  evaluates denotes either no transition key at all, or a key whose labels are
  not the internal marker.  The internal transitions of the automaton are then
  invariant under the rewriting.

* The **cycle**.  When the internal transitions are invariant and they contain
  a cycle, the closure of a state of the cycle never ends: the run follows
  the cycle, for ever.  A program whose cycle is on the path of the start
  state never accepts, whatever the budget of the run is.
-/

namespace Quiver

@[expose] public section

/-! ## The environments -/

/--
True when the environment binds only variables and set variables: the names
that the matching of a pattern introduces, and the names that the collection
of a sweep introduces.
-/
def Env.Sound : Env → Prop
  | .nil => True
  | .cons name _ rest =>
      (name.startsWith "$" = true ∨ name.startsWith "%" = true) ∧ Env.Sound rest

/--
The recursion principle of the environment.

The environment is a member of a mutual inductive type, and the recursor of
the block carries the motives of the other members with it; this one is the
recursion principle of the environment alone.
-/
def Env.recEnv {motive : Env → Sort u} (nil : motive .nil)
    (cons : ∀ name value rest, motive rest → motive (.cons name value rest)) :
    ∀ env : Env, motive env
  | .nil => nil
  | .cons name value rest => cons name value rest (Env.recEnv nil cons rest)

/-- The empty environment binds nothing, and is sound. -/
theorem Env.sound_nil : Env.Sound .nil := by
  simp [Env.Sound]

/-- An environment that binds a variable or a set variable is sound. -/
theorem Env.sound_cons (h : name.startsWith "$" = true ∨ name.startsWith "%" = true)
    (hr : Env.Sound rest) : Env.Sound (.cons name value rest) := by
  exact ⟨h, hr⟩

/--
Binding a variable or a set variable keeps the environment sound.
-/
theorem Env.sound_insert (env : Env) (hs : Env.Sound env)
    (hn : name.startsWith "$" = true ∨ name.startsWith "%" = true) :
    Env.Sound (env.insert name value) := by
  refine Env.recEnv (motive := fun env => Env.Sound env →
      (name.startsWith "$" = true ∨ name.startsWith "%" = true) →
      Env.Sound (env.insert name value)) ?_ ?_ env hs hn
  · intro _ hn
    simp [Env.insert]
    exact Env.sound_cons (name := name) hn (by simp [Env.Sound])
  · intro name' value' rest ih hs hn
    by_cases he : name' == name
    · have he' : name' = name := of_decide_eq_true he
      simp [Env.insert, he']
      exact Env.sound_cons (name := name) hn hs.2
    · simp [Env.insert, he]
      exact Env.sound_cons (name := name') hs.1 (ih hs.2 hn)

/--
A sound environment binds no literal name: the name of a literal symbol is
not bound, and so the evaluation of the name gives the symbol it is written
with.
-/
theorem Env.lookup_sound_none (env : Env) (hs : Env.Sound env)
    (hn : name.startsWith "$" = false ∧ name.startsWith "%" = false) :
    env.lookup name = none := by
  refine Env.recEnv (motive := fun env => Env.Sound env →
      (name.startsWith "$" = false ∧ name.startsWith "%" = false) →
      env.lookup name = none) ?_ ?_ env hs hn
  · intro _ _
    rfl
  · intro name' value' rest ih hs hn
    simp only [Env.lookup]
    by_cases he : name' == name
    · have hn' : (name'.startsWith "$" = true ∨ name'.startsWith "%" = true) := hs.1
      have he' : name' = name := by
        exact of_decide_eq_true he
      rw [he'] at hn'
      simp [hn.1, hn.2] at hn'
    · simp [he, ih hs.2 hn]

/--
Merging two sound environments gives a sound environment: the bindings of the
second one win, and they are variables or set variables as well.
-/
theorem Env.merge_sound : ∀ (left right : Env), Env.Sound left → Env.Sound right →
    Env.Sound (left.merge right) := by
  intro left right hs hr
  have h : ∀ (l : Env), Env.Sound l → Env.Sound right → Env.Sound (l.merge right) := by
    refine Env.recEnv (motive := fun right => ∀ l, Env.Sound l → Env.Sound right →
        Env.Sound (l.merge right)) ?_ ?_ right
    · intro l hs _
      exact hs
    · intro name value rest ih l hs hr
      simp only [Env.merge]
      exact ih (l.insert name value) (Env.sound_insert l hs hr.1) hr.2
  exact h left hs hr

/--
Inserting a list of bindings into a sound environment keeps it sound, when
every name of the list is a variable or a set variable.
-/
theorem Env.insertAll_sound : ∀ (env : Env) (bindings : List (String × Value)),
    Env.Sound env →
    (∀ p ∈ bindings, p.1.startsWith "$" = true ∨ p.1.startsWith "%" = true) →
    Env.Sound (bindings.foldl (fun env b => match b with | (n, v) => env.insert n v) env) := by
  intro env bindings
  induction bindings generalizing env with
  | nil => intro hs _; exact hs
  | cons p rest ih =>
      intro hs h
      have hs' : Env.Sound (env.insert p.1 p.2) := Env.sound_insert env hs (h p (by simp))
      have hres := ih (env.insert p.1 p.2) hs' (fun q hq => h q (by simp [hq]))
      simpa only [List.foldl_cons] using hres

/--
The environment of a list of bindings is sound when every name of the list is
a variable or a set variable.
-/
theorem Env.ofBindings_sound : ∀ (bindings : List (String × Value)),
    (∀ p ∈ bindings, p.1.startsWith "$" = true ∨ p.1.startsWith "%" = true) →
    Env.Sound (Env.ofBindings bindings) := by
  intro bindings h
  exact Env.insertAll_sound Env.nil bindings (by simp [Env.Sound]) h

/-! ## The matching -/

/--
The matching of a variable binds the subject under the name of the variable,
and it is therefore sound.
-/
theorem matchVariable_sound (name : String) (subject : Value) (env env' : Env)
    (hs : Env.Sound env) (hv : name.startsWith "$" = true)
    (hm : matchVariable name subject env = some env') : Env.Sound env' := by
  unfold matchVariable at hm
  cases hl : env.lookup name with
  | none =>
      simp [hl] at hm
      cases hm
      exact Env.sound_insert env hs (Or.inl hv)
  | some bound =>
      simp [hl] at hm
      rcases hm with ⟨_, he⟩
      subst he
      exact hs

/--
The matching of a set variable binds the subject under the name of the set
variable, and it is therefore sound.
-/
theorem matchSetVariable_sound (name : String) (subject : Value) (env env' : Env)
    (hs : Env.Sound env) (hv : name.startsWith "%" = true)
    (hm : matchSetVariable name subject env = some env') : Env.Sound env' := by
  unfold matchSetVariable at hm
  cases hl : env.lookup name with
  | none =>
      simp [hl] at hm
      cases subject with
      | set items =>
          cases hm
          exact Env.sound_insert env hs (Or.inr hv)
      | symbol l => simp at hm
      | int n => simp at hm
      | bool b => simp at hm
      | pair l r => simp at hm
      | seq items => simp at hm
      | func params body e => simp at hm
      | automaton a => simp at hm
  | some bound =>
      simp [hl] at hm
      cases hb : bound with
      | set items =>
          simp [hb] at hm
          rcases hm with ⟨_, he⟩
          subst he
          exact hs
      | int n => simp [hb] at hm
      | bool b => simp [hb] at hm
      | symbol l => simp [hb] at hm
      | pair l r => simp [hb] at hm
      | seq items => simp [hb] at hm
      | func params body e => simp [hb] at hm
      | automaton a => simp [hb] at hm

/--
The matching of a literal symbol binds nothing, and it is therefore sound.
-/
theorem matchLiteralSymbol_sound (name : String) (subject : Value) (env env' : Env)
    (hs : Env.Sound env)
    (hm : matchLiteralSymbol name subject env = some env') : Env.Sound env' := by
  cases subject with
  | symbol l =>
      cases l with
      | symbol n =>
          simp [matchLiteralSymbol] at hm
          rcases hm with ⟨_, he⟩
          subst he
          exact hs
      | internal =>
          simp [matchLiteralSymbol] at hm
  | int n => simp [matchLiteralSymbol] at hm
  | bool b => simp [matchLiteralSymbol] at hm
  | pair l r => simp [matchLiteralSymbol] at hm
  | seq items => simp [matchLiteralSymbol] at hm
  | func params body e => simp [matchLiteralSymbol] at hm
  | automaton a => simp [matchLiteralSymbol] at hm
  | set items => simp [matchLiteralSymbol] at hm

/--
The matching of a name against a subject binds nothing but the variable or
the set variable it names, and it is therefore sound.
-/
theorem matchSym_sound (name : String) (subject : Value) (env env' : Env)
    (hs : Env.Sound env) (hm : matchSym name subject env = some env') : Env.Sound env' := by
  by_cases h1 : name == "_"
  · simp [matchSym, h1] at hm
    cases hm
    exact hs
  · by_cases h2 : name.startsWith "$"
    · simp [matchSym, h1, h2] at hm
      exact matchVariable_sound name subject env env' hs h2 hm
    · by_cases h3 : name.startsWith "%"
      · simp [matchSym, h1, h2, h3] at hm
        exact matchSetVariable_sound name subject env env' hs h3 hm
      · simp [matchSym, h1, h2, h3] at hm
        exact matchLiteralSymbol_sound name subject env env' hs hm

/--
The name a binding introduces is a variable or a set variable.
-/
theorem Expr.bindingKey_sound (varName : String) :
    (Expr.bindingKey varName).startsWith "$" = true ∨
      (Expr.bindingKey varName).startsWith "%" = true := by
  unfold Expr.bindingKey
  split
  · rename_i h
    by_cases h1 : varName.startsWith "$" = true
    · exact Or.inl h1
    · have h2 : varName.startsWith "%" = true := by
        have hh := h
        simp only [Bool.or_eq_true] at hh
        exact hh.resolve_left h1
      exact Or.inr h2
  · exact Or.inl (by
      have h := (String.startsWith_string_iff (pat := "$") (s := "$" ++ varName))
      rw [h]
      simp [String.toList_append])

/--
The matching of a pattern binds nothing but variables and set variables, and
it is therefore sound.
-/
theorem matchTerm_sound : ∀ (p : Expr) (v : Value) (env env' : Env),
    Env.Sound env → matchTerm p v env = some env' → Env.Sound env' := by
  intro p
  induction p using Expr.rec (motive_2 := fun items => ∀ (vs : List Value) (env env' : Env),
      Env.Sound env → matchSeqList items vs env = some env' → Env.Sound env') with
  | sym name =>
      intro v env env' hs hm
      exact matchSym_sound name v env env' hs hm
  | epsilon =>
      intro v env env' hs hm
      cases v with
      | symbol l =>
          cases l with
          | internal =>
              simp [matchTerm, matchEpsilon] at hm
              cases hm
              exact hs
          | symbol n => simp [matchTerm, matchEpsilon] at hm
      | int n => simp [matchTerm, matchEpsilon] at hm
      | bool b => simp [matchTerm, matchEpsilon] at hm
      | pair l r => simp [matchTerm, matchEpsilon] at hm
      | seq items => simp [matchTerm, matchEpsilon] at hm
      | func params body e => simp [matchTerm, matchEpsilon] at hm
      | automaton a => simp [matchTerm, matchEpsilon] at hm
      | set items => simp [matchTerm, matchEpsilon] at hm
  | pair l r ihl ihr =>
      intro v env env' hs hm
      cases v with
      | pair left right =>
          simp only [matchTerm] at hm
          cases h1 : matchTerm l left env with
          | none => simp [h1] at hm
          | some env2 =>
              have hs2 : Env.Sound env2 := ihl left env env2 hs h1
              cases h2 : matchTerm r right env2 with
              | none => simp [h1, h2] at hm
              | some env3 =>
                  simp [h1, h2] at hm
                  rw [← hm]
                  exact ihr right env2 env3 hs2 h2
      | symbol l => simp [matchTerm] at hm
      | int n => simp [matchTerm] at hm
      | bool b => simp [matchTerm] at hm
      | seq items => simp [matchTerm] at hm
      | func params body e => simp [matchTerm] at hm
      | automaton a => simp [matchTerm] at hm
      | set items => simp [matchTerm] at hm
  | seq items ihseq =>
      intro v env env' hs hm
      cases v with
      | seq vs =>
          simp only [matchTerm] at hm
          exact ihseq vs env env' hs hm
      | symbol l => simp [matchTerm] at hm
      | int n => simp [matchTerm] at hm
      | bool b => simp [matchTerm] at hm
      | pair l r => simp [matchTerm] at hm
      | func params body e => simp [matchTerm] at hm
      | automaton a => simp [matchTerm] at hm
      | set items => simp [matchTerm] at hm
  | arrow l r ihl ihr =>
      intro v env env' hs hm
      cases v with
      | pair left right =>
          simp only [matchTerm] at hm
          cases h1 : matchTerm l left env with
          | none => simp [h1] at hm
          | some env2 =>
              have hs2 : Env.Sound env2 := ihl left env env2 hs h1
              cases h2 : matchTerm r right env2 with
              | none => simp [h1, h2] at hm
              | some env3 =>
                  simp [h1, h2] at hm
                  rw [← hm]
                  exact ihr right env2 env3 hs2 h2
      | symbol l => simp [matchTerm] at hm
      | int n => simp [matchTerm] at hm
      | bool b => simp [matchTerm] at hm
      | seq items => simp [matchTerm] at hm
      | func params body e => simp [matchTerm] at hm
      | automaton a => simp [matchTerm] at hm
      | set items => simp [matchTerm] at hm
  | plus l r ihl ihr => intro v env env' hs hm; simp [matchTerm] at hm
  | minus l r ihl ihr => intro v env env' hs hm; simp [matchTerm] at hm
  | bind varName e ihe =>
      intro v env env' hs hm
      simp only [matchTerm] at hm
      cases h1 : matchTerm e v env with
      | none => simp [h1] at hm
      | some env2 =>
          simp [h1] at hm
          have hs2 : Env.Sound env2 := ihe v env env2 hs h1
          cases hm
          exact Env.sound_insert (name := Expr.bindingKey varName) (value := v)
            env2 hs2 (Expr.bindingKey_sound varName)
  | int n =>
      intro v env env' hs hm
      cases v with
      | int m =>
          simp only [matchTerm, matchInt] at hm
          split at hm
          · cases hm
            exact hs
          · simp at hm
      | symbol l => simp [matchTerm, matchInt] at hm
      | bool b => simp [matchTerm, matchInt] at hm
      | pair l r => simp [matchTerm, matchInt] at hm
      | seq items => simp [matchTerm, matchInt] at hm
      | func params body e => simp [matchTerm, matchInt] at hm
      | automaton a => simp [matchTerm, matchInt] at hm
      | set items => simp [matchTerm, matchInt] at hm
  | bool b =>
      intro v env env' hs hm
      cases v with
      | bool c =>
          simp only [matchTerm, matchBool] at hm
          split at hm
          · cases hm
            exact hs
          · simp at hm
      | symbol l => simp [matchTerm, matchBool] at hm
      | int n => simp [matchTerm, matchBool] at hm
      | pair l r => simp [matchTerm, matchBool] at hm
      | seq items => simp [matchTerm, matchBool] at hm
      | func params body e => simp [matchTerm, matchBool] at hm
      | automaton a => simp [matchTerm, matchBool] at hm
      | set items => simp [matchTerm, matchBool] at hm
  | wildcard => intro v env env' hs hm; simp [matchTerm] at hm; cases hm; exact hs
  | lam params body => intro v env env' hs hm; simp [matchTerm] at hm
  | app fn arg => intro v env env' hs hm; simp [matchTerm] at hm
  | emit e => intro v env env' hs hm; simp [matchTerm] at hm
  | stateRef => intro v env env' hs hm; simp [matchTerm] at hm
  | transitionsFrom s => intro v env env' hs hm; simp [matchTerm] at hm
  | targetsFrom s => intro v env env' hs hm; simp [matchTerm] at hm
  | symbolsFrom s => intro v env env' hs hm; simp [matchTerm] at hm
  | isEmpty e => intro v env env' hs hm; simp [matchTerm] at hm
  | size e => intro v env env' hs hm; simp [matchTerm] at hm
  | setOf e => intro v env env' hs hm; simp [matchTerm] at hm
  | union l r ihl ihr => intro v env env' hs hm; simp [matchTerm] at hm
  | intersection l r ihl ihr => intro v env env' hs hm; simp [matchTerm] at hm
  | difference l r ihl ihr => intro v env env' hs hm; simp [matchTerm] at hm
  | contains s e ihs ihe => intro v env env' hs hm; simp [matchTerm] at hm
  | cloneAutomaton => intro v env env' hs hm; simp [matchTerm] at hm
  | freshState => intro v env env' hs hm; simp [matchTerm] at hm
  | nil =>
      rename_i vs env env' hs hm
      cases vs with
      | nil =>
          simp only [matchSeqList] at hm
          cases hm
          exact hs
      | cons v vs => simp [matchSeqList] at hm
  | cons head tail ihHead ihTail =>
      rename_i vs env env' hs hm
      cases vs with
      | nil => simp [matchSeqList] at hm
      | cons v vs =>
          simp only [matchSeqList] at hm
          cases h1 : matchTerm head v env with
          | none => simp [h1] at hm
          | some env2 =>
              have hs2 : Env.Sound env2 := ihHead v env env2 hs h1
              simp [h1] at hm
              cases h2 : matchSeqList tail vs env2 with
              | none => simp [h2] at hm
              | some env3 =>
                  simp [h2] at hm
                  have henv : env' = env3 := hm.symm
                  rw [henv]
                  exact ihTail vs env2 env3 hs2 h2

/-! ## The evaluation -/

/-- The generator of a fresh state adds a state, and no transition. -/
theorem Automaton.freshState_transitions (m : Automaton) :
    (m.freshState).2.transitions = m.transitions := by
  cases m with
  | mk s st ac tr c => rfl

/--
The evaluation of an expression changes no transition of the automaton: the
only primitive that changes the automaton is the generator of a fresh state,
and it adds a state alone.
-/
theorem eval_preserves_transitions : ∀ (fuel : Nat),
    (∀ (e : Expr) (env : Env) (st : String) (m : Automaton) (v : Value) (m1 : Automaton) (tr : Trace),
      evalExpr fuel e env st m = some (v, m1, tr) → m1.transitions = m.transitions) ∧
    (∀ (items : List Expr) (env : Env) (st : String) (m : Automaton) (vs : List Value) (m1 : Automaton) (tr : Trace),
      evalSeqItems fuel items env st m = some (vs, m1, tr) → m1.transitions = m.transitions) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro e env st m v m1 tr h
        simp [evalExpr] at h
      · intro items env st m vs m1 tr h
        simp [evalSeqItems] at h
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro e env st m v m1 tr h
        cases e with
        | sym name =>
            simp only [evalExpr] at h
            cases hl : env.lookup name with
            | none =>
                simp [hl] at h
                rw [h.2.1]
            | some w =>
                simp [hl] at h
                rw [h.2.1]
        | epsilon =>
            simp [evalExpr] at h
            rw [h.2.1]
        | pair l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : evalExpr n r env st x.2.1 with
                | none => simp [h1, h2] at h
                | some y =>
                    simp [h1, h2] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                    have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                    rw [← h.2.1, hy, hx]
        | seq items =>
            simp only [evalExpr] at h
            cases h1 : evalSeqItems n items env st m with
            | none => simp [h1] at h
            | some x =>
                simp [h1] at h
                have hx : x.2.1.transitions = m.transitions := ih.2 items env st m x.1 x.2.1 x.2.2 h1
                rw [← h.2.1, hx]
        | arrow l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : evalExpr n r env st x.2.1 with
                | none => simp [h1, h2] at h
                | some y =>
                    simp [h1, h2] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                    have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                    rw [← h.2.1, hy, hx]
        | plus l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h3 : x.1.asInt with
                | none => simp [h1, h3] at h
                | some n1 =>
                    cases h2 : evalExpr n r env st x.2.1 with
                    | none => simp [h1, h2, h3] at h
                    | some y =>
                        cases h4 : y.1.asInt with
                        | none => simp [h1, h2, h3, h4] at h
                        | some n2 =>
                            simp [h1, h2, h3, h4] at h
                            have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                            have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                            rw [← h.2.1, hy, hx]
        | minus l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h3 : x.1.asInt with
                | none => simp [h1, h3] at h
                | some n1 =>
                    cases h2 : evalExpr n r env st x.2.1 with
                    | none => simp [h1, h2, h3] at h
                    | some y =>
                        cases h4 : y.1.asInt with
                        | none => simp [h1, h2, h3, h4] at h
                        | some n2 =>
                            simp [h1, h2, h3, h4] at h
                            have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                            have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                            rw [← h.2.1, hy, hx]
        | int k =>
            simp [evalExpr] at h
            rw [h.2.1]
        | bool b =>
            simp [evalExpr] at h
            rw [h.2.1]
        | lam params body =>
            simp [evalExpr] at h
            rw [h.2.1]
        | app fn arg =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n fn env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : evalExpr n arg env st x.2.1 with
                | none => simp [h1, h2] at h
                | some y =>
                    cases hf : x.1 with
                    | func params body cenv =>
                        cases h3 : evalExpr n body (cenv.merge (Env.ofBindings (params.zip [y.1]))) st y.2.1 with
                        | none => simp [h1, h2, h3, hf] at h
                        | some z =>
                            simp [h1, h2, h3, hf] at h
                            have hx : x.2.1.transitions = m.transitions := ih.1 fn env st m x.1 x.2.1 x.2.2 h1
                            have hy : y.2.1.transitions = x.2.1.transitions := ih.1 arg env st x.2.1 y.1 y.2.1 y.2.2 h2
                            have hz : z.2.1.transitions = y.2.1.transitions :=
                              ih.1 body _ st y.2.1 z.1 z.2.1 z.2.2 h3
                            have hm : z.2.1 = m1 := congrArg (fun p => p.2.1) h
                            rw [← hm, hz, hy, hx]
                    | _ => simp [h1, h2, hf] at h
        | emit e =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n e env st m with
            | none => simp [h1] at h
            | some x =>
                simp [h1] at h
                have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                rw [← h.2.1, hx]
        | bind varName expr =>
            simp [evalExpr] at h
        | wildcard =>
            simp [evalExpr] at h
            rw [h.2.1]
        | stateRef =>
            simp [evalExpr] at h
            rw [h.2.1]
        | transitionsFrom s =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n s env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : x.1.symbolName with
                | none => simp [h1, h2] at h
                | some name =>
                    simp [h1, h2] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 s env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
        | targetsFrom s =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n s env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : x.1.symbolName with
                | none => simp [h1, h2] at h
                | some name =>
                    simp [h1, h2] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 s env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
        | symbolsFrom s =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n s env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : x.1.symbolName with
                | none => simp [h1, h2] at h
                | some name =>
                    simp [h1, h2] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 s env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
        | isEmpty e =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n e env st m with
            | none => simp [h1] at h
            | some x =>
                cases hv : x.1 with
                | seq items =>
                    simp [h1, hv] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
                | set items =>
                    simp [h1, hv] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
                | _ => simp [h1, hv] at h
        | size e =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n e env st m with
            | none => simp [h1] at h
            | some x =>
                cases hv : x.1 with
                | seq items =>
                    simp [h1, hv] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
                | set items =>
                    simp [h1, hv] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
                | _ => simp [h1, hv] at h
        | setOf e =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n e env st m with
            | none => simp [h1] at h
            | some x =>
                cases hv : x.1 with
                | set items =>
                    simp [h1, hv] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
                | seq items =>
                    simp [h1, hv] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 e env st m x.1 x.2.1 x.2.2 h1
                    rw [← h.2.1, hx]
                | _ => simp [h1, hv] at h
        | union l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h3 : x.1.asSet with
                | none => simp [h1, h3] at h
                | some sl =>
                    cases h2 : evalExpr n r env st x.2.1 with
                    | none => simp [h1, h2, h3] at h
                    | some y =>
                        cases h4 : y.1.asSet with
                        | none => simp [h1, h2, h3, h4] at h
                        | some sr =>
                            simp [h1, h2, h3, h4] at h
                            have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                            have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                            rw [← h.2.1, hy, hx]
        | intersection l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h3 : x.1.asSet with
                | none => simp [h1, h3] at h
                | some sl =>
                    cases h2 : evalExpr n r env st x.2.1 with
                    | none => simp [h1, h2, h3] at h
                    | some y =>
                        cases h4 : y.1.asSet with
                        | none => simp [h1, h2, h3, h4] at h
                        | some sr =>
                            simp [h1, h2, h3, h4] at h
                            have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                            have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                            rw [← h.2.1, hy, hx]
        | difference l r =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n l env st m with
            | none => simp [h1] at h
            | some x =>
                cases h3 : x.1.asSet with
                | none => simp [h1, h3] at h
                | some sl =>
                    cases h2 : evalExpr n r env st x.2.1 with
                    | none => simp [h1, h2, h3] at h
                    | some y =>
                        cases h4 : y.1.asSet with
                        | none => simp [h1, h2, h3, h4] at h
                        | some sr =>
                            simp [h1, h2, h3, h4] at h
                            have hx : x.2.1.transitions = m.transitions := ih.1 l env st m x.1 x.2.1 x.2.2 h1
                            have hy : y.2.1.transitions = x.2.1.transitions := ih.1 r env st x.2.1 y.1 y.2.1 y.2.2 h2
                            rw [← h.2.1, hy, hx]
        | contains s e =>
            simp only [evalExpr] at h
            cases h1 : evalExpr n s env st m with
            | none => simp [h1] at h
            | some x =>
                cases h3 : x.1.asSet with
                | none => simp [h1, h3] at h
                | some sl =>
                    cases h2 : evalExpr n e env st x.2.1 with
                    | none => simp [h1, h2, h3] at h
                    | some y =>
                        simp [h1, h2, h3] at h
                        have hx : x.2.1.transitions = m.transitions := ih.1 s env st m x.1 x.2.1 x.2.2 h1
                        have hy : y.2.1.transitions = x.2.1.transitions := ih.1 e env st x.2.1 y.1 y.2.1 y.2.2 h2
                        rw [← h.2.1, hy, hx]
        | cloneAutomaton =>
            simp [evalExpr] at h
            rw [h.2.1]
        | freshState =>
            simp [evalExpr] at h
            rw [← h.2.1, Automaton.freshState_transitions]
      · intro items env st m vs m1 tr h
        cases items with
        | nil =>
            simp [evalSeqItems] at h
            rw [h.2.1]
        | cons head tail =>
            simp only [evalSeqItems] at h
            cases h1 : evalExpr n head env st m with
            | none => simp [h1] at h
            | some x =>
                cases h2 : evalSeqItems n tail env st x.2.1 with
                | none => simp [h1, h2] at h
                | some y =>
                    simp [h1, h2] at h
                    have hx : x.2.1.transitions = m.transitions := ih.1 head env st m x.1 x.2.1 x.2.2 h1
                    have hy : y.2.1.transitions = x.2.1.transitions := ih.2 tail env st x.2.1 y.1 y.2.1 y.2.2 h2
                    rw [← h.2.1, hy, hx]

/-! ## The values -/

/--
True when the value, read as the labels of a transition, denotes the internal
marker among them.
-/
def denotesInternalLabel (v : Value) : Bool :=
  match symbolLabels v with
  | some ls => ls.any fun l => l == .internal
  | none => false

/--
True when the value, read as the key of a transition, denotes labels that do
not include the internal marker.

The key of a transition is the pair of its source and its labels, and the
source is a symbol: a value that is not of that shape denotes no key at all.
-/
def SafeKey (v : Value) : Bool :=
  match v with
  | .pair (.symbol _) labels => !(denotesInternalLabel labels)
  | _ => true

/--
True when the value, read as the value of a clause, denotes no transition
whose label is the internal marker.

The value of a clause is the pair of the key of the transition and the target
and the payload of the transition.
-/
def SafeKeyValue (v : Value) : Bool :=
  match v with
  | .pair key _ => SafeKey key
  | _ => true

/-- A literal symbol is not the internal marker. -/
theorem denotesInternalLabel_symbolOf (name : String) :
    denotesInternalLabel (.symbolOf name) = false := by
  simp [denotesInternalLabel, symbolLabels, Value.symbolOf]

/-- A symbol is no key of a transition. -/
theorem SafeKey_symbolOf (name : String) : SafeKey (.symbolOf name) = true := by
  simp [SafeKey, Value.symbolOf]

/-- The internal marker is no key of a transition. -/
theorem SafeKey_internal : SafeKey (.symbol (.internal)) = true := by
  simp [SafeKey]

/-- A symbol is no value of a clause that denotes a transition. -/
theorem SafeKeyValue_symbolOf (name : String) : SafeKeyValue (.symbolOf name) = true := by
  simp [SafeKeyValue, Value.symbolOf]

/--
A pair whose second half denotes no internal marker is a safe key, whatever
its first half is.
-/
theorem SafeKey_pair (a b : Value) (h : denotesInternalLabel b = false) :
    SafeKey (.pair a b) = true := by
  cases a with
  | symbol l => simp [SafeKey, h]
  | int n => simp [SafeKey]
  | bool c => simp [SafeKey]
  | pair l r => simp [SafeKey]
  | seq items => simp [SafeKey]
  | func params body e => simp [SafeKey]
  | automaton m => simp [SafeKey]
  | set items => simp [SafeKey]

/-- A pair whose first half is a safe key is a safe value of a clause. -/
theorem SafeKeyValue_pair (a b : Value) (h : SafeKey a = true) :
    SafeKeyValue (.pair a b) = true := by
  simp [SafeKeyValue, h]

/-! ## The analysis -/

/--
The evaluation of a literal symbol gives the symbol it is written with: a
sound environment binds no literal name.
-/
theorem evalExpr_value_literal (fuel : Nat) (name : String) (env : Env) (st : String) (m : Automaton)
    (hs : Env.Sound env) (hn : name.startsWith "$" = false ∧ name.startsWith "%" = false)
    (he : evalExpr fuel (.sym name) env st m = some (v, m1, tr)) : v = .symbolOf name := by
  cases fuel with
  | zero => simp [evalExpr] at he
  | succ n =>
      simp only [evalExpr] at he
      have hl : env.lookup name = none := Env.lookup_sound_none env hs hn
      simp [hl] at he
      exact he.1.symm

/-- The evaluation of the wildcard gives the symbol `_`. -/
theorem evalExpr_value_wildcard (fuel : Nat) (env : Env) (st : String) (m : Automaton)
    (he : evalExpr fuel (.wildcard) env st m = some (v, m1, tr)) : v = .symbolOf "_" := by
  cases fuel with
  | zero => simp [evalExpr] at he
  | succ n =>
      simp [evalExpr] at he
      exact he.1.symm

/-- The evaluation of the reserved word `epsilon` gives the internal marker. -/
theorem evalExpr_value_epsilon (fuel : Nat) (env : Env) (st : String) (m : Automaton)
    (he : evalExpr fuel (.epsilon) env st m = some (v, m1, tr)) : v = .symbol (.internal) := by
  cases fuel with
  | zero => simp [evalExpr] at he
  | succ n =>
      simp [evalExpr] at he
      exact he.1.symm

/--
The analysis of the symbol position is sound: when it rules the internal
marker out, the value the expression denotes is a symbol of the alphabet.
-/
theorem mayBeInternalSymbol_sound :
    ∀ (e : Expr) (fuel : Nat) (env : Env) (st : String) (m : Automaton) (v : Value) (m1 : Automaton)
      (tr : Trace), Env.Sound env → mayBeInternalSymbol e = false →
      evalExpr fuel e env st m = some (v, m1, tr) →
      ∃ name, v = .symbolOf name ∧ name.startsWith "$" = false ∧ name.startsWith "%" = false := by
  intro e fuel env st m v m1 tr hs ha he
  cases e with
  | sym name =>
      cases h1 : name.startsWith "$" with
      | false =>
          cases h2 : name.startsWith "%" with
          | false =>
              exact ⟨name, evalExpr_value_literal fuel name env st m hs ⟨h1, h2⟩ he, h1, h2⟩
          | true => simp [mayBeInternalSymbol, h1, h2] at ha
      | true => simp [mayBeInternalSymbol, h1] at ha
  | bind varName inner =>
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ n => simp [evalExpr] at he
  | epsilon => simp [mayBeInternalSymbol] at ha
  | wildcard => simp [mayBeInternalSymbol] at ha
  | int _ => simp [mayBeInternalSymbol] at ha
  | bool _ => simp [mayBeInternalSymbol] at ha
  | pair _ _ => simp [mayBeInternalSymbol] at ha
  | seq _ => simp [mayBeInternalSymbol] at ha
  | arrow _ _ => simp [mayBeInternalSymbol] at ha
  | plus _ _ => simp [mayBeInternalSymbol] at ha
  | minus _ _ => simp [mayBeInternalSymbol] at ha
  | lam _ _ => simp [mayBeInternalSymbol] at ha
  | app _ _ => simp [mayBeInternalSymbol] at ha
  | emit _ => simp [mayBeInternalSymbol] at ha
  | stateRef => simp [mayBeInternalSymbol] at ha
  | transitionsFrom _ => simp [mayBeInternalSymbol] at ha
  | targetsFrom _ => simp [mayBeInternalSymbol] at ha
  | symbolsFrom _ => simp [mayBeInternalSymbol] at ha
  | isEmpty _ => simp [mayBeInternalSymbol] at ha
  | size _ => simp [mayBeInternalSymbol] at ha
  | setOf _ => simp [mayBeInternalSymbol] at ha
  | union _ _ => simp [mayBeInternalSymbol] at ha
  | intersection _ _ => simp [mayBeInternalSymbol] at ha
  | difference _ _ => simp [mayBeInternalSymbol] at ha
  | contains _ _ => simp [mayBeInternalSymbol] at ha
  | cloneAutomaton => simp [mayBeInternalSymbol] at ha
  | freshState => simp [mayBeInternalSymbol] at ha

/--
The analysis of the key position is sound: when it rules the internal marker
out, the value the expression denotes is no key of an internal transition.
-/
theorem mayBeInternalKey_sound :
    ∀ (e : Expr) (fuel : Nat) (env : Env) (st : String) (m : Automaton) (v : Value) (m1 : Automaton)
      (tr : Trace), Env.Sound env → mayBeInternalKey e = false →
      evalExpr fuel e env st m = some (v, m1, tr) → SafeKey v = true := by
  intro e fuel env st m v m1 tr hs ha he
  cases e with
  | sym name =>
      cases h1 : name.startsWith "$" with
      | false =>
          cases h2 : name.startsWith "%" with
          | false =>
              have hv : v = .symbolOf name := evalExpr_value_literal fuel name env st m hs ⟨h1, h2⟩ he
              rw [hv]
              exact SafeKey_symbolOf name
          | true => simp [mayBeInternalKey, h1, h2] at ha
      | true => simp [mayBeInternalKey, h1] at ha
  | wildcard =>
      have hv : v = .symbolOf "_" := evalExpr_value_wildcard fuel env st m he
      rw [hv]
      exact SafeKey_symbolOf "_"
  | epsilon =>
      have hv : v = .symbol (.internal) := evalExpr_value_epsilon fuel env st m he
      rw [hv]
      exact SafeKey_internal
  | pair src labels =>
      have ha' : mayBeInternalSymbol labels = false := by
        simpa [mayBeInternalKey] using ha
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ n =>
          simp only [evalExpr] at he
          cases h1 : evalExpr n src env st m with
          | none => simp [h1] at he
          | some x =>
              cases h2 : evalExpr n labels env st x.2.1 with
              | none => simp [h1, h2] at he
              | some y =>
                  simp [h1, h2] at he
                  obtain ⟨name, hv, hn1, hn2⟩ :=
                    mayBeInternalSymbol_sound labels n env st x.2.1 y.1 y.2.1 y.2.2 hs ha' h2
                  have hn : denotesInternalLabel y.1 = false := by
                    rw [hv]
                    exact denotesInternalLabel_symbolOf name
                  rw [he.1.symm]
                  exact SafeKey_pair x.1 y.1 hn
  | bind varName inner =>
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ n => simp [evalExpr] at he
  | int _ => simp [mayBeInternalKey] at ha
  | bool _ => simp [mayBeInternalKey] at ha
  | seq _ => simp [mayBeInternalKey] at ha
  | arrow _ _ => simp [mayBeInternalKey] at ha
  | plus _ _ => simp [mayBeInternalKey] at ha
  | minus _ _ => simp [mayBeInternalKey] at ha
  | lam _ _ => simp [mayBeInternalKey] at ha
  | app _ _ => simp [mayBeInternalKey] at ha
  | emit _ => simp [mayBeInternalKey] at ha
  | stateRef => simp [mayBeInternalKey] at ha
  | transitionsFrom _ => simp [mayBeInternalKey] at ha
  | targetsFrom _ => simp [mayBeInternalKey] at ha
  | symbolsFrom _ => simp [mayBeInternalKey] at ha
  | isEmpty _ => simp [mayBeInternalKey] at ha
  | size _ => simp [mayBeInternalKey] at ha
  | setOf _ => simp [mayBeInternalKey] at ha
  | union _ _ => simp [mayBeInternalKey] at ha
  | intersection _ _ => simp [mayBeInternalKey] at ha
  | difference _ _ => simp [mayBeInternalKey] at ha
  | contains _ _ => simp [mayBeInternalKey] at ha
  | cloneAutomaton => simp [mayBeInternalKey] at ha
  | freshState => simp [mayBeInternalKey] at ha

/--
The analysis of the clauses is sound: when it rules the internal marker out,
the value the expression denotes is no transition with the internal marker.
-/
theorem mayBeInternalKeyValue_sound :
    ∀ (e : Expr) (fuel : Nat) (env : Env) (st : String) (m : Automaton) (v : Value) (m1 : Automaton)
      (tr : Trace), Env.Sound env → mayBeInternalKeyValue e = false →
      evalExpr fuel e env st m = some (v, m1, tr) → SafeKeyValue v = true := by
  intro e fuel env st m v m1 tr hs ha he
  cases e with
  | sym name =>
      cases h1 : name.startsWith "$" with
      | false =>
          cases h2 : name.startsWith "%" with
          | false =>
              have hv : v = .symbolOf name := evalExpr_value_literal fuel name env st m hs ⟨h1, h2⟩ he
              rw [hv]
              exact SafeKeyValue_symbolOf name
          | true => simp [mayBeInternalKeyValue, mayBeInternalSymbol, h1, h2] at ha
      | true => simp [mayBeInternalKeyValue, mayBeInternalSymbol, h1] at ha
  | wildcard =>
      have hv : v = .symbolOf "_" := evalExpr_value_wildcard fuel env st m he
      rw [hv]
      exact SafeKeyValue_symbolOf "_"
  | arrow key rest =>
      have ha' : mayBeInternalKey key = false := by
        simpa [mayBeInternalKeyValue] using ha
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ n =>
          simp only [evalExpr] at he
          cases h1 : evalExpr n key env st m with
          | none => simp [h1] at he
          | some x =>
              cases h2 : evalExpr n rest env st x.2.1 with
              | none => simp [h1, h2] at he
              | some y =>
                  simp [h1, h2] at he
                  have hx : SafeKey x.1 = true :=
                    mayBeInternalKey_sound key n env st m x.1 x.2.1 x.2.2 hs ha' h1
                  rw [he.1.symm]
                  exact SafeKeyValue_pair x.1 y.1 hx
  | pair key rest =>
      have ha' : mayBeInternalKey key = false := by
        simpa [mayBeInternalKeyValue] using ha
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ n =>
          simp only [evalExpr] at he
          cases h1 : evalExpr n key env st m with
          | none => simp [h1] at he
          | some x =>
              cases h2 : evalExpr n rest env st x.2.1 with
              | none => simp [h1, h2] at he
              | some y =>
                  simp [h1, h2] at he
                  have hx : SafeKey x.1 = true :=
                    mayBeInternalKey_sound key n env st m x.1 x.2.1 x.2.2 hs ha' h1
                  rw [he.1.symm]
                  exact SafeKeyValue_pair x.1 y.1 hx
  | bind varName inner =>
      cases fuel with
      | zero => simp [evalExpr] at he
      | succ n => simp [evalExpr] at he
  | epsilon => simp [mayBeInternalKeyValue] at ha
  | int _ => simp [mayBeInternalKeyValue] at ha
  | bool _ => simp [mayBeInternalKeyValue] at ha
  | seq _ => simp [mayBeInternalKeyValue] at ha
  | plus _ _ => simp [mayBeInternalKeyValue] at ha
  | minus _ _ => simp [mayBeInternalKeyValue] at ha
  | lam _ _ => simp [mayBeInternalKeyValue] at ha
  | app _ _ => simp [mayBeInternalKeyValue] at ha
  | emit _ => simp [mayBeInternalKeyValue] at ha
  | stateRef => simp [mayBeInternalKeyValue] at ha
  | transitionsFrom _ => simp [mayBeInternalKeyValue] at ha
  | targetsFrom _ => simp [mayBeInternalKeyValue] at ha
  | symbolsFrom _ => simp [mayBeInternalKeyValue] at ha
  | isEmpty _ => simp [mayBeInternalKeyValue] at ha
  | size _ => simp [mayBeInternalKeyValue] at ha
  | setOf _ => simp [mayBeInternalKeyValue] at ha
  | union _ _ => simp [mayBeInternalKeyValue] at ha
  | intersection _ _ => simp [mayBeInternalKeyValue] at ha
  | difference _ _ => simp [mayBeInternalKeyValue] at ha
  | contains _ _ => simp [mayBeInternalKeyValue] at ha
  | cloneAutomaton => simp [mayBeInternalKeyValue] at ha
  | freshState => simp [mayBeInternalKeyValue] at ha

/-! ## The internal transitions -/

/-- True when no label of the list is the internal marker. -/
def noInternalLabel (ls : List Label) : Bool :=
  !ls.any fun l => l == .internal

/-- The internal transitions of the concatenation are the internal transitions
of the two lists, in order. -/
theorem internalOf_append (ts₁ ts₂ : List Transition) :
    internalOf (ts₁ ++ ts₂) = internalOf ts₁ ++ internalOf ts₂ := by
  simp [internalOf, List.filter_append]

/-- Two predicates that agree on the elements of a list select the same
elements. -/
theorem filter_eq_of_forall (ts : List Transition) (p q : Transition → Bool)
    (h : ∀ t ∈ ts, p t = q t) : ts.filter p = ts.filter q := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have ht : p t = q t := h t (by simp)
      have hts : ∀ t' ∈ ts, p t' = q t' := fun t' ht' => h t' (by simp [ht'])
      simp only [List.filter_cons]
      by_cases hp : p t = true
      · by_cases hq : q t = true
        · simp [hp, hq, ih hts]
        · simp [ht, hq] at hp
      · by_cases hq : q t = true
        · simp [ht.symm, hp] at hq
        · simp [hp, hq, ih hts]

/-- A filter that keeps no element selects nothing. -/
theorem filter_eq_nil_of_forall_false (ts : List Transition) (p : Transition → Bool)
    (h : ∀ t ∈ ts, p t = false) : ts.filter p = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have ht : p t = false := h t (by simp)
      have hts : ∀ t' ∈ ts, p t' = false := fun t' ht' => h t' (by simp [ht'])
      simp [ht, ih hts]

/-- A filter that keeps the internal transitions keeps the internal
transitions of the list. -/
theorem filter_preserves_internal (tr : List Transition) (p : Transition → Bool)
    (h : ∀ t ∈ tr, isInternalTransition t = true → p t = true) :
    internalOf (tr.filter p) = internalOf tr := by
  rw [internalOf, List.filter_filter]
  refine filter_eq_of_forall tr (fun t => isInternalTransition t && p t)
    isInternalTransition ?_
  intro t ht
  by_cases hi : isInternalTransition t = true
  · have hp := h t ht hi
    simp [hi, hp]
  · simp [hi]

/-- The removal of the transitions of a key that carries no internal label
keeps the internal transitions of the automaton. -/
theorem removeTransition_keeps (m : Automaton) (key : RemovalKey)
    (h : noInternalLabel key.labels = true) :
    internalTransitions (removeTransition m key) = internalTransitions m := by
  have hnone : key.labels.any fun x => x == .internal = false := by
    have h' : noInternalLabel key.labels = true := h
    unfold noInternalLabel at h'
    cases hb : key.labels.any fun x => x == .internal with
    | false => rfl
    | true => simp [hb] at h'
  cases m with
  | mk s st ac tr c =>
      have hkeep : ∀ t ∈ tr, isInternalTransition t = true →
          !(t.source == key.source && key.labels.any fun x => x == t.label) = true := by
        intro t ht hi
        have hlabel : t.label = .internal := by
          simp [isInternalTransition] at hi
          exact hi
        have hno : key.labels.any fun x => x == t.label = false := by
          rw [hlabel]
          exact hnone
        simp [hno]
      simp only [internalTransitions, removeTransition, Automaton.transitions]
      exact filter_preserves_internal tr _ hkeep

/-- The addition of a state keeps the transitions of the automaton. -/
theorem addState_transitions (m : Automaton) (state : String) :
    (m.addState state).transitions = m.transitions := by
  cases m with
  | mk s st ac tr c =>
      by_cases h : memString state st = true
      · simp [Automaton.addState, Automaton.states, Automaton.transitions, h]
      · simp [Automaton.addState, Automaton.states, Automaton.transitions, h]

/-- The addition of a transition appends it to the transitions of the
automaton. -/
theorem addTransition_transitions (m : Automaton) (source : String) (label : Label)
    (target : String) (value : Value) :
    (m.addTransition source label target value).transitions =
      m.transitions ++ [.mk source label target value] := by
  cases m with
  | mk s st ac tr c =>
      have h1 : (Automaton.addState (Automaton.mk s st ac tr c) source).transitions = tr :=
        addState_transitions _ _
      have h2 : (Automaton.addState (Automaton.addState (Automaton.mk s st ac tr c) source) target).transitions = tr := by
        rw [addState_transitions]
        exact h1
      unfold Automaton.addTransition
      generalize he : Automaton.addState (Automaton.addState (Automaton.mk s st ac tr c) source) target = m2
      cases m2 with
      | mk s' st' ac' tr' c' =>
          simp only [Automaton.transitions]
          have htr : (Automaton.addState (Automaton.addState (Automaton.mk s st ac tr c) source) target).transitions = tr' := by
            rw [he]
            rfl
          have htr' : tr' = tr := by
            rw [← htr]
            exact h2
          rw [htr']

/-- The insertion of a list of transitions appends them to the transitions of
the automaton, in order. -/
theorem foldl_addTransition_transitions (ts : List TransKey) (m : Automaton) :
    (ts.foldl (fun acc t => acc.addTransition t.source t.label t.target t.value) m).transitions =
      m.transitions ++ ts.map fun t => .mk t.source t.label t.target t.value := by
  induction ts generalizing m with
  | nil => simp
  | cons t ts ih =>
      rw [List.foldl_cons]
      rw [ih (m.addTransition t.source t.label t.target t.value)]
      rw [addTransition_transitions]
      simp [List.map_cons, List.append_assoc]

/-- The insertion of transitions that carry no internal label keeps the
internal transitions of the automaton. -/
theorem insertTransitions_keeps (m : Automaton) (ts : List TransKey)
    (h : ∀ t ∈ ts, (t.label == .internal) = false) :
    internalTransitions (insertTransitions m ts) = internalTransitions m := by
  cases ts with
  | nil => simp [insertTransitions]
  | cons t₀ ts =>
      cases m with
      | mk s st ac tr c =>
          have hkeep : ∀ t ∈ tr, isInternalTransition t = true →
              (!((t₀ :: ts).map fun t => (t.source, t.label)).any
                (fun k => k.1 == t.source && k.2 == t.label)) = true := by
            intro t ht hi
            have hlabel : t.label = .internal := by
              simp [isInternalTransition] at hi
              exact hi
            have hno : ((t₀ :: ts).map fun t => (t.source, t.label)).any
                (fun k => k.1 == t.source && k.2 == t.label) = false := by
              apply Bool.of_not_eq_true
              intro h2
              obtain ⟨k, hk, hk2⟩ := List.any_eq_true.mp h2
              obtain ⟨t', ht', hfk⟩ := List.mem_map.mp hk
              have hne := h t' ht'
              simp only [Bool.and_eq_true] at hk2
              rcases hk2 with ⟨hk21, hk22⟩
              simp at hk22
              have hkl2 : t'.label = k.2 := congrArg Prod.snd hfk
              have hcontra : t'.label = .internal := by
                rw [hkl2, hk22, hlabel]
              rw [hcontra] at hne
              simp at hne
            rw [hno]
            rfl
          simp only [internalTransitions, insertTransitions]
          rw [foldl_addTransition_transitions]
          simp only [Automaton.transitions]
          rw [internalOf_append]
          rw [filter_preserves_internal tr _ hkeep]
          have hempty : internalOf ((t₀ :: ts).map fun t => .mk t.source t.label t.target t.value) = [] := by
            simp only [internalOf]
            refine filter_eq_nil_of_forall_false
              ((t₀ :: ts).map fun t => .mk t.source t.label t.target t.value)
              isInternalTransition ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨t', ht', rfl⟩ := ht
            have hne : (t'.label == .internal) = false := by
              cases hb : (t'.label == .internal) with
              | false => rfl
              | true =>
                have hne' := h t' ht'
                simp [hb] at hne'
            simp only [isInternalTransition]
            exact hne
          rw [hempty]
          simp

/-! ## The values of the clauses -/

/-- No element of the list is the internal marker. -/
theorem not_internal_of_any_false (ls : List Label)
    (h : ls.any (fun l => l == .internal) = false)
    (x : Label) (hx : x ∈ ls) : (x == .internal) = false := by
  cases hb : (x == .internal) with
  | false => rfl
  | true =>
    have h2 : ls.any (fun l => l == .internal) = true := by
      rw [List.any_eq_true]
      exact ⟨x, hx, hb⟩
    simp [h] at h2

/-- The labels of a value, and the fact that none of them is the internal
marker. -/
theorem labels_no_internal (v : Value) (ls : List Label) (hl : symbolLabels v = some ls)
    (hd : denotesInternalLabel v = false) :
    ls.any (fun l => l == .internal) = false := by
  unfold denotesInternalLabel at hd
  rw [hl] at hd
  cases hb : ls.any (fun l => l == .internal) with
  | false => rfl
  | true => simp [hb] at hd

/--
The key denoted by a value carries no internal label, when the value is safe.
-/
theorem transitionKey_safe (v : Value) (key : RemovalKey)
    (hv : SafeKeyValue v = true) (hk : transitionKey v = some key) :
    key.labels.any (fun l => l == .internal) = false := by
  simp only [transitionKey] at hk
  cases v with
  | symbol l => simp at hk
  | pair key' rest =>
      simp only [transitionKeyOfKey] at hk
      cases key' with
      | symbol l => simp at hk
      | pair src labels =>
          simp only [transitionKeyOfSrc] at hk
          cases src with
          | symbol l =>
              cases hl : symbolLabels labels with
              | none => simp [hl] at hk
              | some ls =>
                  simp [hl] at hk
                  subst hk
                  simp only [SafeKeyValue, SafeKey] at hv
                  have hd : denotesInternalLabel labels = false := by
                    cases hb : denotesInternalLabel labels with
                    | false => rfl
                    | true => simp [hb] at hv
                  exact labels_no_internal labels ls hl hd
          | int n => simp at hk
          | bool c => simp at hk
          | pair a b => simp at hk
          | seq items => simp at hk
          | func params body e => simp at hk
          | automaton a => simp at hk
          | set items => simp at hk
      | int n => simp at hk
      | bool c => simp at hk
      | seq items => simp at hk
      | func params body e => simp at hk
      | automaton a => simp at hk
      | set items => simp at hk
  | int n => simp at hk
  | bool c => simp at hk
  | seq items => simp at hk
  | func params body e => simp at hk
  | automaton a => simp at hk
  | set items => simp at hk

/--
The transitions denoted by a value carry no internal label, when the value is
safe.
-/
theorem transitionsOf_safe (v : Value) (h : SafeKeyValue v = true) :
    ∀ t ∈ transitionsOf v, (t.label == .internal) = false := by
  intro t ht
  cases v with
  | pair key target =>
      cases target with
      | symbol l => simp [transitionsOf, transitionsOfPair] at ht
      | pair targets value =>
          cases key with
          | symbol l => simp [transitionsOf, transitionsOfPair] at ht
          | pair src labels =>
              cases src with
              | symbol l =>
                  cases hn : symbolNames targets with
                  | none => simp [transitionsOf, transitionsOfPair, bulkTransitions, hn] at ht
                  | some ns =>
                      cases hl : symbolLabels labels with
                      | none => simp [transitionsOf, transitionsOfPair, bulkTransitions, hl, hn] at ht
                      | some ls =>
                          simp only [SafeKeyValue, SafeKey] at h
                          have hd : denotesInternalLabel labels = false := by
                            cases hb : denotesInternalLabel labels with
                            | false => rfl
                            | true => simp [hb] at h
                          have hno : ls.any (fun x => x == .internal) = false :=
                            labels_no_internal labels ls hl hd
                          simp only [transitionsOf, transitionsOfPair, bulkTransitions, hl, hn] at ht
                          obtain ⟨lab, hlab, ht'⟩ := List.mem_flatMap.mp ht
                          rw [List.mem_map] at ht'
                          obtain ⟨n, hn', rfl⟩ := ht'
                          exact not_internal_of_any_false ls hno lab hlab
              | int n => simp [transitionsOf, transitionsOfPair] at ht
              | bool c => simp [transitionsOf, transitionsOfPair] at ht
              | pair a b => simp [transitionsOf, transitionsOfPair] at ht
              | seq items => simp [transitionsOf, transitionsOfPair] at ht
              | func params body e => simp [transitionsOf, transitionsOfPair] at ht
              | automaton a => simp [transitionsOf, transitionsOfPair] at ht
              | set items => simp [transitionsOf, transitionsOfPair] at ht
          | int n => simp [transitionsOf, transitionsOfPair] at ht
          | bool c => simp [transitionsOf, transitionsOfPair] at ht
          | seq items => simp [transitionsOf, transitionsOfPair] at ht
          | func params body e => simp [transitionsOf, transitionsOfPair] at ht
          | automaton a => simp [transitionsOf, transitionsOfPair] at ht
          | set items => simp [transitionsOf, transitionsOfPair] at ht
      | int n => simp [transitionsOf, transitionsOfPair] at ht
      | bool c => simp [transitionsOf, transitionsOfPair] at ht
      | seq items => simp [transitionsOf, transitionsOfPair] at ht
      | func params body e => simp [transitionsOf, transitionsOfPair] at ht
      | automaton a => simp [transitionsOf, transitionsOfPair] at ht
      | set items => simp [transitionsOf, transitionsOfPair] at ht
  | symbol l => simp [transitionsOf] at ht
  | int n => simp [transitionsOf] at ht
  | bool c => simp [transitionsOf] at ht
  | seq items => simp [transitionsOf] at ht
  | func params body e => simp [transitionsOf] at ht
  | automaton a => simp [transitionsOf] at ht
  | set items => simp [transitionsOf] at ht

/-! ## The elementary actions -/

/-- The internal transitions of two automata are the same when their
transitions are the same. -/
theorem internalTransitions_congr {m₁ m₂ : Automaton} (h : m₁.transitions = m₂.transitions) :
    internalTransitions m₁ = internalTransitions m₂ := by
  unfold internalTransitions
  rw [h]

/--
The removal of a transition whose key carries no internal label keeps the
internal transitions of the automaton, and binds nothing but variables.
-/
theorem applyRemoval_preserves (left : Expr) (subject : Value) (env : Env) (m : Automaton)
    (st : String) (r : ClauseResult) (hs : Env.Sound env)
    (ha : mayBeInternalKeyValue left = false)
    (b : optParam Budget defaultBudget)
    (h : applyRemoval left subject env m st b = some r) :
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m := by
  simp only [applyRemoval] at h
  cases h1 : matchTerm left subject env with
  | none => simp [h1] at h
  | some currentEnv =>
      have hs2 : Env.Sound currentEnv := matchTerm_sound left subject env currentEnv hs h1
      cases h2 : eval left currentEnv st m b with
      | none => simp [h1, h2] at h
      | some res =>
          have htr : res.2.1.transitions = m.transitions := by
            have hh := (eval_preserves_transitions b.evalFuel).1
              left currentEnv st m res.1 res.2.1 res.2.2
            apply hh
            simpa [eval] using h2
          cases h3 : transitionKey res.1 with
          | none =>
              simp only [h1, h2, h3] at h
              have hr : r.automaton = res.2.1 :=
                (congrArg ClauseResult.automaton (Option.some.inj h)).symm
              have he : r.env = currentEnv :=
                (congrArg ClauseResult.env (Option.some.inj h)).symm
              rw [hr, he]
              exact ⟨hs2, internalTransitions_congr htr⟩
          | some key =>
              simp only [h1, h2, h3] at h
              have hr : r.automaton = removeTransition res.2.1 key :=
                (congrArg ClauseResult.automaton (Option.some.inj h)).symm
              have he : r.env = currentEnv :=
                (congrArg ClauseResult.env (Option.some.inj h)).symm
              rw [hr, he]
              have hv : SafeKeyValue res.1 = true := by
                have hh := mayBeInternalKeyValue_sound
                  left b.evalFuel currentEnv st m res.1 res.2.1 res.2.2 hs2 ha
                apply hh
                simpa [eval] using h2
              have hsafe : key.labels.any (fun l => l == .internal) = false :=
                transitionKey_safe res.1 key hv h3
              have hnl : noInternalLabel key.labels = true := by
                unfold noInternalLabel
                cases hb : key.labels.any fun x => x == .internal with
                | false => rfl
                | true => simp [hb] at hsafe
              rw [removeTransition_keeps res.2.1 key hnl]
              exact ⟨hs2, internalTransitions_congr htr⟩

/--
The insertion of transitions that carry no internal label keeps the internal
transitions of the automaton, and binds nothing but variables.
-/
theorem applyInsertion_preserves (expr left : Expr) (subject : Value) (env : Env)
    (m : Automaton) (st : String) (r : ClauseResult) (hs : Env.Sound env)
    (ha : mayBeInternalKeyValue expr = false)
    (b : optParam Budget defaultBudget)
    (h : applyInsertion expr left subject env m st b = some r) :
    Env.Sound r.env ∧ internalTransitions r.automaton = internalTransitions m := by
  simp only [applyInsertion] at h
  cases h1 : matchTerm left subject env with
  | none => simp [h1] at h
  | some currentEnv =>
      have hs2 : Env.Sound currentEnv := matchTerm_sound left subject env currentEnv hs h1
      cases h2 : eval expr currentEnv st m b with
      | none => simp [h1, h2] at h
      | some res =>
          have htr : res.2.1.transitions = m.transitions := by
            have hh := (eval_preserves_transitions b.evalFuel).1
              expr currentEnv st m res.1 res.2.1 res.2.2
            apply hh
            simpa [eval] using h2
          simp only [h1, h2] at h
          have hr : r.automaton = insertTransitions res.2.1 (transitionsOf res.1) :=
            (congrArg ClauseResult.automaton (Option.some.inj h)).symm
          have he : r.env = currentEnv :=
            (congrArg ClauseResult.env (Option.some.inj h)).symm
          rw [hr, he]
          have hv : SafeKeyValue res.1 = true := by
            have hh := mayBeInternalKeyValue_sound
              expr b.evalFuel currentEnv st m res.1 res.2.1 res.2.2 hs2 ha
            apply hh
            simpa [eval] using h2
          have hts : ∀ t ∈ transitionsOf res.1, (t.label == .internal) = false :=
            transitionsOf_safe res.1 hv
          rw [insertTransitions_keeps res.2.1 (transitionsOf res.1) hts]
          exact ⟨hs2, internalTransitions_congr htr⟩

end

end Quiver
