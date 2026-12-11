/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Eval

public import Mathlib.Data.Nat.Init

/-!
# The divergence of an evaluation

The interpreter of the reference implementation evaluates the terms of the
rules without a budget of their own, and the evaluation of a term that applies
a closure to itself never ends: the term `fn x => x(x)` applied to itself asks
for the value of the closure, and the value of the closure is the term that
asks for it.

The formalisation is a bounded model, and its evaluator always terminates: it
runs out of fuel and reports the failure of the evaluation.  The two are not in
conflict, but the distinction matters, and this module makes it explicit: the
evaluation of the self-application *fails at every fuel*, so the term has no
value at all, in the unbounded model as well.

The module gives the self-application, the term that applies it to itself, and
the theorem that the evaluation of the term fails at every fuel.
-/

namespace Quiver

@[expose] public section

/-- The variable of the self-application. -/
def omegaVar : String := "x"

/-- The self-application: the term `x(x)`. -/
def selfApp : Expr := .app (.sym omegaVar) (.sym omegaVar)

/-- The omega term: the term `fn x => x(x)` applied to itself. -/
def omega : Expr :=
  .app (.lam [omegaVar] selfApp) (.lam [omegaVar] selfApp)

/-- The value of a symbol that the environment binds is the value it is bound
to, and the evaluation of the symbol does not change the automaton. -/
theorem evalExpr_sym_of_lookup (k : Nat) (name : String) (v : Value)
    (env : Env) (st : String) (m : Automaton)
    (h : env.lookup name = some v) :
    evalExpr (k + 1) (.sym name) env st m = some (v, m, []) := by
  simp only [evalExpr]
  rw [h]
  rfl

/-- The value of a closure is the closure itself, and the evaluation of the
closure does not change the automaton. -/
theorem evalExpr_lam (k : Nat) (params : List String) (body : Expr)
    (env : Env) (st : String) (m : Automaton) :
    evalExpr (k + 1) (.lam params body) env st m = some (.func params body env, m, []) := by
  simp only [evalExpr]

/-- The value of an application is the application of the values of its parts. -/
theorem evalExpr_app (n : Nat) (fn arg : Expr) (env : Env) (st : String) (m : Automaton) :
    evalExpr (n + 1) (.app fn arg) env st m =
      Option.bind (evalExpr n fn env st m) fun r =>
        Option.bind (evalExpr n arg env st r.snd.fst) fun r₂ =>
          match r.fst with
          | Value.func params body cenv =>
              evalExpr n body (cenv.merge (Env.ofBindings (params.zip [r₂.fst]))) st r₂.snd.fst
          | _ => none := by
  simp only [evalExpr]
  rfl

/-- The value a name is bound to is the value it is bound to after the
environment is updated with it. -/
theorem Env.lookup_insert : ∀ (env : Env) (name : String) (v : Value),
    (env.insert name v).lookup name = some v
  | .nil, _, _ => by simp [Env.insert, Env.lookup]
  | .cons n' v' r, name, v => by
      by_cases h : n' == name
      · simp [Env.insert, Env.lookup, h]
      · simp [Env.insert, Env.lookup, h, Env.lookup_insert r name v]

/--
The evaluation of the self-application fails at every fuel, when the
environment binds the variable of the self-application to a closure whose body
is the self-application.

The argument is the usual one: the evaluation of the self-application asks for
the value of the variable, which is the closure, and applies it, and the body
of the closure is the self-application again, at a smaller fuel.
-/
theorem evalExpr_selfApp_none (x : String) :
    ∀ (f : Nat) (env : Env) (st : String) (m : Automaton) (cenv : Env),
      env.lookup x = some (.func [x] (.app (.sym x) (.sym x)) cenv) →
      evalExpr f (.app (.sym x) (.sym x)) env st m = none := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind f ih =>
    intro env st m cenv hlook
    cases f with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ k =>
        rw [evalExpr_app]
        have hsym := evalExpr_sym_of_lookup k x (.func [x] (.app (.sym x) (.sym x)) cenv)
          env st m hlook
        rw [hsym, Option.bind_some]
        rw [hsym, Option.bind_some]
        dsimp only
        have hcall :
            (cenv.merge (Env.ofBindings (List.zip [x] [(.func [x] (.app (.sym x) (.sym x)) cenv)])))
              = (cenv.insert x (.func [x] (.app (.sym x) (.sym x)) cenv)) := by
          simp [Env.merge, Env.ofBindings, List.zip, Env.insert]
        rw [hcall]
        have hlookup :
            (cenv.insert x (.func [x] (.app (.sym x) (.sym x)) cenv)).lookup x
              = some (.func [x] (.app (.sym x) (.sym x)) cenv) :=
          Env.lookup_insert cenv x (.func [x] (.app (.sym x) (.sym x)) cenv)
        exact ih (k + 1) (Nat.lt_succ_self (k + 1))
          (cenv.insert x (.func [x] (.app (.sym x) (.sym x)) cenv))
          st m cenv hlookup

/--
The evaluation of the omega term fails at every fuel: the term has no value,
in the unbounded model as well.

The environment of the evaluation does not matter: the term is closed.
-/
theorem evalExpr_omega_none : ∀ (f : Nat) (env : Env) (st : String) (m : Automaton),
    evalExpr f omega env st m = none := by
  intro f
  cases f with
  | zero =>
      intro env st m
      rfl
  | succ n =>
    cases n with
    | zero =>
        intro env st m
        rfl
    | succ k =>
      intro env st m
      simp only [omega]
      rw [evalExpr_app]
      have hlam := evalExpr_lam k [omegaVar] selfApp env st m
      rw [hlam, Option.bind_some]
      rw [hlam, Option.bind_some]
      dsimp only
      have hcall :
          (env.merge (Env.ofBindings (List.zip [omegaVar] [(.func [omegaVar] selfApp env)])))
            = (env.insert omegaVar (.func [omegaVar] selfApp env)) := by
        simp [Env.merge, Env.ofBindings, List.zip, Env.insert]
      rw [hcall]
      have hlookup :
          (env.insert omegaVar (.func [omegaVar] selfApp env)).lookup omegaVar
            = some (.func [omegaVar] selfApp env) :=
        Env.lookup_insert env omegaVar (.func [omegaVar] selfApp env)
      exact evalExpr_selfApp_none omegaVar (k + 1)
        (env.insert omegaVar (.func [omegaVar] selfApp env)) st m env hlookup

/-- The evaluation of the omega term fails at every fuel: the term has no
value, in the unbounded model as well. -/
theorem eval_omega_none : ∀ (f : Nat) (env : Env) (st : String) (m : Automaton),
    evalExpr f omega env st m = none :=
  evalExpr_omega_none

/-- The omega term is not a value of any environment: the evaluation of the
term fails at every fuel. -/
theorem omega_diverges : ∀ (f : Nat) (env : Env) (st : String) (m : Automaton),
    evalExpr f omega env st m = none :=
  evalExpr_omega_none

end

end Quiver
