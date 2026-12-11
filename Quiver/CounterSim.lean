/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Counter

/-!
# The simulation of a counter machine by an encoded Quiver program

This module proves the forward half of the paper's Theorem
"Turing-completeness": the run of the encoded program on the encoded word
accepts exactly when the machine accepts, and rejects exactly when the
machine rejects.

The proof is organised in layers:

* the environment of the matching, and the matching and the evaluation of the
  patterns of the machine;
* the firing of the rules of the machine, which is the step of the machine;
* the closure of the run, which is the computation of the machine;
* the loading of the counters, which reads the input of the program.

The two halves of the theorem are stated at the end of the module.
-/

namespace Quiver

@[expose] public section

/-! ## The environment -/

/--
A recursor for the environment.

The environment is declared in a mutual block with the values, so the `induction`
tactic does not accept it; this recursor plays the same role.
-/
theorem envRec {motive : Quiver.Env → Prop} (nil : motive Quiver.Env.nil)
    (cons : ∀ (n : String) (v : Quiver.Value) (r : Quiver.Env), motive r →
      motive (Quiver.Env.cons n v r)) :
    ∀ env : Quiver.Env, motive env :=
  fun env => match env with
  | .nil => nil
  | .cons n v r => cons n v r (envRec nil cons r)

/--
The binding of a name that is not bound yet wins over the old environment.
-/
theorem Env.lookup_insert_same : ∀ (env : Env) (name : String) (v : Value),
    (env.insert name v).lookup name = some v := by
  intro env
  refine envRec (motive := fun env => ∀ (name : String) (v : Value),
      (env.insert name v).lookup name = some v) ?_ ?_ env
  · intro name v
    simp [Env.insert, Env.lookup]
  · intro n w r ih name v
    by_cases h : n = name
    · simp [Env.insert, Env.lookup, h.symm]
    · simp [Env.insert, Env.lookup, h, ih]

/--
The binding of a name that is not bound yet leaves the other bindings alone.
-/
theorem Env.lookup_insert_ne : ∀ (env : Env) (name name' : String) (v : Value),
    name != name' → (env.insert name v).lookup name' = env.lookup name' := by
  intro env
  refine envRec (motive := fun env => ∀ (name name' : String) (v : Value),
      name != name' → (env.insert name v).lookup name' = env.lookup name') ?_ ?_ env
  · intro name name' v h
    have hne : name ≠ name' := by simpa using h
    simp [Env.insert, Env.lookup, hne]
  · intro n w r ih name name' v h
    have hne : name ≠ name' := by simpa using h
    by_cases hn : n = name'
    · have hn2 : n ≠ name := by
        intro he
        exact hne (he ▸ hn)
      simp [Env.insert, Env.lookup, hn.symm, hn2]
    · by_cases h2 : n = name
      · simp [Env.insert, Env.lookup, h2, hne]
      · simp [Env.insert, Env.lookup, h2, ih name name' v h]

/--
The binding of a name that is not bound yet leaves the other bindings alone.
-/
theorem Env.lookup_insert_ne_prop (env : Env) (name name' : String) (v : Value)
    (h : name ≠ name') : (env.insert name v).lookup name' = env.lookup name' :=
  Env.lookup_insert_ne env name name' v (by simpa using h)

/-! ## The names of the counters -/

/-- The name of a variable of a counter is the name of a variable. -/
theorem counterVarName_isVar (i : Nat) : (counterVarName i).startsWith "$" = true := by
  simp [counterVarName]

/-- The name of a variable of a counter is not the name of a set variable. -/
theorem counterVarName_isNotSetVar (i : Nat) : (counterVarName i).startsWith "%" = false := by
  simp [counterVarName]

/-- The name of a variable of a counter is not the wildcard. -/
theorem counterVarName_ne_underscore (i : Nat) : counterVarName i ≠ "_" := by
  have h1 : (counterVarName i).startsWith "$" = true := counterVarName_isVar i
  have h2 : "_".startsWith "$" = false := by simp
  have h3 : counterVarName i ≠ "_" := by
    intro he
    rw [he] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  simpa using h3

/-- The name of a variable of a counter has a length that gives the index of
the counter away. -/
theorem counterVarName_length (i : Nat) : (counterVarName i).length = i + 2 := by
  show (String.ofList ('$' :: 'c' :: List.replicate i 'x')).length = i + 2
  rw [String.length_ofList]
  simp [List.length_replicate]

/-- Two counters never share the name of their variable. -/
theorem counterVarName_injective (i j : Nat) (h : counterVarName i = counterVarName j) :
    i = j := by
  have hl : (counterVarName i).length = (counterVarName j).length := by rw [h]
  rw [counterVarName_length, counterVarName_length] at hl
  omega

/--
The names of the variables of the counters are the names of the counters
that exist, and nothing else.
-/
theorem mem_counterNamesFrom : ∀ (n i : Nat) (x : String),
    x ∈ counterNamesFrom i n ↔ ∃ j, i ≤ j ∧ j < i + n ∧ x = counterVarName j := by
  intro n
  induction n with
  | zero =>
      intro i x
      constructor
      · intro h
        simp [counterNamesFrom] at h
      · intro h
        obtain ⟨j, hj1, hj2, heq⟩ := h
        omega
  | succ n ih =>
      intro i x
      simp only [counterNamesFrom, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨i, by omega, by omega, h⟩
        · obtain ⟨j, hj1, hj2, rfl⟩ := (ih (i + 1) x).mp h
          exact ⟨j, by omega, by omega, rfl⟩
      · rintro ⟨j, hj1, hj2, rfl⟩
        by_cases h : i < j
        · exact Or.inr ((ih (i + 1) (counterVarName j)).mpr ⟨j, by omega, by omega, rfl⟩)
        · have hj : j = i := by omega
          subst hj
          exact Or.inl rfl

/-- The names of the variables of the counters are all different. -/
theorem counterNamesFrom_nodup : ∀ (n i : Nat), (counterNamesFrom i n).Nodup := by
  intro n
  induction n with
  | zero =>
      intro i
      simp [counterNamesFrom]
  | succ n ih =>
      intro i
      simp only [counterNamesFrom, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨j, hj1, hj2, heq⟩ := (mem_counterNamesFrom n (i + 1) _).mp hmem
        have hij : i = j := counterVarName_injective i j heq
        have hne : j ≠ i := by omega
        exact hne hij.symm
      · exact ih (i + 1)

/-- The names of the variables of the counters of the machine are all
different. -/
theorem counterNames_nodup (M : CounterMachine) : (counterNames M).Nodup :=
  counterNamesFrom_nodup M.counterCount 0

/-- The name of a variable of a counter is never the name of another counter. -/
theorem counterVarName_ne (i j : Nat) (h : i ≠ j) : counterVarName i ≠ counterVarName j := by
  intro heq
  exact h (counterVarName_injective i j heq)

/--
The names of the counters that follow a counter are never the name of that
counter.
-/
theorem counterNamesFrom_ne_head : ∀ (n i : Nat) (x : String),
    x ∈ counterNamesFrom (i + 1) n → x ≠ counterVarName i := by
  intro n i x hx
  obtain ⟨j, hj1, hj2, heq⟩ := (mem_counterNamesFrom n (i + 1) x).mp hx
  intro heq2
  have hij : i = j := counterVarName_injective i j (heq2.symm.trans heq)
  omega

/-! ## The matching of a variable -/

/--
A variable that is not bound yet binds the subject.
-/
theorem matchTerm_sym_var_fresh (x : String) (v : Value) (env : Env)
    (h0 : x ≠ "_") (hx : (x.startsWith "$") = true) (hl : env.lookup x = none) :
    matchTerm (.sym x) v env = some (env.insert x v) := by
  simp [matchTerm, matchSym, h0, hx, matchVariable, hl]

/--
The matching of a pair: the two halves are matched one after the other.
-/
theorem matchTerm_pair : ∀ (l r : Expr) (a b : Value) (env env2 : Env),
    matchTerm l a env = some env2 →
    matchTerm (.pair l r) (.pair a b) env = matchTerm r b env2 := by
  intro l r a b env env2 h
  simp only [matchTerm]
  simp [h]

/--
The matching of a pair fails when the matching of its first half fails.
-/
theorem matchTerm_pair_none : ∀ (l r : Expr) (a b : Value) (env : Env),
    matchTerm l a env = none →
    matchTerm (.pair l r) (.pair a b) env = none := by
  intro l r a b env h
  simp only [matchTerm]
  simp [h]

/--
The matching of an arrow: the two halves are matched one after the other.
-/
theorem matchTerm_arrow : ∀ (l r : Expr) (a b : Value) (env env2 : Env),
    matchTerm l a env = some env2 →
    matchTerm (.arrow l r) (.pair a b) env = matchTerm r b env2 := by
  intro l r a b env env2 h
  simp only [matchTerm]
  simp [h]

/--
The matching of an arrow fails when the matching of its first half fails.
-/
theorem matchTerm_arrow_none : ∀ (l r : Expr) (a b : Value) (env : Env),
    matchTerm l a env = none →
    matchTerm (.arrow l r) (.pair a b) env = none := by
  intro l r a b env h
  simp only [matchTerm]
  simp [h]

/-! ## The environment of the counters -/

/--
Binding the counters of the environment of the pattern does not change the
binding of a name that is not one of the counters.
-/
theorem counterEnvOn_lookup_notin : ∀ (names : List String) (cs : List Nat) (env : Env)
    (x : String),
    names.length = cs.length → x ∉ names →
    (counterEnvOn names cs env).lookup x = env.lookup x := by
  intro names cs env x
  induction names generalizing cs env x with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hx
          simp [counterEnvOn]
      | cons c cs' =>
          intro hlen hx
          have h := hlen
          simp at h
  | cons y names ih =>
      cases cs with
      | nil =>
          intro hlen hx
          have h := hlen
          simp at h
      | cons d cs' =>
          intro hlen hx
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hx' : x ∉ names := by
            intro hmem
            exact hx (by simp [hmem])
          have hne : y ≠ x := by
            intro heq
            exact hx (by simp [heq])
          have h := ih cs' (env.insert y (.int (Int.ofNat d))) x hlen' hx'
          rw [Env.lookup_insert_ne_prop env y x (.int (Int.ofNat d)) hne] at h
          simp only [counterEnvOn]
          exact h

/--
Binding the counters of the environment of the pattern does not change the
binding of a name that is not one of the counters.
-/
theorem counterEnvOn_lookup_ne : ∀ (names : List String) (cs : List Nat) (env : Env)
    (x : String) (v : Value),
    names.length = cs.length →
    x ∉ names →
    env.lookup x = some v →
    (counterEnvOn names cs env).lookup x = some v := by
  intro names cs env x v
  induction names generalizing cs env x v with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hx hlookup
          simp [counterEnvOn, hlookup]
      | cons c cs' =>
          intro hlen hx hlookup
          have h := hlen
          simp at h
  | cons y names ih =>
      cases cs with
      | nil =>
          intro hlen hx hlookup
          have h := hlen
          simp at h
      | cons d cs' =>
          intro hlen hx hlookup
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hx' : x ∉ names := by
            intro hmem
            exact hx (by simp [hmem])
          have hne : y ≠ x := by
            intro heq
            exact hx (by simp [heq])
          have hlookup' : (env.insert y (.int (Int.ofNat d))).lookup x = some v := by
            rw [Env.lookup_insert_ne_prop env y x (.int (Int.ofNat d)) hne]
            exact hlookup
          have h := ih cs' (env.insert y (.int (Int.ofNat d))) x v hlen' hx' hlookup'
          simp only [counterEnvOn]
          exact h

/--
The environment of the counters binds the counter at the given position to
its own value.
-/
theorem counterEnvOn_lookup : ∀ (names : List String) (cs : List Nat) (env : Env),
    names.length = cs.length → names.Nodup →
    ∀ (i : Nat) (x : String) (c : Nat),
      nth names i = some x → nth cs i = some c →
      (counterEnvOn names cs env).lookup x = some (.int (Int.ofNat c)) := by
  intro names cs env
  induction names generalizing cs env with
  | nil =>
      intro hlen hnodup i x c h1 h2
      simp [nth] at h1
  | cons y names ih =>
      cases cs with
      | nil =>
          intro hlen hnodup i x c h1 h2
          simp [nth] at h2
      | cons d cs' =>
          intro hlen hnodup i x c h1 h2
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hy : y ∉ names := List.nodup_cons.mp hnodup |>.1
          cases i with
          | zero =>
              simp only [nth] at h1 h2
              have hx : x = y := Option.some.inj h1.symm
              have hc : c = d := Option.some.inj h2.symm
              rw [hx, hc]
              have hlookup : (env.insert y (.int (Int.ofNat d))).lookup y
                  = some (.int (Int.ofNat d)) := Env.lookup_insert_same _ _ _
              have h := counterEnvOn_lookup_ne names cs' (env.insert y (.int (Int.ofNat d)))
                y (.int (Int.ofNat d)) hlen' hy hlookup
              simp only [counterEnvOn]
              exact h
          | succ i =>
              simp only [nth] at h1 h2
              have h := ih cs' (env.insert y (.int (Int.ofNat d))) hlen' hnodup' i x c h1 h2
              simp only [counterEnvOn]
              exact h

/--
The environment of the counters binds nothing to the name of the machine.
-/
theorem counterEnv_lookup_machine : ∀ (names : List String) (cs : List Nat),
    names.length = cs.length → machineName ∉ names →
    (counterEnv names cs).lookup machineName = none := by
  intro names cs hlen hnotin
  have h := counterEnvOn_lookup_notin names cs Env.nil machineName hlen hnotin
  simpa [counterEnv, Env.lookup] using h

/--
The name of the machine is never the name of one of the counters of the
machine.
-/
theorem machineName_not_mem_counterNames (M : CounterMachine) :
    machineName ∉ counterNames M := by
  intro hmem
  obtain ⟨j, hj1, hj2, heq⟩ :=
    (mem_counterNamesFrom M.counterCount 0 machineName).mp hmem
  have : counterVarName j = machineName := heq.symm
  have h1 : (counterVarName j).startsWith "$" = true := counterVarName_isVar j
  rw [this] at h1
  have h2 : machineName.startsWith "$" = false := by simp [machineName]
  exact Bool.noConfusion (h1.symm.trans h2)

/-! ## The matching of the pattern of the counters -/

/--
The matching of the pattern of the counters binds every counter to its own
variable.
-/
theorem matchTerm_counterPattern : ∀ (names : List String) (cs : List Nat) (env : Env),
    names.length = cs.length →
    names.Nodup →
    (∀ x ∈ names, x ≠ "_" ∧ (x.startsWith "$") = true) →
    (∀ x ∈ names, env.lookup x = none) →
    matchTerm (counterPattern names) (counterValue cs) env
      = some (counterEnvOn names cs env) := by
  intro names cs env
  induction names generalizing cs env with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hnodup hvar hfree
          simp [counterPattern, counterValue, counterEnvOn, matchTerm, matchInt]
      | cons c cs' =>
          intro hlen hnodup hvar hfree
          have h := hlen
          simp at h
  | cons x names ih =>
      cases cs with
      | nil =>
          intro hlen hnodup hvar hfree
          have h := hlen
          simp at h
      | cons c cs' =>
          intro hlen hnodup hvar hfree
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hvar' : ∀ z ∈ names, z ≠ "_" ∧ (z.startsWith "$") = true := by
            intro z hz
            exact hvar z (by simp [hz])
          have hfree' : ∀ z ∈ names, (env.insert x (.int (Int.ofNat c))).lookup z = none := by
            intro z hz
            rw [Env.lookup_insert_ne_prop env x z (.int (Int.ofNat c))]
            · exact hfree z (by simp [hz])
            · intro heq
              exact hxnotin (heq.symm ▸ hz)
          have hx : x ≠ "_" ∧ (x.startsWith "$") = true := hvar x (by simp)
          have hfreex : env.lookup x = none := hfree x (by simp)
          have hmatch : matchTerm (.sym x) (.int (Int.ofNat c)) env
              = some (env.insert x (.int (Int.ofNat c))) :=
            matchTerm_sym_var_fresh _ _ _ hx.1 hx.2 hfreex
          have hrest := ih cs' (env.insert x (.int (Int.ofNat c))) hlen' hnodup' hvar' hfree'
          simp only [counterPattern, counterValue, counterEnvOn]
          rw [matchTerm_pair _ _ _ _ _ _ hmatch]
          exact hrest

/-! ## The evaluation of the patterns -/

/--
The evaluation of a variable that is bound in the environment.

The budget `f` must be positive.
-/
theorem evalExpr_sym_lookup (f : Nat) (x : String) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) (v : Value) (h : env.lookup x = some v) :
    evalExpr f (.sym x) env st m = some (v, m, []) := by
  cases f with
  | zero => omega
  | succ f => simp [evalExpr, h]

/-- The evaluation of a variable that is not bound in the environment. -/
theorem evalExpr_sym_none (f : Nat) (x : String) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) (h : env.lookup x = none) :
    evalExpr f (.sym x) env st m = some (.symbolOf x, m, []) := by
  cases f with
  | zero => omega
  | succ f => simp [evalExpr, h]

/-- The evaluation of an integer literal. -/
theorem evalExpr_int (f : Nat) (k : Int) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) :
    evalExpr f (.int k) env st m = some (.int k, m, []) := by
  cases f with
  | zero => omega
  | succ f => simp [evalExpr]

/-- The evaluation of the internal marker. -/
theorem evalExpr_epsilon (f : Nat) (env : Env) (st : String) (m : Automaton) (hf : 1 ≤ f) :
    evalExpr f .epsilon env st m = some (.symbol (.internal), m, []) := by
  cases f with
  | zero => omega
  | succ f => simp [evalExpr]

/-- The evaluation of the wildcard. -/
theorem evalExpr_wildcard (f : Nat) (env : Env) (st : String) (m : Automaton) (hf : 1 ≤ f) :
    evalExpr f .wildcard env st m = some (.symbolOf "_", m, []) := by
  cases f with
  | zero => omega
  | succ f => simp [evalExpr]

/--
The evaluation of a pair: the two halves are evaluated with one unit less of
budget each, and the two are evaluated in order.
-/
theorem evalExpr_pair (f : Nat) (l r : Expr) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) (vl vr : Value) (m1 m2 : Automaton) (tr1 tr2 : Trace)
    (hl : evalExpr (f - 1) l env st m = some (vl, m1, tr1))
    (hr : evalExpr (f - 1) r env st m1 = some (vr, m2, tr2)) :
    evalExpr f (.pair l r) env st m = some (.pair vl vr, m2, tr1 ++ tr2) := by
  cases f with
  | zero => omega
  | succ f =>
      simp only [Nat.succ_sub_one] at hl hr
      simp [evalExpr, hl, hr]

/-- The evaluation of a sum. -/
theorem evalExpr_plus (f : Nat) (l r : Expr) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) (n1 n2 : Int) (m1 m2 : Automaton) (tr1 tr2 : Trace)
    (hl : evalExpr (f - 1) l env st m = some (.int n1, m1, tr1))
    (hr : evalExpr (f - 1) r env st m1 = some (.int n2, m2, tr2)) :
    evalExpr f (.plus l r) env st m = some (.int (n1 + n2), m2, tr1 ++ tr2) := by
  cases f with
  | zero => omega
  | succ f =>
      simp only [Nat.succ_sub_one] at hl hr
      simp [evalExpr, hl, hr, Value.asInt]

/-- The evaluation of an arrow. -/
theorem evalExpr_arrow (f : Nat) (l r : Expr) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) (vl vr : Value) (m1 m2 : Automaton) (tr1 tr2 : Trace)
    (hl : evalExpr (f - 1) l env st m = some (vl, m1, tr1))
    (hr : evalExpr (f - 1) r env st m1 = some (vr, m2, tr2)) :
    evalExpr f (.arrow l r) env st m = some (.pair vl vr, m2, tr1 ++ tr2) := by
  cases f with
  | zero => omega
  | succ f =>
      simp only [Nat.succ_sub_one] at hl hr
      simp [evalExpr, hl, hr]

/--
The evaluation of the pattern of the counters gives the value of the counters.

The budget is `b + names.length + 1`: the pattern is a chain of pairs, and
every level of the chain consumes one unit of it.
-/
theorem eval_counterPattern : ∀ (b : Nat) (names : List String) (cs : List Nat) (env : Env)
    (st : String) (m : Automaton),
    names.length = cs.length → names.Nodup →
    evalExpr (b + names.length + 1) (counterPattern names) (counterEnvOn names cs env) st m
      = some (counterValue cs, m, []) := by
  intro b names cs env st m
  induction names generalizing env cs b with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hnodup
          simp [counterPattern, counterValue, counterEnvOn, evalExpr]
      | cons c cs' =>
          intro hlen hnodup
          have h := hlen
          simp at h
  | cons x names ih =>
      cases cs with
      | nil =>
          intro hlen hnodup
          have h := hlen
          simp at h
      | cons c cs' =>
          intro hlen hnodup
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hlookup : (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c)))).lookup x
              = some (.int (Int.ofNat c)) := by
            have h := counterEnvOn_lookup_ne names cs' (env.insert x (.int (Int.ofNat c)))
              x (.int (Int.ofNat c)) hlen' hxnotin (Env.lookup_insert_same _ _ _)
            exact h
          have hlen'' : (x :: names).length = names.length + 1 := by simp
          have hf1 : (b + (x :: names).length + 1) - 1 = b + names.length + 1 := by omega
          have hsym : evalExpr ((b + (x :: names).length + 1) - 1) (.sym x)
                (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c)))) st m
              = some (.int (Int.ofNat c), m, []) := by
            rw [hf1]
            exact evalExpr_sym_lookup _ _ _ _ _ (by omega) _ hlookup
          have hrest : evalExpr ((b + (x :: names).length + 1) - 1) (counterPattern names)
                (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c)))) st m
              = some (counterValue cs', m, []) := by
            rw [hf1]
            exact ih b cs' (env.insert x (.int (Int.ofNat c))) hlen' hnodup'
          have hpair := evalExpr_pair (b + (x :: names).length + 1)
            (.sym x) (counterPattern names)
            (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c)))) st m
            (by omega) (.int (Int.ofNat c)) (counterValue cs') m m [] []
            hsym hrest
          simpa only [counterPattern, counterValue, List.length_cons, counterEnvOn,
            List.append_nil] using hpair

/-! ## The update of a counter -/

/-- The difference of two natural numbers, as an integer. -/
theorem int_natCast_sub (a b : Nat) (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b :=
  Int.ofNat_sub h

/-- The sum of a natural number and the difference of two natural numbers. -/
theorem int_add_sub (ca k : Nat) (d : Int) (h : d = Int.ofNat k - Int.ofNat ca) :
    Int.ofNat ca + d = Int.ofNat k := by
  rw [h]
  omega

/--
The evaluation of the expression that updates a counter gives the value of
the counters with that counter changed.

The budget is `b + names.length + 2`: the expression that updates the first
counter is a sum, and the sum costs one more unit than the chain of pairs.
-/
theorem eval_counterUpdate : ∀ (b : Nat) (names : List String) (cs : List Nat) (env : Env)
    (c : Nat) (k : Nat) (d : Int) (st : String) (m : Automaton),
    names.length = cs.length → names.Nodup →
    d = Int.ofNat k - Int.ofNat (counterAt cs c) →
    evalExpr (b + names.length + 2) (counterUpdate names c d) (counterEnvOn names cs env) st m
      = some (counterValue (counterSet cs c k), m, []) := by
  intro b names cs env c k d st m
  induction names generalizing d k c env cs b with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hnodup hdk
          simp [counterUpdate, counterValue, counterSet, counterEnvOn, evalExpr]
      | cons c cs' =>
          intro hlen hnodup hdk
          have h := hlen
          simp at h
  | cons x names ih =>
      cases cs with
      | nil =>
          intro hlen hnodup hdk
          have h := hlen
          simp at h
      | cons c0 cs' =>
          intro hlen hnodup hdk
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hlookup : (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))).lookup x
              = some (.int (Int.ofNat c0)) := by
            have h := counterEnvOn_lookup_ne names cs' (env.insert x (.int (Int.ofNat c0)))
              x (.int (Int.ofNat c0)) hlen' hxnotin (Env.lookup_insert_same _ _ _)
            exact h
          have hlen'' : (x :: names).length = names.length + 1 := by simp
          cases c with
          | zero =>
              have hf1 : (b + (x :: names).length + 2) - 1 = b + names.length + 2 := by omega
              have hf2 : (b + names.length + 2) - 1 = b + names.length + 1 := by omega
              have hf3 : (b + 1) + names.length + 1 = b + names.length + 2 := by omega
              have hsym : evalExpr ((b + names.length + 2) - 1) (.sym x)
                    (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                  = some (.int (Int.ofNat c0), m, []) := by
                rw [hf2]
                exact evalExpr_sym_lookup _ _ _ _ _ (by omega) _ hlookup
              have hint : evalExpr ((b + names.length + 2) - 1) (.int d)
                    (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                  = some (.int d, m, []) := by
                rw [hf2]
                exact evalExpr_int _ _ _ _ _ (by omega)
              have hplus : evalExpr (b + names.length + 2) (.plus (.sym x) (.int d))
                    (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                  = some (.int (Int.ofNat c0 + d), m, []) :=
                evalExpr_plus (b + names.length + 2)
                  (.sym x) (.int d)
                  (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                  (by omega) (Int.ofNat c0) d m m [] [] hsym hint
              have hpat : evalExpr (b + names.length + 2) (counterPattern names)
                    (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                  = some (counterValue cs', m, []) := by
                have h := eval_counterPattern (b + 1) names cs'
                  (env.insert x (.int (Int.ofNat c0))) st m hlen' hnodup'
                rw [hf3] at h
                exact h
              have hpair := evalExpr_pair (b + (x :: names).length + 2)
                (.plus (.sym x) (.int d)) (counterPattern names)
                (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                (by omega) (.int (Int.ofNat c0 + d)) (counterValue cs') m m [] []
                (by rw [hf1]; exact hplus)
                (by rw [hf1]; exact hpat)
              have hdk' : d = Int.ofNat k - Int.ofNat (counterAt (c0 :: cs') 0) := hdk
              have hat : counterAt (c0 :: cs') 0 = c0 := rfl
              rw [hat] at hdk'
              have hsum : Int.ofNat c0 + d = Int.ofNat k := int_add_sub c0 k d hdk'
              rw [hsum] at hpair
              simpa only [counterUpdate, counterUpdateHead, counterValue, counterSet,
                List.length_cons, counterEnvOn, List.append_nil] using hpair
          | succ c =>
              have hf1 : (b + (x :: names).length + 2) - 1 = b + names.length + 2 := by omega
              have hpair := evalExpr_pair (b + (x :: names).length + 2)
                (.sym x) (counterUpdate names c d)
                (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c0)))) st m
                (by omega) (.int (Int.ofNat c0)) (counterValue (counterSet cs' c k)) m m [] []
                (by
                  rw [hf1]
                  exact evalExpr_sym_lookup _ _ _ _ _ (by omega) _ hlookup)
                (by
                  rw [hf1]
                  exact ih b cs' (env.insert x (.int (Int.ofNat c0))) c k d hlen' hnodup' hdk)
              simpa only [counterUpdate, counterValue, counterSet, List.length_cons, counterEnvOn,
                List.append_nil] using hpair

/-! ## The names of the counters -/

/-- The number of names of the counters. -/
theorem counterNamesFrom_length : ∀ (n i : Nat), (counterNamesFrom i n).length = n := by
  intro n
  induction n with
  | zero =>
      intro i
      simp [counterNamesFrom]
  | succ n ih =>
      intro i
      simp [counterNamesFrom, ih]

/-- The number of names of the counters of the machine. -/
theorem counterNames_length (M : CounterMachine) : (counterNames M).length = M.counterCount :=
  counterNamesFrom_length M.counterCount 0

/-- Every name of a counter of the machine is the name of a variable. -/
theorem counterNames_var (M : CounterMachine) : ∀ x ∈ counterNames M,
    x ≠ "_" ∧ (x.startsWith "$") = true := by
  intro x hx
  obtain ⟨j, hj1, hj2, heq⟩ := (mem_counterNamesFrom M.counterCount 0 x).mp hx
  rw [heq]
  exact ⟨counterVarName_ne_underscore j, counterVarName_isVar j⟩

/-- The name of the machine is not the name of any counter of the machine. -/
theorem machineName_ne_counterVarName (j : Nat) :
    machineName ≠ counterVarName j := by
  intro heq
  have h1 : (counterVarName j).startsWith "$" = true := counterVarName_isVar j
  rw [← heq] at h1
  have h2 : machineName.startsWith "$" = false := by simp [machineName]
  exact Bool.noConfusion (h1.symm.trans h2)

/-! ## The update of the counters -/

/-- Setting a counter that is zero to zero changes nothing. -/
theorem counterSet_zero : ∀ (cs : List Nat) (c : Nat),
    counterAt cs c = 0 → counterSet cs c 0 = cs := by
  intro cs
  induction cs with
  | nil =>
      intro c h
      cases c <;> rfl
  | cons d cs ih =>
      intro c h
      cases c with
      | zero =>
          have h' : d = 0 := h
          subst h'
          rfl
      | succ c =>
          show d :: counterSet cs c 0 = d :: cs
          exact congrArg (fun l => d :: l) (ih c h)

/-! ## The matching of a pattern whose variables are already bound -/

/-- The matching of a variable against the value it is bound to succeeds. -/
theorem matchVariable_int (name : String) (v : Int) (env : Env)
    (h : env.lookup name = some (.int v)) :
    matchVariable name (.int v) env = some env := by
  simp only [matchVariable]
  rw [h]
  simp [valueEqFull, valueEq]

/--
The matching of the pattern of the counters against the value of the counters,
when the environment already binds every counter to its own value: the match
succeeds and leaves the environment alone.
-/
theorem matchTerm_counterPattern_bound : ∀ (names : List String) (cs : List Nat) (env : Env),
    names.length = cs.length → names.Nodup →
    (∀ x ∈ names, x ≠ "_" ∧ (x.startsWith "$") = true) →
    matchTerm (counterPattern names) (counterValue cs) (counterEnvOn names cs env)
      = some (counterEnvOn names cs env) := by
  intro names cs env
  induction names generalizing env cs with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hnodup hvar
          simp [counterPattern, counterValue, counterEnvOn, matchTerm, matchInt]
      | cons c cs' =>
          intro hlen hnodup hvar
          have h := hlen
          simp at h
  | cons x names ih =>
      cases cs with
      | nil =>
          intro hlen hnodup hvar
          have h := hlen
          simp at h
      | cons c cs' =>
          intro hlen hnodup hvar
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hvar' : ∀ z ∈ names, z ≠ "_" ∧ (z.startsWith "$") = true := by
            intro z hz
            exact hvar z (by simp [hz])
          have hlookup : (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c)))).lookup x
              = some (.int (Int.ofNat c)) := by
            have h := counterEnvOn_lookup_ne names cs' (env.insert x (.int (Int.ofNat c)))
              x (.int (Int.ofNat c)) hlen' hxnotin (Env.lookup_insert_same _ _ _)
            exact h
          simp only [Int.ofNat_eq_natCast] at hlookup
          have hx : x ≠ "_" ∧ (x.startsWith "$") = true := hvar x (by simp)
          have hmatch : matchTerm (.sym x) (.int (Int.ofNat c))
                (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c))))
              = some (counterEnvOn names cs' (env.insert x (.int (Int.ofNat c)))) := by
            simp only [matchTerm, matchSym]
            simp [hx.1, hx.2]
            exact matchVariable_int x _ _ hlookup
          have hrest := ih cs' (env.insert x (.int (Int.ofNat c))) hlen' hnodup' hvar'
          simp only [counterPattern, counterValue, counterEnvOn]
          rw [matchTerm_pair _ _ _ _ _ _ hmatch]
          exact hrest

/-- The matching of a variable against the value it is bound to succeeds. -/
theorem matchVariable_int' (name : String) (c : Nat) (env : Env)
    (h : env.lookup name = some (.int (Int.ofNat c))) :
    matchVariable name (.int (Int.ofNat c)) env = some env :=
  matchVariable_int name (Int.ofNat c) env h

/-! ## The matching of the patterns of a configuration -/

/-- An integer literal matches an integer literal when the two are the same. -/
theorem matchInt_ofNat (j s : Nat) (env : Env) :
    matchInt (Int.ofNat j) (.int (Int.ofNat s)) env = if j = s then some env else none := by
  simp [matchInt, Int.ofNat_inj]

/-- An integer literal matches an integer literal when the two are the same. -/
theorem matchTerm_int_ofNat (j s : Nat) (env : Env) :
    matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat s)) env = if j = s then some env else none := by
  simp [matchTerm, matchInt, Int.ofNat_inj]

/-- The literal zero matches an integer literal when the two are the same. -/
theorem matchTerm_int_zero (s : Nat) (env : Env) :
    matchTerm (.int 0) (.int (Int.ofNat s)) env = if 0 = s then some env else none := by
  have h2 : matchTerm (.int (Int.ofNat 0)) (.int (Int.ofNat s)) env
      = if 0 = s then some env else none := matchTerm_int_ofNat 0 s env
  exact h2

/--
The matching of the pattern of the counters with the counter at the given
position tested against the literal zero.

The match succeeds exactly when the counter at that position is zero; the
counters that follow it are bound to their own variables, and the tested one
is left alone.
-/
theorem matchTerm_counterZeroPattern : ∀ (names : List String) (cs : List Nat) (c : Nat)
    (env : Env),
    names.length = cs.length → names.Nodup →
    (∀ x ∈ names, x ≠ "_" ∧ (x.startsWith "$") = true) →
    (∀ x ∈ names, env.lookup x = none) →
    matchTerm (counterZeroPattern names c) (counterValue cs) env =
      if counterAt cs c = 0 then some (counterZeroEnvOn names cs c env) else none := by
  intro names
  induction names with
  | nil =>
      intro cs c env hlen hnodup hvar hfree
      cases cs with
      | nil =>
          simp [counterZeroPattern, counterValue, counterZeroEnvOn, counterAt, matchTerm, matchInt]
      | cons d cs' =>
          have h := hlen
          simp at h
  | cons x names ih =>
      intro cs c env hlen hnodup hvar hfree
      cases cs with
      | nil =>
          have h := hlen
          simp at h
      | cons d cs' =>
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hvar' : ∀ z ∈ names, z ≠ "_" ∧ (z.startsWith "$") = true := by
            intro z hz
            exact hvar z (by simp [hz])
          have hfreeNames : ∀ z ∈ names, env.lookup z = none := by
            intro z hz
            exact hfree z (by simp [hz])
          have hfree' : ∀ z ∈ names, (env.insert x (.int (Int.ofNat d))).lookup z = none := by
            intro z hz
            rw [Env.lookup_insert_ne_prop env x z (.int (Int.ofNat d))]
            · exact hfreeNames z hz
            · intro heq
              exact hxnotin (heq.symm ▸ hz)
          have hx : x ≠ "_" ∧ (x.startsWith "$") = true := hvar x (by simp)
          have hfreex : env.lookup x = none := hfree x (by simp)
          cases c with
          | zero =>
              by_cases hd : d = 0
              · have hlit : matchTerm (.int 0) (.int (Int.ofNat d)) env = some env := by
                  rw [matchTerm_int_zero]
                  simp [hd]
                have hrest : matchTerm (counterPattern names) (counterValue cs') env
                    = some (counterEnvOn names cs' env) :=
                  matchTerm_counterPattern names cs' env hlen' hnodup' hvar' hfreeNames
                have henv : counterZeroEnvOn (x :: names) (d :: cs') 0 env
                    = counterEnvOn names cs' env := rfl
                have hat : counterAt (d :: cs') 0 = d := rfl
                simp only [counterZeroPattern, counterZeroHead, counterValue]
                rw [matchTerm_pair _ _ _ _ _ _ hlit]
                rw [hrest, hat, henv]
                simp [hd]
              · have hlit : matchTerm (.int 0) (.int (Int.ofNat d)) env = none := by
                  rw [matchTerm_int_zero]
                  have hne : ¬ (0 = d) := by omega
                  simp [hne]
                have hat : counterAt (d :: cs') 0 = d := rfl
                simp only [counterZeroPattern, counterZeroHead, counterValue]
                rw [matchTerm_pair_none _ _ _ _ _ hlit]
                rw [hat]
                simp [hd]
          | succ c =>
              have hmatch : matchTerm (.sym x) (.int (Int.ofNat d)) env
                  = some (env.insert x (.int (Int.ofNat d))) :=
                matchTerm_sym_var_fresh _ _ _ hx.1 hx.2 hfreex
              have hrest := ih cs' c (env.insert x (.int (Int.ofNat d))) hlen' hnodup' hvar' hfree'
              have hzero : counterAt (d :: cs') (c + 1) = counterAt cs' c := rfl
              have henv : counterZeroEnvOn (x :: names) (d :: cs') (c + 1) env
                  = counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d))) := rfl
              simp only [counterZeroPattern, counterValue]
              rw [matchTerm_pair _ _ _ _ _ _ hmatch]
              rw [hrest, henv, hzero]

/--
The matching of the pattern of a configuration: it succeeds exactly when the
instruction of the configuration is the one the pattern names.
-/
theorem matchTerm_configPattern (M : CounterMachine) (j : Nat) (σ : Config) (env : Env)
    (hlen : σ.counters.length = M.counterCount)
    (hfree : ∀ x ∈ counterNames M, env.lookup x = none) :
    matchTerm (configPattern M j) (configValue σ) env =
      if σ.state = j then some (counterEnvOn (counterNames M) σ.counters env) else none := by
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have hvar : ∀ x ∈ counterNames M, x ≠ "_" ∧ (x.startsWith "$") = true := counterNames_var M
  have hcs : (counterNames M).length = σ.counters.length :=
    (counterNames_length M).trans hlen.symm
  by_cases h : j = σ.state
  · have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state)) env = some env := by
      rw [matchTerm_int_ofNat]
      simp [h]
    have hrest : matchTerm (counterPattern (counterNames M)) (counterValue σ.counters) env
        = some (counterEnvOn (counterNames M) σ.counters env) :=
      matchTerm_counterPattern (counterNames M) σ.counters env hcs hnodup hvar hfree
    simp only [configPattern, configValue]
    rw [matchTerm_pair _ _ _ _ _ _ hlit]
    rw [hrest]
    simp [h]
  · have h' : ¬ (σ.state = j) := fun hh => h hh.symm
    have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state)) env = none := by
      rw [matchTerm_int_ofNat]
      have hne : ¬ (j = σ.state) := h
      simp [hne]
    simp only [configPattern, configValue]
    rw [matchTerm_pair_none _ _ _ _ _ hlit]
    simp [h']

/--
The matching of the pattern of a configuration with the counter at the given
position tested against the literal zero: it succeeds exactly when the
instruction is the one the pattern names and the counter is zero.
-/
theorem matchTerm_configZeroPattern (M : CounterMachine) (j c : Nat) (σ : Config) (env : Env)
    (hlen : σ.counters.length = M.counterCount)
    (hfree : ∀ x ∈ counterNames M, env.lookup x = none) :
    matchTerm (configZeroPattern M j c) (configValue σ) env =
      if σ.state = j then
        (if counterAt σ.counters c = 0 then
          some (counterZeroEnvOn (counterNames M) σ.counters c env) else none)
      else none := by
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have hvar : ∀ x ∈ counterNames M, x ≠ "_" ∧ (x.startsWith "$") = true := counterNames_var M
  have hcs : (counterNames M).length = σ.counters.length :=
    (counterNames_length M).trans hlen.symm
  by_cases h : j = σ.state
  · have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state)) env = some env := by
      rw [matchTerm_int_ofNat]
      simp [h]
    have hrest : matchTerm (counterZeroPattern (counterNames M) c) (counterValue σ.counters) env
        = if counterAt σ.counters c = 0 then
            some (counterZeroEnvOn (counterNames M) σ.counters c env) else none :=
      matchTerm_counterZeroPattern (counterNames M) σ.counters c env hcs hnodup hvar hfree
    simp only [configZeroPattern, configValue]
    rw [matchTerm_pair _ _ _ _ _ _ hlit]
    rw [hrest]
    simp [h]
  · have h' : ¬ (σ.state = j) := fun hh => h hh.symm
    have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state)) env = none := by
      rw [matchTerm_int_ofNat]
      have hne : ¬ (j = σ.state) := h
      simp [hne]
    simp only [configZeroPattern, configValue]
    rw [matchTerm_pair_none _ _ _ _ _ hlit]
    simp [h']

/-! ## The environment of the zero test -/

/--
Binding the counters that the zero test does not test leaves the other
bindings alone.
-/
theorem counterZeroEnvOn_lookup_notin : ∀ (names : List String) (cs : List Nat) (c : Nat)
    (env : Env) (x : String),
    names.length = cs.length → x ∉ names →
    (counterZeroEnvOn names cs c env).lookup x = env.lookup x := by
  intro names
  induction names with
  | nil =>
      intro cs c env x hlen hx
      cases cs with
      | nil =>
          simp [counterZeroEnvOn]
      | cons d cs' =>
          have h := hlen
          simp at h
  | cons y names ih =>
      intro cs c env x hlen hx
      cases cs with
      | nil =>
          have h := hlen
          simp at h
      | cons d cs' =>
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hx' : x ∉ names := by
            intro hmem
            exact hx (by simp [hmem])
          cases c with
          | zero =>
              have h := counterEnvOn_lookup_notin names cs' env x hlen' hx'
              have heq : counterZeroEnvOn (y :: names) (d :: cs') 0 env
                  = counterEnvOn names cs' env := rfl
              rw [heq]
              exact h
          | succ c =>
              have hne : y ≠ x := by
                intro heq
                exact hx (by simp [heq])
              have hbase : (env.insert y (.int (Int.ofNat d))).lookup x = env.lookup x :=
                Env.lookup_insert_ne_prop env y x (.int (Int.ofNat d)) hne
              have hrec := ih cs' c (env.insert y (.int (Int.ofNat d))) x hlen' hx'
              have heq : counterZeroEnvOn (y :: names) (d :: cs') (c + 1) env
                  = counterZeroEnvOn names cs' c (env.insert y (.int (Int.ofNat d))) := rfl
              rw [heq, hrec, hbase]

/-! ## The evaluation of the patterns of the machine -/

/-- The value of the pattern of the internal transition of the machine, for a
given payload. -/
def machinePatternValue' (i : Nat) (v : Value) : Value :=
  .pair (.pair (.symbol (.symbol "m")) (.symbol .internal))
    (.pair (.symbol (.symbol "_")) (.pair (.int (Int.ofNat i)) v))

/-- The value of the pattern of the internal transition of the machine. -/
def machinePatternValue (i : Nat) (cs : List Nat) : Value :=
  machinePatternValue' i (counterValue cs)

/-- The value of the term of the internal transition of the machine. -/
def machineTermValue (dst : String) (v : Value) : Value :=
  .pair (.pair (.symbol (.symbol "m")) (.symbol .internal))
    (.pair (.symbol (.symbol dst)) v)

/-- The evaluation of the pattern of a configuration. -/
theorem eval_configPattern (M : CounterMachine) (i : Nat) (cs : List Nat) (env : Env)
    (st : String) (m : Automaton) (b : Nat)
    (hlen : (counterNames M).length = cs.length) :
    evalExpr (b + (counterNames M).length + 2) (configPattern M i)
      (counterEnvOn (counterNames M) cs env) st m
      = some (.pair (.int (Int.ofNat i)) (counterValue cs), m, []) := by
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have h1 : evalExpr ((b + (counterNames M).length + 2) - 1) (.int (Int.ofNat i))
      (counterEnvOn (counterNames M) cs env) st m = some (.int (Int.ofNat i), m, []) :=
    evalExpr_int _ _ _ _ _ (by omega)
  have h2 : evalExpr ((b + (counterNames M).length + 2) - 1) (counterPattern (counterNames M))
      (counterEnvOn (counterNames M) cs env) st m = some (counterValue cs, m, []) := by
    have h := eval_counterPattern b (counterNames M) cs env st m hlen hnodup
    have h' : b + (counterNames M).length + 1 = (b + (counterNames M).length + 2) - 1 := by
      omega
    rw [h'] at h
    exact h
  have hp := evalExpr_pair (b + (counterNames M).length + 2)
    (.int (Int.ofNat i)) (counterPattern (counterNames M))
    (counterEnvOn (counterNames M) cs env) st m (by omega)
    (.int (Int.ofNat i)) (counterValue cs) m m [] [] h1 h2
  simpa only [configPattern, List.nil_append] using hp

/--
The evaluation of the pattern of the counters with the counter at the given
position tested against the literal zero.

The tested counter is the literal zero, and the other ones are bound to their
own variables, so that the evaluation rebuilds the value of the counters.
-/
theorem eval_counterZeroPattern : ∀ (b : Nat) (names : List String) (cs : List Nat) (c : Nat)
    (env : Env) (st : String) (m : Automaton),
    names.length = cs.length → names.Nodup → counterAt cs c = 0 →
    evalExpr (b + names.length + 1) (counterZeroPattern names c)
      (counterZeroEnvOn names cs c env) st m
      = some (counterValue (counterSet cs c 0), m, []) := by
  intro b names cs c env st m
  induction names generalizing env c cs b with
  | nil =>
      cases cs with
      | nil =>
          intro hlen hnodup hzero
          have h1 : evalExpr (b + ([] : List String).length + 1) (.int 0) env st m
              = some (.int 0, m, []) := evalExpr_int _ _ _ _ _ (by omega)
          simp only [counterZeroPattern, counterSet, counterValue]
          exact h1
      | cons d cs' =>
          intro hlen hnodup hzero
          have h := hlen
          simp at h
  | cons x names ih =>
      cases cs with
      | nil =>
          intro hlen hnodup hzero
          have h := hlen
          simp at h
      | cons d cs' =>
          intro hlen hnodup hzero
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hlen'' : (x :: names).length = names.length + 1 := by simp
          cases c with
          | zero =>
              have h1 : evalExpr ((b + (x :: names).length + 1) - 1) (.int 0)
                  (counterEnvOn names cs' env) st m = some (.int 0, m, []) :=
                evalExpr_int _ _ _ _ _ (by omega)
              have h2 : evalExpr ((b + (x :: names).length + 1) - 1) (counterPattern names)
                  (counterEnvOn names cs' env) st m = some (counterValue cs', m, []) := by
                have h := eval_counterPattern b names cs' env st m hlen' hnodup'
                have h' : b + names.length + 1 = (b + (x :: names).length + 1) - 1 := by omega
                rw [h'] at h
                exact h
              have hp := evalExpr_pair (b + (x :: names).length + 1) (.int 0) (counterPattern names)
                (counterEnvOn names cs' env) st m (by omega)
                (.int 0) (counterValue cs') m m [] [] h1 h2
              simpa only [counterZeroPattern, counterZeroHead, counterZeroEnvOn,
                counterZeroEnvHead, counterSet, counterValue, List.nil_append,
                Int.ofNat_eq_natCast, Int.natCast_zero] using hp
          | succ c =>
              have hzero' : counterAt cs' c = 0 := by
                have hz : counterAt (d :: cs') (c + 1) = counterAt cs' c := rfl
                rw [hz] at hzero
                exact hzero
              have hlookup : (counterZeroEnvOn names cs' c
                    (env.insert x (.int (Int.ofNat d)))).lookup x = some (.int (Int.ofNat d)) := by
                have h := counterZeroEnvOn_lookup_notin names cs' c
                  (env.insert x (.int (Int.ofNat d))) x hlen' hxnotin
                rw [h]
                exact Env.lookup_insert_same _ _ _
              have h1 : evalExpr ((b + (x :: names).length + 1) - 1) (.sym x)
                  (counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d)))) st m
                  = some (.int (Int.ofNat d), m, []) :=
                evalExpr_sym_lookup _ _ _ _ _ (by omega) _ hlookup
              have h2 : evalExpr ((b + (x :: names).length + 1) - 1) (counterZeroPattern names c)
                  (counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d)))) st m
                  = some (counterValue (counterSet cs' c 0), m, []) := by
                have h := ih b cs' c (env.insert x (.int (Int.ofNat d))) hlen' hnodup' hzero'
                have h' : b + names.length + 1 = (b + (x :: names).length + 1) - 1 := by omega
                rw [h'] at h
                exact h
              have hp := evalExpr_pair (b + (x :: names).length + 1) (.sym x)
                (counterZeroPattern names c)
                (counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d)))) st m (by omega)
                (.int (Int.ofNat d)) (counterValue (counterSet cs' c 0)) m m [] [] h1 h2
              have henv : counterZeroEnvOn (x :: names) (d :: cs') (c + 1) env
                  = counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d))) := rfl
              rw [henv]
              simpa only [counterZeroPattern, counterValue, counterSet, List.nil_append,
                Int.ofNat_eq_natCast, Int.natCast_zero] using hp

/-- The evaluation of the pattern of a configuration with the zero test. -/
theorem eval_configZeroPattern (M : CounterMachine) (target : Nat) (c : Nat) (cs : List Nat)
    (env : Env) (st : String) (m : Automaton) (b : Nat)
    (hlen : (counterNames M).length = cs.length)
    (hzero : counterAt cs c = 0) :
    evalExpr (b + (counterNames M).length + 2) (configZeroValue M target c)
      (counterZeroEnvOn (counterNames M) cs c env) st m
      = some (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c 0)), m, []) := by
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have h1 : evalExpr ((b + (counterNames M).length + 2) - 1) (.int (Int.ofNat target))
      (counterZeroEnvOn (counterNames M) cs c env) st m
      = some (.int (Int.ofNat target), m, []) := evalExpr_int _ _ _ _ _ (by omega)
  have h2 : evalExpr ((b + (counterNames M).length + 2) - 1)
      (counterZeroPattern (counterNames M) c)
      (counterZeroEnvOn (counterNames M) cs c env) st m
      = some (counterValue (counterSet cs c 0), m, []) := by
    have h := eval_counterZeroPattern b (counterNames M) cs c env st m hlen hnodup hzero
    have h' : b + (counterNames M).length + 1 = (b + (counterNames M).length + 2) - 1 := by
      omega
    rw [h'] at h
    exact h
  have hp := evalExpr_pair (b + (counterNames M).length + 2) (.int (Int.ofNat target))
    (counterZeroPattern (counterNames M) c)
    (counterZeroEnvOn (counterNames M) cs c env) st m (by omega)
    (.int (Int.ofNat target)) (counterValue (counterSet cs c 0)) m m [] [] h1 h2
  simpa only [configZeroValue, List.nil_append] using hp

/-- The evaluation of the expression that updates a counter of a
configuration. -/
theorem eval_configUpdate (M : CounterMachine) (target : Nat) (c : Nat) (k : Nat) (d : Int)
    (cs : List Nat) (env : Env) (st : String) (m : Automaton) (b : Nat)
    (hlen : (counterNames M).length = cs.length)
    (hd : d = Int.ofNat k - Int.ofNat (counterAt cs c)) :
    evalExpr (b + (counterNames M).length + 3) (configUpdate M target c d)
      (counterEnvOn (counterNames M) cs env) st m
      = some (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k)), m, []) := by
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have h1 : evalExpr ((b + (counterNames M).length + 3) - 1) (.int (Int.ofNat target))
      (counterEnvOn (counterNames M) cs env) st m
      = some (.int (Int.ofNat target), m, []) := evalExpr_int _ _ _ _ _ (by omega)
  have h2 : evalExpr ((b + (counterNames M).length + 3) - 1)
      (counterUpdate (counterNames M) c d)
      (counterEnvOn (counterNames M) cs env) st m
      = some (counterValue (counterSet cs c k), m, []) := by
    have h := eval_counterUpdate b (counterNames M) cs env c k d st m hlen hnodup hd
    have h' : b + (counterNames M).length + 2 = (b + (counterNames M).length + 3) - 1 := by
      omega
    rw [h'] at h
    exact h
  have hp := evalExpr_pair (b + (counterNames M).length + 3) (.int (Int.ofNat target))
    (counterUpdate (counterNames M) c d)
    (counterEnvOn (counterNames M) cs env) st m (by omega)
    (.int (Int.ofNat target)) (counterValue (counterSet cs c k)) m m [] [] h1 h2
  simpa only [configUpdate, List.nil_append] using hp

/--
The evaluation of the pattern of the internal transition of the machine.

The budget is the budget of the run: the fuel of the evaluation is the fuel of
evaluation of the budget, and it must be large enough for the pattern of the
configuration.
-/
theorem eval_machinePattern (M : CounterMachine) (i : Nat) (cs : List Nat)
    (st : String) (m : Automaton) (b : Budget)
    (hwf : M.FitsBudget b)
    (hlen : (counterNames M).length = cs.length) :
    eval (machinePattern (configPattern M i))
      (counterEnvOn (counterNames M) cs Env.nil) st m b
      = some (machinePatternValue i cs, m, []) := by
  have hn : (counterNames M).length = M.counterCount := counterNames_length M
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.1
  have hb : 0 ≤ b.evalFuel - (counterNames M).length - 4 := by omega
  have hlookup : (counterEnvOn (counterNames M) cs Env.nil).lookup "m" = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil "m" hlen
      (machineName_not_mem_counterNames M)
    simpa [machineName, Env.lookup] using h
  have hleft : evalExpr (b.evalFuel - 1) (.pair (.sym "m") .epsilon)
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (.pair (.symbol (.symbol "m")) (.symbol .internal), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "m")
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.symbol (.symbol "m"), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) "m"
        (counterEnvOn (counterNames M) cs Env.nil) st m (by omega) hlookup
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.symbol .internal, m, []) := evalExpr_epsilon ((b.evalFuel - 1) - 1)
        (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
    exact evalExpr_pair (b.evalFuel - 1) (.sym "m") .epsilon
      (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
      (.symbol (.symbol "m")) (.symbol .internal) m m [] [] h1 h2
  have hright : evalExpr (b.evalFuel - 1) (.pair .wildcard (configPattern M i))
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (.pair (.symbol (.symbol "_"))
          (.pair (.int (Int.ofNat i)) (counterValue cs)), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) .wildcard
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.symbol (.symbol "_"), m, []) := by
      have h2 := evalExpr_wildcard ((b.evalFuel - 1) - 1)
        (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) (configPattern M i)
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.pair (.int (Int.ofNat i)) (counterValue cs), m, []) := by
      have h := eval_configPattern M i cs Env.nil st m
        (b.evalFuel - (counterNames M).length - 4) hlen
      have h' : (b.evalFuel - (counterNames M).length - 4) + (counterNames M).length + 2
          = (b.evalFuel - 1) - 1 := by omega
      rw [h'] at h
      exact h
    exact evalExpr_pair (b.evalFuel - 1) .wildcard (configPattern M i)
      (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
      (.symbol (.symbol "_")) (.pair (.int (Int.ofNat i)) (counterValue cs)) m m [] [] h1 h2
  have ha := evalExpr_arrow b.evalFuel (.pair (.sym "m") .epsilon)
    (.pair .wildcard (configPattern M i))
    (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
    (.pair (.symbol (.symbol "m")) (.symbol .internal))
    (.pair (.symbol (.symbol "_")) (.pair (.int (Int.ofNat i)) (counterValue cs)))
    m m [] [] hleft hright
  simpa only [eval, machinePattern, machineName, machinePatternValue, machinePatternValue',
    List.nil_append] using ha

/--
The evaluation of the term of the internal transition of the machine.

The budget is the budget of the run: the fuel of the evaluation is the fuel of
evaluation of the budget, and it must be large enough for the expression that
updates the counter.
-/
theorem eval_machineTerm (M : CounterMachine) (target : Nat) (c : Nat) (k : Nat) (d : Int)
    (cs : List Nat) (st : String) (m : Automaton) (b : Budget)
    (hwf : M.FitsBudget b)
    (hlen : (counterNames M).length = cs.length)
    (hd : d = Int.ofNat k - Int.ofNat (counterAt cs c)) :
    eval (machineTerm machineName (configUpdate M target c d))
      (counterEnvOn (counterNames M) cs Env.nil) st m b
      = some (machineTermValue machineName
        (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k))), m, []) := by
  have hn : (counterNames M).length = M.counterCount := counterNames_length M
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.1
  have hb : 0 ≤ b.evalFuel - (counterNames M).length - 5 := by omega
  have hlookup : (counterEnvOn (counterNames M) cs Env.nil).lookup "m" = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil "m" hlen
      (machineName_not_mem_counterNames M)
    simpa [machineName, Env.lookup] using h
  have hleft : evalExpr (b.evalFuel - 1) (.pair (.sym "m") .epsilon)
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (.pair (.symbol (.symbol "m")) (.symbol .internal), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "m")
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.symbol (.symbol "m"), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) "m"
        (counterEnvOn (counterNames M) cs Env.nil) st m (by omega) hlookup
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.symbol .internal, m, []) := evalExpr_epsilon ((b.evalFuel - 1) - 1)
        (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
    exact evalExpr_pair (b.evalFuel - 1) (.sym "m") .epsilon
      (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
      (.symbol (.symbol "m")) (.symbol .internal) m m [] [] h1 h2
  have hright : evalExpr (b.evalFuel - 1) (.pair (.sym "m") (configUpdate M target c d))
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (.pair (.symbol (.symbol "m"))
          (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k))), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "m")
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.symbol (.symbol "m"), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) "m"
        (counterEnvOn (counterNames M) cs Env.nil) st m (by omega) hlookup
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) (configUpdate M target c d)
        (counterEnvOn (counterNames M) cs Env.nil) st m
        = some (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k)), m, []) := by
      have h := eval_configUpdate M target c k d cs Env.nil st m
        (b.evalFuel - (counterNames M).length - 5) hlen hd
      have h' : (b.evalFuel - (counterNames M).length - 5) + (counterNames M).length + 3
          = (b.evalFuel - 1) - 1 := by omega
      rw [h'] at h
      exact h
    exact evalExpr_pair (b.evalFuel - 1) (.sym "m") (configUpdate M target c d)
      (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
      (.symbol (.symbol "m"))
      (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k))) m m [] [] h1 h2
  have ha := evalExpr_arrow b.evalFuel (.pair (.sym "m") .epsilon)
    (.pair (.sym "m") (configUpdate M target c d))
    (counterEnvOn (counterNames M) cs Env.nil) st m (by omega)
    (.pair (.symbol (.symbol "m")) (.symbol .internal))
    (.pair (.symbol (.symbol "m"))
      (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k))))
    m m [] [] hleft hright
  simpa only [eval, machineTerm, machineName, machineTermValue, List.nil_append] using ha

/-! ## The matching of a configuration whose counters are already bound -/

/--
The matching of the pattern of the counters with the counter at the given
position tested against the literal zero, when the environment already binds
the counters the test does not test.
-/
theorem matchTerm_counterZeroPattern_bound : ∀ (names : List String) (cs : List Nat) (c : Nat)
    (env : Env),
    names.length = cs.length → names.Nodup →
    (∀ x ∈ names, x ≠ "_" ∧ (x.startsWith "$") = true) →
    matchTerm (counterZeroPattern names c) (counterValue cs) (counterZeroEnvOn names cs c env)
      = if counterAt cs c = 0 then some (counterZeroEnvOn names cs c env) else none := by
  intro names
  induction names with
  | nil =>
      intro cs c env hlen hnodup hvar
      cases cs with
      | nil =>
          simp [counterZeroPattern, counterValue, counterZeroEnvOn, counterAt, matchTerm, matchInt]
      | cons d cs' =>
          have h := hlen
          simp at h
  | cons x names ih =>
      intro cs c env hlen hnodup hvar
      cases cs with
      | nil =>
          have h := hlen
          simp at h
      | cons d cs' =>
          have hlen' : names.length = cs'.length := by
            have h := hlen
            simp at h
            omega
          have hnodup' : names.Nodup := List.nodup_cons.mp hnodup |>.2
          have hxnotin : x ∉ names := List.nodup_cons.mp hnodup |>.1
          have hvar' : ∀ z ∈ names, z ≠ "_" ∧ (z.startsWith "$") = true := by
            intro z hz
            exact hvar z (by simp [hz])
          have hx : x ≠ "_" ∧ (x.startsWith "$") = true := hvar x (by simp)
          cases c with
          | zero =>
              have hrest : matchTerm (counterPattern names) (counterValue cs')
                  (counterEnvOn names cs' env) = some (counterEnvOn names cs' env) :=
                matchTerm_counterPattern_bound names cs' env hlen' hnodup' hvar'
              have henv : counterZeroEnvOn (x :: names) (d :: cs') 0 env
                  = counterEnvOn names cs' env := rfl
              have hat : counterAt (d :: cs') 0 = d := rfl
              by_cases hd : d = 0
              · have hlit : matchTerm (.int 0) (.int (Int.ofNat d))
                    (counterEnvOn names cs' env) = some (counterEnvOn names cs' env) := by
                  rw [matchTerm_int_zero]
                  simp [hd]
                simp only [counterZeroPattern, counterZeroHead, counterValue]
                rw [henv]
                rw [matchTerm_pair _ _ _ _ _ _ hlit]
                rw [hrest, hat]
                simp [hd]
              · have hlit : matchTerm (.int 0) (.int (Int.ofNat d))
                    (counterEnvOn names cs' env) = none := by
                  rw [matchTerm_int_zero]
                  have hne : ¬ (0 = d) := by omega
                  simp [hne]
                simp only [counterZeroPattern, counterZeroHead, counterValue]
                rw [henv]
                rw [matchTerm_pair_none _ _ _ _ _ hlit]
                rw [hat]
                simp [hd]
          | succ c =>
              have hlookup : (counterZeroEnvOn names cs' c
                  (env.insert x (.int (Int.ofNat d)))).lookup x = some (.int (Int.ofNat d)) := by
                have h1 := counterZeroEnvOn_lookup_notin names cs' c
                  (env.insert x (.int (Int.ofNat d))) x hlen' hxnotin
                rw [h1]
                exact Env.lookup_insert_same _ _ _
              have hmatch : matchTerm (.sym x) (.int (Int.ofNat d))
                  (counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d))))
                  = some (counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d)))) := by
                simp only [matchTerm, matchSym]
                simp [hx.1, hx.2]
                exact matchVariable_int x _ _ hlookup
              have hrest := ih cs' c (env.insert x (.int (Int.ofNat d))) hlen' hnodup' hvar'
              have hzero : counterAt (d :: cs') (c + 1) = counterAt cs' c := rfl
              have henv : counterZeroEnvOn (x :: names) (d :: cs') (c + 1) env
                  = counterZeroEnvOn names cs' c (env.insert x (.int (Int.ofNat d))) := rfl
              simp only [counterZeroPattern, counterValue]
              rw [henv]
              rw [matchTerm_pair _ _ _ _ _ _ hmatch]
              rw [hrest, hzero]

/--
The matching of the pattern of a configuration, when the environment already
binds every counter to its own value.
-/
theorem matchTerm_configPattern_bound (M : CounterMachine) (j : Nat) (σ : Config)
    (hlen : σ.counters.length = M.counterCount) :
    matchTerm (configPattern M j) (configValue σ)
      (counterEnvOn (counterNames M) σ.counters Env.nil) =
      if σ.state = j then some (counterEnvOn (counterNames M) σ.counters Env.nil) else none := by
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have hvar : ∀ x ∈ counterNames M, x ≠ "_" ∧ (x.startsWith "$") = true := counterNames_var M
  have hcs : (counterNames M).length = σ.counters.length := hnames.trans hlen.symm
  by_cases h : j = σ.state
  · have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state))
        (counterEnvOn (counterNames M) σ.counters Env.nil)
        = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
      rw [matchTerm_int_ofNat]
      simp [h]
    have hrest : matchTerm (counterPattern (counterNames M)) (counterValue σ.counters)
        (counterEnvOn (counterNames M) σ.counters Env.nil)
        = some (counterEnvOn (counterNames M) σ.counters Env.nil) :=
      matchTerm_counterPattern_bound (counterNames M) σ.counters Env.nil hcs hnodup hvar
    simp only [configPattern, configValue]
    rw [matchTerm_pair _ _ _ _ _ _ hlit]
    rw [hrest]
    simp [h]
  · have h' : ¬ (σ.state = j) := fun hh => h hh.symm
    have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state))
        (counterEnvOn (counterNames M) σ.counters Env.nil) = none := by
      rw [matchTerm_int_ofNat]
      have hne : ¬ (j = σ.state) := h
      simp [hne]
    simp only [configPattern, configValue]
    rw [matchTerm_pair_none _ _ _ _ _ hlit]
    simp [h']

/--
The matching of the pattern of a configuration with the counter at the given
position tested against the literal zero, when the environment already binds
the counters the test does not test.
-/
theorem matchTerm_configZeroPattern_bound (M : CounterMachine) (j c : Nat) (σ : Config)
    (hlen : σ.counters.length = M.counterCount) :
    matchTerm (configZeroPattern M j c) (configValue σ)
      (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) =
      if σ.state = j then
        (if counterAt σ.counters c = 0 then
          some (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) else none)
      else none := by
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hnodup : (counterNames M).Nodup := counterNames_nodup M
  have hvar : ∀ x ∈ counterNames M, x ≠ "_" ∧ (x.startsWith "$") = true := counterNames_var M
  have hcs : (counterNames M).length = σ.counters.length := hnames.trans hlen.symm
  by_cases h : j = σ.state
  · have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state))
        (counterZeroEnvOn (counterNames M) σ.counters c Env.nil)
        = some (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) := by
      rw [matchTerm_int_ofNat]
      simp [h]
    have hrest : matchTerm (counterZeroPattern (counterNames M) c) (counterValue σ.counters)
        (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) =
        if counterAt σ.counters c = 0 then
          some (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) else none :=
      matchTerm_counterZeroPattern_bound (counterNames M) σ.counters c Env.nil hcs hnodup hvar
    simp only [configZeroPattern, configValue]
    rw [matchTerm_pair _ _ _ _ _ _ hlit]
    rw [hrest]
    simp [h]
  · have h' : ¬ (σ.state = j) := fun hh => h hh.symm
    have hlit : matchTerm (.int (Int.ofNat j)) (.int (Int.ofNat σ.state))
        (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) = none := by
      rw [matchTerm_int_ofNat]
      have hne : ¬ (j = σ.state) := h
      simp [hne]
    simp only [configZeroPattern, configValue]
    rw [matchTerm_pair_none _ _ _ _ _ hlit]
    simp [h']

/-! ## The shape of the automaton of the encoded program -/

/-- One of the states of the encoded program is a state of the automaton. -/
theorem memString_encodedStates (x : String)
    (h : x = machineName ∨ x = acceptName ∨ x = rejectName) :
    memString x [loadName, machineName, acceptName, rejectName] = true := by
  rcases h with h | h | h <;>
    simp [memString, machineName, loadName, acceptName, rejectName, h]

/-- The removal of the internal transition of the machine. -/
theorem removeTransition_encoded (σ : Config) (v₀ : Value) (dst : String) :
    removeTransition (encodedAutomaton σ v₀ dst) ⟨machineName, [.internal]⟩ =
      Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName v₀
        , Transition.mk loadName (.symbol markerName) machineName v₀ ] 0 := by
  have h : (encodedAutomaton σ v₀ dst) =
      Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName v₀
        , Transition.mk loadName (.symbol markerName) machineName v₀
        , machineTransition σ dst ] 0 := rfl
  rw [h]
  simp [removeTransition, machineTransition, machineName, loadName, acceptName, rejectName]

/-- The insertion of the internal transition of the machine. -/
theorem addTransition_encoded (v₀ : Value) (dst' : String) (v' : Value)
    (hdst' : dst' = machineName ∨ dst' = acceptName ∨ dst' = rejectName) :
    Automaton.addTransition
      (Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName v₀
        , Transition.mk loadName (.symbol markerName) machineName v₀ ] 0)
      machineName .internal dst' v' =
      Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName v₀
        , Transition.mk loadName (.symbol markerName) machineName v₀
        , Transition.mk machineName .internal dst' v' ] 0 := by
  have h1 : memString machineName [loadName, machineName, acceptName, rejectName] = true :=
    memString_encodedStates machineName (Or.inl rfl)
  have h2 : memString dst' [loadName, machineName, acceptName, rejectName] = true :=
    memString_encodedStates dst' hdst'
  simp [Automaton.addTransition, Automaton.addState, Automaton.states, h1, h2]

/-- The insertion of the internal transition of the machine, in the automaton
of the encoded program. -/
theorem insertTransitions_encoded (σ : Config) (v₀ : Value) (dst dst' : String) (v' : Value)
    (hdst' : dst' = machineName ∨ dst' = acceptName ∨ dst' = rejectName) :
    insertTransitions (removeTransition (encodedAutomaton σ v₀ dst) ⟨machineName, [.internal]⟩)
      [⟨machineName, .internal, dst', v'⟩] =
      Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName v₀
        , Transition.mk loadName (.symbol markerName) machineName v₀
        , Transition.mk machineName .internal dst' v' ] 0 := by
  rw [removeTransition_encoded]
  simp [insertTransitions, machineName, loadName, acceptName, rejectName]
  exact addTransition_encoded v₀ dst' v' hdst'

/-- The matching of the pattern of the internal transition of the machine. -/
theorem matchTerm_machinePattern (M : CounterMachine) (i : Nat) (σ : Config) (dst : String)
    (env : Env) :
    matchTerm (machinePattern (configPattern M i)) (subject (machineTransition σ dst)) env
      = matchTerm (configPattern M i) (configValue σ) env := by
  simp [machinePattern, subject, machineTransition, matchTerm, matchSym, matchEpsilon,
    matchLiteralSymbol, machineName, Value.symbolOf]

/-- The type check of the rules of the machine always succeeds. -/
theorem typeCompatibleImpl_machinePattern (M : CounterMachine) (i : Nat) (σ : Config)
    (dst : String) :
    typeCompatibleImpl (machinePattern (configPattern M i)) (subject (machineTransition σ dst))
      = true := by
  simp [typeCompatibleImpl, patternType, valueType, machinePattern, subject, machineTransition]

/-- The key of the removal of the internal transition of the machine. -/
theorem transitionKey_machinePatternValue (i : Nat) (cs : List Nat) :
    transitionKey (machinePatternValue i cs) = some ⟨machineName, [.internal]⟩ := by
  simp [transitionKey, machinePatternValue, machinePatternValue', transitionKeyOfKey,
    transitionKeyOfSrc, symbolLabels, Label.text, machineName]

/-- The transitions of the insertion of the internal transition of the machine. -/
theorem transitionsOf_machineTermValue (dst : String) (v : Value) :
    transitionsOf (machineTermValue dst v) = [⟨machineName, .internal, dst, v⟩] := by
  simp [transitionsOf, transitionsOfPair, machineTermValue, bulkTransitions, symbolLabels,
    symbolNames, Label.text, machineName]

/--
The evaluation of the pattern of the internal transition of the machine, with
the counter at the given position tested against the literal zero.

The budget is the budget of the run: the fuel of the evaluation is the fuel of
evaluation of the budget, and it must be large enough for the pattern of the
configuration.
-/
theorem eval_machineZeroPattern (M : CounterMachine) (i c : Nat) (cs : List Nat)
    (st : String) (m : Automaton) (b : Budget)
    (hwf : M.FitsBudget b)
    (hlen : (counterNames M).length = cs.length)
    (hzero : counterAt cs c = 0) :
    eval (machinePattern (configZeroPattern M i c))
      (counterZeroEnvOn (counterNames M) cs c Env.nil) st m b
      = some (machinePatternValue i cs, m, []) := by
  have hn : (counterNames M).length = M.counterCount := counterNames_length M
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.1
  have hb : 0 ≤ b.evalFuel - (counterNames M).length - 4 := by omega
  have hlookup : (counterZeroEnvOn (counterNames M) cs c Env.nil).lookup "m" = none := by
    have h := counterZeroEnvOn_lookup_notin (counterNames M) cs c Env.nil "m" hlen
      (machineName_not_mem_counterNames M)
    simpa [machineName, Env.lookup] using h
  have hleft : evalExpr (b.evalFuel - 1) (.pair (.sym "m") .epsilon)
      (counterZeroEnvOn (counterNames M) cs c Env.nil) st m
      = some (.pair (.symbol (.symbol "m")) (.symbol .internal), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "m")
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m
        = some (.symbol (.symbol "m"), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) "m"
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m (by omega) hlookup
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m
        = some (.symbol .internal, m, []) := evalExpr_epsilon ((b.evalFuel - 1) - 1)
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m (by omega)
    exact evalExpr_pair (b.evalFuel - 1) (.sym "m") .epsilon
      (counterZeroEnvOn (counterNames M) cs c Env.nil) st m (by omega)
      (.symbol (.symbol "m")) (.symbol .internal) m m [] [] h1 h2
  have hright : evalExpr (b.evalFuel - 1) (.pair .wildcard (configZeroPattern M i c))
      (counterZeroEnvOn (counterNames M) cs c Env.nil) st m
      = some (.pair (.symbol (.symbol "_"))
          (.pair (.int (Int.ofNat i)) (counterValue (counterSet cs c 0))), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) .wildcard
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m
        = some (.symbol (.symbol "_"), m, []) := by
      have h2 := evalExpr_wildcard ((b.evalFuel - 1) - 1)
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m (by omega)
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) (configZeroPattern M i c)
        (counterZeroEnvOn (counterNames M) cs c Env.nil) st m
        = some (.pair (.int (Int.ofNat i)) (counterValue (counterSet cs c 0)), m, []) := by
      have h := eval_configZeroPattern M i c cs Env.nil st m
        (b.evalFuel - (counterNames M).length - 4) hlen hzero
      have h' : (b.evalFuel - (counterNames M).length - 4) + (counterNames M).length + 2
          = (b.evalFuel - 1) - 1 := by omega
      rw [h'] at h
      exact h
    exact evalExpr_pair (b.evalFuel - 1) .wildcard (configZeroPattern M i c)
      (counterZeroEnvOn (counterNames M) cs c Env.nil) st m (by omega)
      (.symbol (.symbol "_")) (.pair (.int (Int.ofNat i)) (counterValue (counterSet cs c 0)))
      m m [] [] h1 h2
  have ha := evalExpr_arrow b.evalFuel (.pair (.sym "m") .epsilon)
    (.pair .wildcard (configZeroPattern M i c))
    (counterZeroEnvOn (counterNames M) cs c Env.nil) st m (by omega)
    (.pair (.symbol (.symbol "m")) (.symbol .internal))
    (.pair (.symbol (.symbol "_"))
      (.pair (.int (Int.ofNat i)) (counterValue (counterSet cs c 0))))
    m m [] [] hleft hright
  have hcs : counterSet cs c 0 = cs := counterSet_zero cs c hzero
  rw [hcs] at ha
  simpa only [eval, machinePattern, machineName, machinePatternValue, machinePatternValue',
    List.nil_append] using ha

end

end Quiver
