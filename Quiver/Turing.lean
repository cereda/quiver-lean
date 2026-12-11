/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.CounterSim

/-!
# The simulation of a counter machine by an encoded Quiver program

This module completes the proof of the forward half of the paper's Theorem
"Turing-completeness": the run of the encoded program on the encoded word
accepts exactly when the machine accepts, and rejects exactly when the
machine rejects.

The proof is organised in layers:

* the shape of the automaton of the encoded program, and the lookups in it;
* the firing of the rules of the machine, which is the step of the machine;
* the closure of the run, which is the computation of the machine;
* the loading of the counters, which reads the input of the program.

The two halves of the theorem are stated at the end of the module: the first
one, `acceptedResult_of_computation`, takes a computation of the machine as
its hypothesis, and the second one, `acceptedResult_of_runTo`, takes the run
of the machine, through the relation `CounterMachine.runTo`.
-/

namespace Quiver

@[expose] public section

/-
The budget of the run.

The theorems of this module hold for every budget: the budget is a parameter
of the simulation, and not a constant of it.
-/
variable {b : Budget}

/-! ## The shape of the automaton of the encoded program -/

/--
The automaton of the encoded program at the given configuration.

The two transitions of the loading phase carry the configuration the program
loaded, and the internal transition carries the configuration the machine is
at. -/
def runShape (σ₀ σ : Config) (dst : String) : Automaton :=
  encodedAutomaton σ (configValue σ₀) dst

theorem runShape_eq (σ₀ σ : Config) (dst : String) :
    runShape σ₀ σ dst
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)
        , Transition.mk loadName (.symbol markerName) machineName (configValue σ₀)
        , Transition.mk machineName .internal dst (configValue σ) ] 0 := rfl

/-- The removal of the internal transition of the machine. -/
theorem removeTransition_runShape (σ₀ σ : Config) (dst : String) :
    removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)
        , Transition.mk loadName (.symbol markerName) machineName (configValue σ₀) ] 0 := by
  rw [runShape_eq]
  exact removeTransition_encoded σ (configValue σ₀) dst

/-- The insertion of the internal transition of the machine. -/
theorem insertTransitions_runShape (σ₀ σ : Config) (dst dst' : String) (v' : Value)
    (hdst' : dst' = machineName ∨ dst' = acceptName ∨ dst' = rejectName) :
    insertTransitions (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
      [⟨machineName, .internal, dst', v'⟩]
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)
        , Transition.mk loadName (.symbol markerName) machineName (configValue σ₀)
        , Transition.mk machineName .internal dst' v' ] 0 := by
  rw [runShape_eq]
  exact insertTransitions_encoded σ (configValue σ₀) dst dst' v' hdst'

/-- The symbol that stands for an input symbol of the loading phase is not the
marker that starts the machine. -/
theorem loadSymbol_ne_markerName : loadSymbol ≠ markerName := by
  simp [loadSymbol, markerName]

theorem lookup_runShape_internal (σ₀ σ : Config) (dst : String) :
    lookup (runShape σ₀ σ dst) machineName .internal = some (machineTransition σ dst) := by
  simp [runShape, encodedAutomaton, lookup, machineTransition, Automaton.transitions]

theorem lookup_runShape_load_a (σ₀ σ : Config) (dst : String) :
    lookup (runShape σ₀ σ dst) loadName (.symbol loadSymbol)
      = some (Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)) := by
  simp [runShape, encodedAutomaton, lookup, machineTransition, Automaton.transitions]

theorem lookup_runShape_load_z (σ₀ σ : Config) (dst : String) :
    lookup (runShape σ₀ σ dst) loadName (.symbol markerName)
      = some (Transition.mk loadName (.symbol markerName) machineName (configValue σ₀)) := by
  simp [runShape, encodedAutomaton, lookup, machineTransition, Automaton.transitions,
    loadSymbol_ne_markerName]

theorem lookup_runShape_internal_none (σ₀ σ : Config) (dst : String) (x : String)
    (hx : x ≠ machineName) :
    lookup (runShape σ₀ σ dst) x .internal = none := by
  have hx' : machineName ≠ x := fun h => hx h.symm
  simp [runShape, encodedAutomaton, lookup, machineTransition, Automaton.transitions, hx']

/-! ## The pattern of the loading rule -/

/-- The pattern of the loading rule: the transition of the loading phase that
reads an input symbol, and the configuration the machine starts at. -/
def loadPattern (M : CounterMachine) : Expr :=
  .arrow (.pair (.sym loadName) (.sym loadSymbol))
    (.pair .wildcard (configPattern M M.start))

/-- The loading rule does not match the internal transition of the machine. -/
theorem matchTerm_loadPattern_machine (M : CounterMachine) (σ : Config) (dst : String) :
    matchTerm (loadPattern M) (subject (machineTransition σ dst)) Env.nil = none := by
  have hleft : matchTerm (.pair (.sym loadName) (.sym loadSymbol))
      (.pair (.symbolOf machineName) (.symbol .internal)) Env.nil = none := by
    have h1 : matchTerm (.sym loadName) (.symbolOf machineName) Env.nil = none := by
      simp [matchTerm, matchSym, matchLiteralSymbol, Value.symbolOf, loadName, machineName]
    rw [matchTerm_pair_none _ _ _ _ _ h1]
  simp only [loadPattern, subject, machineTransition]
  rw [matchTerm_arrow_none _ _ _ _ _ hleft]

/-- The loading rule matches the transition of the loading phase when the
configuration is the one the machine starts at. -/
theorem matchTerm_loadPattern_load (M : CounterMachine) (σ : Config)
    (hlen : σ.counters.length = M.counterCount) :
    matchTerm (loadPattern M)
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ))) Env.nil
      = if σ.state = M.start then some (counterEnvOn (counterNames M) σ.counters Env.nil) else none := by
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have h1 : matchTerm (.sym loadName) (.symbolOf loadName) Env.nil = some Env.nil := by
    simp [matchTerm, matchSym, matchLiteralSymbol, Value.symbolOf, loadName]
  have h2 : matchTerm (.sym loadSymbol) (.symbol (.symbol loadSymbol)) Env.nil = some Env.nil := by
    simp [matchTerm, matchSym, matchLiteralSymbol, loadSymbol]
  have hleft : matchTerm (.pair (.sym loadName) (.sym loadSymbol))
      (.pair (.symbolOf loadName) (.symbol (.symbol loadSymbol))) Env.nil = some Env.nil := by
    rw [matchTerm_pair _ _ _ _ _ _ h1]
    exact h2
  by_cases h : σ.state = M.start
  · have hlit : matchTerm .wildcard (.symbolOf loadName) Env.nil = some Env.nil := by
      simp [matchTerm]
    have hrest : matchTerm (configPattern M M.start) (configValue σ) Env.nil
        = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
      rw [matchTerm_configPattern M M.start σ Env.nil hlen hfree]
      simp [h]
    have hright : matchTerm (.pair .wildcard (configPattern M M.start))
        (.pair (.symbolOf loadName) (configValue σ)) Env.nil
        = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
      rw [matchTerm_pair _ _ _ _ _ _ hlit]
      exact hrest
    simp only [loadPattern, subject]
    rw [matchTerm_arrow _ _ _ _ _ _ hleft]
    rw [hright]
    simp [h]
  · have hlit : matchTerm .wildcard (.symbolOf loadName) Env.nil = some Env.nil := by
      simp [matchTerm]
    have hrest : matchTerm (configPattern M M.start) (configValue σ) Env.nil = none := by
      rw [matchTerm_configPattern M M.start σ Env.nil hlen hfree]
      simp [h]
    have hright : matchTerm (.pair .wildcard (configPattern M M.start))
        (.pair (.symbolOf loadName) (configValue σ)) Env.nil = none := by
      rw [matchTerm_pair _ _ _ _ _ _ hlit]
      exact hrest
    simp only [loadPattern, subject]
    rw [matchTerm_arrow _ _ _ _ _ _ hleft]
    rw [hright]
    simp [h]

/-! ## The pattern of the internal transition -/

/-- The matching of the pattern of the internal transition of the machine.

The left half of the pattern — the state `m` and the internal marker — always
matches; the right half is the pattern of the configuration. -/
theorem matchTerm_machinePattern' (P : Expr) (σ : Config) (dst : String) (env : Env) :
    matchTerm (machinePattern P) (subject (machineTransition σ dst)) env
      = matchTerm P (configValue σ) env := by
  simp [machinePattern, subject, machineTransition, matchTerm, matchSym, matchEpsilon,
    matchLiteralSymbol, machineName, Value.symbolOf]

/-- The type check of the rules of the machine always succeeds. -/
theorem typeCompatibleImpl_machinePattern' (P : Expr) (σ : Config) (dst : String) :
    typeCompatibleImpl (machinePattern P) (subject (machineTransition σ dst)) = true := by
  simp [typeCompatibleImpl, patternType, valueType, machinePattern, subject, machineTransition]

/-! ## The firing of a rule of the machine -/

/--
The trace of the firing of a rule of the machine: the removal of the internal
transition, the insertion of the new one, and the line that names the rule.
-/
def machineRuleTrace (P : Expr) (T : String) (vv : Value) : Trace :=
  [traceRemove machineName [.internal], traceInsert machineName (.internal) T vv,
   traceRuleFired (machinePattern P)]

/--
The firing of a rule of the machine: the rule removes the internal transition
of the machine and inserts the one that carries the configuration of the
successor.
-/
theorem tryFireRule_machineRule (P : Expr) (T : String) (V : Expr)
    (pv vv : Value) (E : Env) (σ₀ σ : Config) (dst : String) (st : String)
    (hdst' : T = machineName ∨ T = acceptName ∨ T = rejectName)
    (hpat0 : matchTerm (machinePattern P) (subject (machineTransition σ dst)) Env.nil = some E)
    (hpat : matchTerm (machinePattern P) (subject (machineTransition σ dst)) E = some E)
    (hevalP : eval (machinePattern P) E st (runShape σ₀ σ dst) b
      = some (pv, runShape σ₀ σ dst, []))
    (hkey : transitionKey pv = some ⟨machineName, [.internal]⟩)
    (hevalV : eval (machineTerm T V) E st
        (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) b
      = some (machineTermValue T vv, removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩, []))
    (htrans : transitionsOf (machineTermValue T vv) = [⟨machineName, .internal, T, vv⟩])
    (hrewrite : 3 ≤ b.rewriteFuel) :
    tryFireRule (machineRule (machinePattern P)
        [machineRemoval (machinePattern P), machineInsertion (machineTerm T V)])
      (subject (machineTransition σ dst)) st (runShape σ₀ σ dst) b
      = some ⟨E,
          Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
            [ Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)
            , Transition.mk loadName (.symbol markerName) machineName (configValue σ₀)
            , Transition.mk machineName .internal T vv ] 0,
          machineRuleTrace P T vv⟩ := by
  have htype : typeCompatibleImpl (machinePattern P) (subject (machineTransition σ dst)) = true :=
    typeCompatibleImpl_machinePattern' P σ dst
  have hguard : guardHolds none E st (runShape σ₀ σ dst) b = some (true, []) := by
    simp [guardHolds]
  have hrem : applyRemoval (machinePattern P) (subject (machineTransition σ dst)) E
      (runShape σ₀ σ dst) st b
      = some ⟨E, removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩,
          [traceRemove machineName [.internal]]⟩ := by
    simp only [applyRemoval, hpat, hevalP, hkey]
    rfl
  have hins : applyInsertion (machineTerm T V) .wildcard (subject (machineTransition σ dst)) E
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) st b
      = some ⟨E,
          insertTransitions (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
            [⟨machineName, .internal, T, vv⟩],
          [traceInsert machineName (.internal) T vv]⟩ := by
    simp only [applyInsertion]
    have hwild : matchTerm .wildcard (subject (machineTransition σ dst)) E = some E := by
      simp [matchTerm]
    simp only [hwild, hevalV, htrans]
    rfl
  have hclauses : applyClauses b.rewriteFuel
      [machineRemoval (machinePattern P), machineInsertion (machineTerm T V)]
      (subject (machineTransition σ dst)) E (runShape σ₀ σ dst) st b
      = some ⟨E,
          insertTransitions (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
            [⟨machineName, .internal, T, vv⟩],
          [traceRemove machineName [.internal], traceInsert machineName (.internal) T vv]⟩ := by
    rw [applyClauses_flat b.rewriteFuel
      [machineRemoval (machinePattern P), machineInsertion (machineTerm T V)]
      (subject (machineTransition σ dst)) st b
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [FlatClause, machineRemoval]
        · simp [FlatClause, machineInsertion])
      (by simp [hrewrite])
      3 (by simp)]
    simp only [applyClauses.eq_def, machineRemoval, machineInsertion, applyClause]
    rw [hrem]
    simp only
    rw [hins]
    rfl
  simp only [tryFireRule, machineRule, htype]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hpat0]
  simp only [hguard, hclauses]
  simp only [Option.some.injEq]
  have h1 : (insertTransitions (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
      [⟨machineName, .internal, T, vv⟩])
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)
        , Transition.mk loadName (.symbol markerName) machineName (configValue σ₀)
        , Transition.mk machineName .internal T vv ] 0 :=
      insertTransitions_runShape σ₀ σ dst T vv hdst'
  rw [h1]
  rfl

/-! ## The evaluation of the term of the internal transition -/

/-- The name of the accepting state is not the name of a counter. -/
theorem acceptName_not_mem_counterNames (M : CounterMachine) :
    acceptName ∉ counterNames M := by
  intro h
  have := counterNames_var M acceptName h
  simp [acceptName] at this

/-- The name of the rejecting state is not the name of a counter. -/
theorem rejectName_not_mem_counterNames (M : CounterMachine) :
    rejectName ∉ counterNames M := by
  intro h
  have := counterNames_var M rejectName h
  simp [rejectName] at this

/--
The evaluation of the term of the internal transition of the machine.

The payload of the term is evaluated with the budget the term leaves to it,
that is two units less than the budget of the whole evaluation.  The
environment must not bind the name of the machine, nor the name of the target:
the term names them, and a bound name would shadow them.

The budget must be large enough for the evaluation of the term: three units
of it are spent before the payload is evaluated.
-/
theorem eval_machineTerm_gen (target : String) (V : Expr) (v : Value)
    (env : Env) (st : String) (m : Automaton)
    (hevalV : evalExpr (b.evalFuel - 2) V env st m = some (v, m, []))
    (hlookupM : env.lookup "m" = none)
    (hlookupT : env.lookup target = none)
    (hfuel : 3 ≤ b.evalFuel) :
    eval (machineTerm target V) env st m b
      = some (machineTermValue target v, m, []) := by
  have hleft : evalExpr (b.evalFuel - 1) (.pair (.sym "m") .epsilon)
      env st m
      = some (.pair (.symbol (.symbol "m")) (.symbol .internal), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "m") env st m
        = some (.symbol (.symbol "m"), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) "m" env st m (by omega) hlookupM
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon env st m
        = some (.symbol .internal, m, []) := evalExpr_epsilon ((b.evalFuel - 1) - 1)
        env st m (by omega)
    exact evalExpr_pair (b.evalFuel - 1) (.sym "m") .epsilon env st m (by omega)
      (.symbol (.symbol "m")) (.symbol .internal) m m [] [] h1 h2
  have hright : evalExpr (b.evalFuel - 1) (.pair (.sym target) V) env st m
      = some (.pair (.symbol (.symbol target)) v, m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym target) env st m
        = some (.symbol (.symbol target), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) target env st m (by omega) hlookupT
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) V env st m = some (v, m, []) := by
      have h' : (b.evalFuel - 1) - 1 = b.evalFuel - 2 := by omega
      rw [h']
      exact hevalV
    exact evalExpr_pair (b.evalFuel - 1) (.sym target) V env st m (by omega)
      (.symbol (.symbol target)) v m m [] [] h1 h2
  have ha := evalExpr_arrow b.evalFuel (.pair (.sym machineName) .epsilon)
    (.pair (.sym target) V) env st m (by omega)
    (.pair (.symbol (.symbol "m")) (.symbol .internal))
    (.pair (.symbol (.symbol target)) v) m m [] [] hleft hright
  simpa only [eval, machineTerm, machineTermValue, List.nil_append, machineName] using ha

/--
The evaluation of the term of the internal transition of the machine, in the
environment the pattern of the configuration binds.
-/
theorem eval_machineTerm' (M : CounterMachine) (target : String) (V : Expr) (v : Value)
    (cs : List Nat) (st : String) (m : Automaton)
    (hwf : M.FitsBudget b)
    (hlen : (counterNames M).length = cs.length)
    (htarget : target = machineName ∨ target = acceptName ∨ target = rejectName)
    (hevalV : evalExpr (b.evalFuel - 2) V (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (v, m, [])) :
    eval (machineTerm target V) (counterEnvOn (counterNames M) cs Env.nil) st m b
      = some (machineTermValue target v, m, []) := by
  have hn : (counterNames M).length = M.counterCount := counterNames_length M
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.1
  have htarget' : target ∉ counterNames M := by
    rcases htarget with h | h | h
    · intro hm
      exact machineName_not_mem_counterNames M (h ▸ hm)
    · intro hm
      exact acceptName_not_mem_counterNames M (h ▸ hm)
    · intro hm
      exact rejectName_not_mem_counterNames M (h ▸ hm)
  have hlookup' : (counterEnvOn (counterNames M) cs Env.nil).lookup target = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil target hlen htarget'
    rw [h]
    simp [Env.lookup]
  have hnotM : "m" ∉ counterNames M := by
    simpa [machineName] using machineName_not_mem_counterNames M
  have hlookupM : (counterEnvOn (counterNames M) cs Env.nil).lookup "m" = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil "m" hlen hnotM
    rw [h]
    simp [Env.lookup]
  have hfuel : 3 ≤ b.evalFuel := by omega
  exact eval_machineTerm_gen target V v (counterEnvOn (counterNames M) cs Env.nil) st m
    hevalV hlookupM hlookup' hfuel

/-! ## The rules of the machine -/

/--
The difference of a counter and itself, when the counter is incremented.
-/
theorem int_inc (ca : Nat) : Int.ofNat (ca + 1) - Int.ofNat ca = 1 := by
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]
  omega

/--
The difference of a counter and itself, when the counter is decremented.
-/
theorem int_dec (ca : Nat) (h : 0 < ca) : Int.ofNat (ca - 1) - Int.ofNat ca = -1 := by
  have h2 := int_natCast_sub ca (ca - 1) (by omega)
  rw [show ca - (ca - 1) = 1 by omega] at h2
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_one] at h2
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  have h3 : (ca - 1 : Nat) = ↑ca - 1 := by omega
  rw [h3]
  omega

/--
A rule of the machine does not fire when its pattern does not match the
subject.
-/
theorem tryFireRule_machineRule_none (P : Expr) (T : String) (V : Expr)
    (σ₀ σ : Config) (dst : String) (st : String)
    (hpat0 : matchTerm (machinePattern P) (subject (machineTransition σ dst)) Env.nil = none) :
    tryFireRule (machineRule (machinePattern P)
        [machineRemoval (machinePattern P), machineInsertion (machineTerm T V)])
      (subject (machineTransition σ dst)) st (runShape σ₀ σ dst) b = none := by
  simp only [tryFireRule, machineRule]
  have htype : typeCompatibleImpl (machinePattern P) (subject (machineTransition σ dst)) = true :=
    typeCompatibleImpl_machinePattern' P σ dst
  simp only [htype]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hpat0]

/--
The rule of the case of an instruction that increments a counter fires when
the machine is at that instruction, and it carries the configuration of the
successor.
-/
theorem tryFireRule_incrementRule (M : CounterMachine) (i c target : Nat)
    (σ₀ σ : Config) (dst : String) (st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state = i) :
    tryFireRule (incrementRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σ₀ σ dst) b
      = some ⟨counterEnvOn (counterNames M) σ.counters Env.nil,
          runShape σ₀ ⟨target, counterSet σ.counters c (counterAt σ.counters c + 1)⟩ machineName,
          machineRuleTrace (configPattern M i) machineName
            (.pair (.int (Int.ofNat target))
              (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1))))⟩ := by
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.fitsBudget.1
  have hrewrite : 3 ≤ b.rewriteFuel := by
    have h4 : 4 ≤ b.rewriteFuel := hwf.fitsBudget.2
    omega
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hcs : (counterNames M).length = σ.counters.length := hnames.trans hlen.symm
  have hpat0 : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) Env.nil
      = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern M i σ Env.nil hlen hfree]
    simp [hstate]
  have hpat : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) (counterEnvOn (counterNames M) σ.counters Env.nil)
      = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern_bound M i σ hlen]
    simp [hstate]
  have hevalP : eval (machinePattern (configPattern M i))
      (counterEnvOn (counterNames M) σ.counters Env.nil) st (runShape σ₀ σ dst) b
      = some (machinePatternValue i σ.counters, runShape σ₀ σ dst, []) :=
    eval_machinePattern M i σ.counters st (runShape σ₀ σ dst) b hwf.fitsBudget hcs
  have hkey : transitionKey (machinePatternValue i σ.counters)
      = some ⟨machineName, [.internal]⟩ := transitionKey_machinePatternValue i σ.counters
  have hca : counterAt σ.counters c = counterAt σ.counters c := rfl
  have hd : (1 : Int) = Int.ofNat (counterAt σ.counters c + 1)
      - Int.ofNat (counterAt σ.counters c) := (int_inc (counterAt σ.counters c)).symm
  have hevalV : eval (machineTerm machineName (configUpdate M target c 1))
      (counterEnvOn (counterNames M) σ.counters Env.nil) st
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) b
      = some (machineTermValue machineName
          (.pair (.int (Int.ofNat target))
            (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1)))),
          removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩, []) := by
    have hcfg := eval_configUpdate M target c (counterAt σ.counters c + 1) 1 σ.counters Env.nil st
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
      (b.evalFuel - (counterNames M).length - 5) hcs hd
    have h' : (b.evalFuel - (counterNames M).length - 5) + (counterNames M).length + 3
        = b.evalFuel - 2 := by omega
    rw [h'] at hcfg
    exact eval_machineTerm' M machineName (configUpdate M target c 1)
      (.pair (.int (Int.ofNat target))
        (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1))))
      σ.counters st (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
      hwf.fitsBudget hcs (Or.inl rfl) hcfg
  have htrans : transitionsOf (machineTermValue machineName
      (.pair (.int (Int.ofNat target))
        (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1)))))
      = [⟨machineName, .internal, machineName,
          .pair (.int (Int.ofNat target))
            (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1)))⟩] :=
    transitionsOf_machineTermValue machineName _
  have hres := tryFireRule_machineRule (configPattern M i) machineName (configUpdate M target c 1)
    (machinePatternValue i σ.counters)
    (.pair (.int (Int.ofNat target))
      (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1))))
    (counterEnvOn (counterNames M) σ.counters Env.nil) σ₀ σ dst st (Or.inl rfl)
    hpat0 hpat hevalP hkey hevalV htrans hrewrite
  simp only [incrementRule]
  rw [hres]
  simp only [Option.some.injEq]
  have h1 : runShape σ₀ ⟨target, counterSet σ.counters c (counterAt σ.counters c + 1)⟩ machineName
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName (configValue σ₀)
        , Transition.mk loadName (.symbol markerName) machineName (configValue σ₀)
        , Transition.mk machineName .internal machineName
            (.pair (.int (Int.ofNat target))
              (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1)))) ] 0 := by
    rw [runShape_eq]
    rfl
  rw [h1]

/--
The rule of the case of an instruction whose counter is zero fires when the
machine is at that instruction and the counter is zero, and it carries the
configuration of the successor.
-/
theorem tryFireRule_zeroRule (M : CounterMachine) (i c target : Nat)
    (σ₀ σ : Config) (dst : String) (st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state = i) (hzero : counterAt σ.counters c = 0) :
    tryFireRule (zeroRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σ₀ σ dst) b
      = some ⟨counterZeroEnvOn (counterNames M) σ.counters c Env.nil,
          runShape σ₀ ⟨target, σ.counters⟩ machineName,
          machineRuleTrace (configZeroPattern M i c) machineName
            (.pair (.int (Int.ofNat target)) (counterValue σ.counters))⟩ := by
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.fitsBudget.1
  have hrewrite : 3 ≤ b.rewriteFuel := by
    have h4 : 4 ≤ b.rewriteFuel := hwf.fitsBudget.2
    omega
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hcs : (counterNames M).length = σ.counters.length := hnames.trans hlen.symm
  have hpat0 : matchTerm (machinePattern (configZeroPattern M i c))
      (subject (machineTransition σ dst)) Env.nil
      = some (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configZeroPattern M i c σ Env.nil hlen hfree]
    simp [hstate, hzero]
  have hpat : matchTerm (machinePattern (configZeroPattern M i c))
      (subject (machineTransition σ dst))
      (counterZeroEnvOn (counterNames M) σ.counters c Env.nil)
      = some (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configZeroPattern_bound M i c σ hlen]
    simp [hstate, hzero]
  have hevalP : eval (machinePattern (configZeroPattern M i c))
      (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) st (runShape σ₀ σ dst) b
      = some (machinePatternValue i σ.counters, runShape σ₀ σ dst, []) :=
    eval_machineZeroPattern M i c σ.counters st (runShape σ₀ σ dst) b hwf.fitsBudget hcs hzero
  have hkey : transitionKey (machinePatternValue i σ.counters)
      = some ⟨machineName, [.internal]⟩ := transitionKey_machinePatternValue i σ.counters
  have hcfg := eval_configZeroPattern M target c σ.counters Env.nil st
    (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
    (b.evalFuel - (counterNames M).length - 4) hcs hzero
  have h' : (b.evalFuel - (counterNames M).length - 4) + (counterNames M).length + 2
      = b.evalFuel - 2 := by omega
  rw [h'] at hcfg
  have hcs0 : counterSet σ.counters c 0 = σ.counters := counterSet_zero σ.counters c hzero
  rw [hcs0] at hcfg
  have hnotM : "m" ∉ counterNames M := by
    simpa [machineName] using machineName_not_mem_counterNames M
  have hlookupM : (counterZeroEnvOn (counterNames M) σ.counters c Env.nil).lookup "m" = none := by
    have h := counterZeroEnvOn_lookup_notin (counterNames M) σ.counters c Env.nil "m" hcs hnotM
    simpa [machineName, Env.lookup] using h
  have hfuel : 3 ≤ b.evalFuel := by omega
  have hevalV : eval (machineTerm machineName (configZeroValue M target c))
      (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) st
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) b
      = some (machineTermValue machineName
          (.pair (.int (Int.ofNat target)) (counterValue σ.counters)),
          removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩, []) := by
    exact eval_machineTerm_gen machineName (configZeroValue M target c)
      (.pair (.int (Int.ofNat target)) (counterValue σ.counters))
      (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) st
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
      hcfg hlookupM hlookupM hfuel
  have htrans : transitionsOf (machineTermValue machineName
      (.pair (.int (Int.ofNat target)) (counterValue σ.counters)))
      = [⟨machineName, .internal, machineName,
          .pair (.int (Int.ofNat target)) (counterValue σ.counters)⟩] :=
    transitionsOf_machineTermValue machineName _
  have hres := tryFireRule_machineRule (configZeroPattern M i c) machineName
    (configZeroValue M target c) (machinePatternValue i σ.counters)
    (.pair (.int (Int.ofNat target)) (counterValue σ.counters))
    (counterZeroEnvOn (counterNames M) σ.counters c Env.nil) σ₀ σ dst st (Or.inl rfl)
    hpat0 hpat hevalP hkey hevalV htrans hrewrite
  simp only [zeroRule]
  rw [hres]
  simp only [Option.some.injEq]
  rw [runShape_eq]
  rfl

/--
The rule of the case of an instruction whose counter is not zero fires when
the machine is at that instruction, and it carries the configuration of the
successor.
-/
theorem tryFireRule_decrementRule (M : CounterMachine) (i c target : Nat)
    (σ₀ σ : Config) (dst : String) (st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state = i) (hpos : 0 < counterAt σ.counters c) :
    tryFireRule (decrementRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σ₀ σ dst) b
      = some ⟨counterEnvOn (counterNames M) σ.counters Env.nil,
          runShape σ₀ ⟨target, counterSet σ.counters c (counterAt σ.counters c - 1)⟩ machineName,
          machineRuleTrace (configPattern M i) machineName
            (.pair (.int (Int.ofNat target))
              (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1))))⟩ := by
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.fitsBudget.1
  have hrewrite : 3 ≤ b.rewriteFuel := by
    have h4 : 4 ≤ b.rewriteFuel := hwf.fitsBudget.2
    omega
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hcs : (counterNames M).length = σ.counters.length := hnames.trans hlen.symm
  have hpat0 : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) Env.nil
      = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern M i σ Env.nil hlen hfree]
    simp [hstate]
  have hpat : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst))
      (counterEnvOn (counterNames M) σ.counters Env.nil)
      = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern_bound M i σ hlen]
    simp [hstate]
  have hevalP : eval (machinePattern (configPattern M i))
      (counterEnvOn (counterNames M) σ.counters Env.nil) st (runShape σ₀ σ dst) b
      = some (machinePatternValue i σ.counters, runShape σ₀ σ dst, []) :=
    eval_machinePattern M i σ.counters st (runShape σ₀ σ dst) b hwf.fitsBudget hcs
  have hkey : transitionKey (machinePatternValue i σ.counters)
      = some ⟨machineName, [.internal]⟩ := transitionKey_machinePatternValue i σ.counters
  have hd : (-1 : Int) = Int.ofNat (counterAt σ.counters c - 1)
      - Int.ofNat (counterAt σ.counters c) := (int_dec (counterAt σ.counters c) hpos).symm
  have hcfg := eval_configUpdate M target c (counterAt σ.counters c - 1) (-1) σ.counters Env.nil st
    (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
    (b.evalFuel - (counterNames M).length - 5) hcs hd
  have h' : (b.evalFuel - (counterNames M).length - 5) + (counterNames M).length + 3
      = b.evalFuel - 2 := by omega
  rw [h'] at hcfg
  have hnotM : "m" ∉ counterNames M := by
    simpa [machineName] using machineName_not_mem_counterNames M
  have hlookupM : (counterEnvOn (counterNames M) σ.counters Env.nil).lookup "m" = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) σ.counters Env.nil "m" hcs hnotM
    rw [h]
    simp [Env.lookup]
  have hfuel : 3 ≤ b.evalFuel := by omega
  have hevalV : eval (machineTerm machineName (configUpdate M target c (-1)))
      (counterEnvOn (counterNames M) σ.counters Env.nil) st
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) b
      = some (machineTermValue machineName
          (.pair (.int (Int.ofNat target))
            (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1)))),
          removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩, []) := by
    exact eval_machineTerm_gen machineName (configUpdate M target c (-1))
      (.pair (.int (Int.ofNat target))
        (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1))))
      (counterEnvOn (counterNames M) σ.counters Env.nil) st
      (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
      hcfg hlookupM hlookupM hfuel
  have htrans : transitionsOf (machineTermValue machineName
      (.pair (.int (Int.ofNat target))
        (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1)))))
      = [⟨machineName, .internal, machineName,
          .pair (.int (Int.ofNat target))
            (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1)))⟩] :=
    transitionsOf_machineTermValue machineName _
  have hres := tryFireRule_machineRule (configPattern M i) machineName
    (configUpdate M target c (-1)) (machinePatternValue i σ.counters)
    (.pair (.int (Int.ofNat target))
      (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1))))
    (counterEnvOn (counterNames M) σ.counters Env.nil) σ₀ σ dst st (Or.inl rfl)
    hpat0 hpat hevalP hkey hevalV htrans hrewrite
  simp only [decrementRule]
  rw [hres]
  simp only [Option.some.injEq]
  rw [runShape_eq]
  rfl

/--
The rule of an instruction that halts fires when the machine is at that
instruction, and it sends the run to the accepting or to the rejecting state.
-/
theorem tryFireRule_haltRule (M : CounterMachine) (i : Nat) (accepts : Bool)
    (σ₀ σ : Config) (dst : String) (st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state = i) :
    tryFireRule (haltRule M i accepts) (subject (machineTransition σ dst)) st
        (runShape σ₀ σ dst) b
      = some ⟨counterEnvOn (counterNames M) σ.counters Env.nil,
          runShape σ₀ σ (if accepts then acceptName else rejectName),
          machineRuleTrace (configPattern M i) (if accepts then acceptName else rejectName)
            (configValue σ)⟩ := by
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.fitsBudget.1
  have hrewrite : 3 ≤ b.rewriteFuel := by
    have h4 : 4 ≤ b.rewriteFuel := hwf.fitsBudget.2
    omega
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hcs : (counterNames M).length = σ.counters.length := hnames.trans hlen.symm
  have hpat0 : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) Env.nil
      = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern M i σ Env.nil hlen hfree]
    simp [hstate]
  have hpat : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst))
      (counterEnvOn (counterNames M) σ.counters Env.nil)
      = some (counterEnvOn (counterNames M) σ.counters Env.nil) := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern_bound M i σ hlen]
    simp [hstate]
  have hevalP : eval (machinePattern (configPattern M i))
      (counterEnvOn (counterNames M) σ.counters Env.nil) st (runShape σ₀ σ dst) b
      = some (machinePatternValue i σ.counters, runShape σ₀ σ dst, []) :=
    eval_machinePattern M i σ.counters st (runShape σ₀ σ dst) b hwf.fitsBudget hcs
  have hkey : transitionKey (machinePatternValue i σ.counters)
      = some ⟨machineName, [.internal]⟩ := transitionKey_machinePatternValue i σ.counters
  have hcfg := eval_configPattern M i σ.counters Env.nil st
    (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
    (b.evalFuel - (counterNames M).length - 4) hcs
  have h' : (b.evalFuel - (counterNames M).length - 4) + (counterNames M).length + 2
      = b.evalFuel - 2 := by omega
  rw [h'] at hcfg
  have hval : configValue σ = .pair (.int (Int.ofNat i)) (counterValue σ.counters) := by
    simp [configValue, hstate]
  rw [← hval] at hcfg
  have hnotM : "m" ∉ counterNames M := by
    simpa [machineName] using machineName_not_mem_counterNames M
  have hlookupM : (counterEnvOn (counterNames M) σ.counters Env.nil).lookup "m" = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) σ.counters Env.nil "m" hcs hnotM
    rw [h]
    simp [Env.lookup]
  have hfuel : 3 ≤ b.evalFuel := by omega
  cases accepts with
  | false =>
      have hif : (if false = true then acceptName else rejectName) = rejectName := rfl
      have hlookupT : (counterEnvOn (counterNames M) σ.counters Env.nil).lookup rejectName = none := by
        have h := counterEnvOn_lookup_notin (counterNames M) σ.counters Env.nil rejectName hcs
          (rejectName_not_mem_counterNames M)
        rw [h]
        simp [Env.lookup]
      have hevalV : eval (machineTerm rejectName (configPattern M i))
          (counterEnvOn (counterNames M) σ.counters Env.nil) st
          (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) b
          = some (machineTermValue rejectName (configValue σ),
              removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩, []) := by
        exact eval_machineTerm_gen rejectName (configPattern M i) (configValue σ)
          (counterEnvOn (counterNames M) σ.counters Env.nil) st
          (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
          hcfg hlookupM hlookupT hfuel
      have htrans : transitionsOf (machineTermValue rejectName (configValue σ))
          = [⟨machineName, .internal, rejectName, configValue σ⟩] :=
        transitionsOf_machineTermValue rejectName _
      have hres := tryFireRule_machineRule (configPattern M i) rejectName
        (configPattern M i) (machinePatternValue i σ.counters) (configValue σ)
        (counterEnvOn (counterNames M) σ.counters Env.nil) σ₀ σ dst st
        (Or.inr (Or.inr rfl)) hpat0 hpat hevalP hkey hevalV htrans hrewrite
      simp only [haltRule]
      rw [hif]
      rw [hres]
      simp only [Option.some.injEq]
      rw [runShape_eq]
  | true =>
      have hif : (if True then acceptName else rejectName) = acceptName := rfl
      have hlookupT : (counterEnvOn (counterNames M) σ.counters Env.nil).lookup acceptName = none := by
        have h := counterEnvOn_lookup_notin (counterNames M) σ.counters Env.nil acceptName hcs
          (acceptName_not_mem_counterNames M)
        rw [h]
        simp [Env.lookup]
      have hevalV : eval (machineTerm acceptName (configPattern M i))
          (counterEnvOn (counterNames M) σ.counters Env.nil) st
          (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩) b
          = some (machineTermValue acceptName (configValue σ),
              removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩, []) := by
        exact eval_machineTerm_gen acceptName (configPattern M i) (configValue σ)
          (counterEnvOn (counterNames M) σ.counters Env.nil) st
          (removeTransition (runShape σ₀ σ dst) ⟨machineName, [.internal]⟩)
          hcfg hlookupM hlookupT hfuel
      have htrans : transitionsOf (machineTermValue acceptName (configValue σ))
          = [⟨machineName, .internal, acceptName, configValue σ⟩] :=
        transitionsOf_machineTermValue acceptName _
      have hres := tryFireRule_machineRule (configPattern M i) acceptName
        (configPattern M i) (machinePatternValue i σ.counters) (configValue σ)
        (counterEnvOn (counterNames M) σ.counters Env.nil) σ₀ σ dst st
        (Or.inr (Or.inl rfl)) hpat0 hpat hevalP hkey hevalV htrans hrewrite
      simp only [haltRule]
      rw [hif]
      rw [hres]
      simp only [Option.some.injEq]
      rw [runShape_eq]

/-! ## The successor of a configuration -/

/--
The configuration that follows the given one when the machine executes the
given instruction.

The instruction that halts leaves the configuration alone: the run of the
encoded program leaves the machine and comes to rest in the accepting or in
the rejecting state.
-/
def instrSuccConfig (instr : Instr) (σ : Config) : Config :=
  match instr with
  | .inc c target => ⟨target, counterSet σ.counters c (counterAt σ.counters c + 1)⟩
  | .dec c zeroTarget nonzeroTarget =>
      if counterAt σ.counters c = 0 then ⟨zeroTarget, σ.counters⟩
      else ⟨nonzeroTarget, counterSet σ.counters c (counterAt σ.counters c - 1)⟩
  | .halt _ => σ

/--
The state the run of the encoded program reaches when the machine executes
the given instruction.
-/
def instrSuccState (instr : Instr) : String :=
  match instr with
  | .halt accepts => if accepts then acceptName else rejectName
  | _ => machineName

/-! ## The rules that do not match -/

/--
A rule whose pattern does not match the subject does not fire, whatever its
clauses are.
-/
theorem tryFireRule_none (pattern : Expr) (guard : Option Expr) (clauses : List Clause)
    (subject : Value) (st : String) (m : Automaton)
    (htype : typeCompatibleImpl pattern subject = true)
    (hpat0 : matchTerm pattern subject Env.nil = none) :
    tryFireRule (Rule.mk pattern guard clauses) subject st m b = none := by
  simp only [tryFireRule]
  simp only [htype, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hpat0]

/--
The rule of the case of an instruction that increments a counter does not fire
when the machine is at another instruction.
-/
theorem tryFireRule_incrementRule_none (M : CounterMachine) (i c target : Nat)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state ≠ i) :
    tryFireRule (incrementRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hpat0 : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) Env.nil = none := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern M i σ Env.nil hlen hfree]
    simp [hstate]
  exact tryFireRule_none (machinePattern (configPattern M i)) none
    [machineRemoval (machinePattern (configPattern M i)),
     machineInsertion (machineTerm machineName (configUpdate M target c 1))]
    (subject (machineTransition σ dst)) st (runShape σbase σ dst)
    (typeCompatibleImpl_machinePattern' (configPattern M i) σ dst) hpat0

/--
The rule of the case of an instruction whose counter is not zero does not fire
when the machine is at another instruction.
-/
theorem tryFireRule_decrementRule_none (M : CounterMachine) (i c target : Nat)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state ≠ i) :
    tryFireRule (decrementRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hpat0 : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) Env.nil = none := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern M i σ Env.nil hlen hfree]
    simp [hstate]
  exact tryFireRule_none (machinePattern (configPattern M i)) none
    [machineRemoval (machinePattern (configPattern M i)),
     machineInsertion (machineTerm machineName (configUpdate M target c (-1)))]
    (subject (machineTransition σ dst)) st (runShape σbase σ dst)
    (typeCompatibleImpl_machinePattern' (configPattern M i) σ dst) hpat0

/--
The rule of an instruction that halts does not fire when the machine is at
another instruction.
-/
theorem tryFireRule_haltRule_none (M : CounterMachine) (i : Nat) (accepts : Bool)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state ≠ i) :
    tryFireRule (haltRule M i accepts) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hpat0 : matchTerm (machinePattern (configPattern M i))
      (subject (machineTransition σ dst)) Env.nil = none := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configPattern M i σ Env.nil hlen hfree]
    simp [hstate]
  simp only [haltRule]
  exact tryFireRule_none (machinePattern (configPattern M i)) none
    [machineRemoval (machinePattern (configPattern M i)),
     machineInsertion (machineTerm (if accepts then acceptName else rejectName)
       (configPattern M i))]
    (subject (machineTransition σ dst)) st (runShape σbase σ dst)
    (typeCompatibleImpl_machinePattern' (configPattern M i) σ dst) hpat0

/--
The rule of the case of an instruction whose counter is zero does not fire
when the machine is at another instruction.
-/
theorem tryFireRule_zeroRule_none (M : CounterMachine) (i c target : Nat)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state ≠ i) :
    tryFireRule (zeroRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hpat0 : matchTerm (machinePattern (configZeroPattern M i c))
      (subject (machineTransition σ dst)) Env.nil = none := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configZeroPattern M i c σ Env.nil hlen hfree]
    simp [hstate]
  exact tryFireRule_none (machinePattern (configZeroPattern M i c)) none
    [machineRemoval (machinePattern (configZeroPattern M i c)),
     machineInsertion (machineTerm machineName (configZeroValue M target c))]
    (subject (machineTransition σ dst)) st (runShape σbase σ dst)
    (typeCompatibleImpl_machinePattern' (configZeroPattern M i c) σ dst) hpat0

/--
The rule of the case of an instruction whose counter is zero does not fire
when the counter is not zero.
-/
theorem tryFireRule_zeroRule_none' (M : CounterMachine) (i c target : Nat)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state = i) (hzero : counterAt σ.counters c ≠ 0) :
    tryFireRule (zeroRule M i c target) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  have hfree : ∀ x ∈ counterNames M, (Env.nil).lookup x = none := by
    intro x hx
    simp [Env.lookup]
  have hpat0 : matchTerm (machinePattern (configZeroPattern M i c))
      (subject (machineTransition σ dst)) Env.nil = none := by
    rw [matchTerm_machinePattern']
    rw [matchTerm_configZeroPattern M i c σ Env.nil hlen hfree]
    simp [hstate, hzero]
  exact tryFireRule_none (machinePattern (configZeroPattern M i c)) none
    [machineRemoval (machinePattern (configZeroPattern M i c)),
     machineInsertion (machineTerm machineName (configZeroValue M target c))]
    (subject (machineTransition σ dst)) st (runShape σbase σ dst)
    (typeCompatibleImpl_machinePattern' (configZeroPattern M i c) σ dst) hpat0

/-! ## The selection of the rule -/

/--
Firing the rules of a list and then the rules of another one is the same as
firing the rules of the concatenation.
-/
theorem fireOnce_append (l₁ l₂ : List Rule) (subject : Value) (st : String) (m : Automaton) :
    fireOnce (l₁ ++ l₂) subject st m b =
      match fireOnce l₁ subject st m b with
      | some r => some r
      | none => fireOnce l₂ subject st m b := by
  induction l₁ with
  | nil => rfl
  | cons r l ih =>
      simp only [List.cons_append, fireOnce]
      rw [ih]
      split <;> rfl

/--
None of the rules of an instruction fires when the machine is at another
instruction.
-/
theorem instructionRules_none (M : CounterMachine) (i : Nat) (instr : Instr)
    (σbase σ : Config) (dst st : String)
    (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state ≠ i) :
    fireOnce (instructionRules M i instr) (subject (machineTransition σ dst)) st
        (runShape σbase σ dst) b = none := by
  cases instr with
  | inc c target =>
      simp only [instructionRules, fireOnce]
      rw [tryFireRule_incrementRule_none M i c target σbase σ dst st hlen hstate]
  | dec c zeroTarget nonzeroTarget =>
      simp only [instructionRules, fireOnce]
      rw [tryFireRule_zeroRule_none M i c zeroTarget σbase σ dst st hlen hstate]
      rw [tryFireRule_decrementRule_none M i c nonzeroTarget σbase σ dst st hlen hstate]
  | halt accepts =>
      simp only [instructionRules, fireOnce]
      rw [tryFireRule_haltRule_none M i accepts σbase σ dst st hlen hstate]

/--
The rules of the instruction the machine is at fire, and they carry the
configuration of the successor.
-/
theorem fireOnce_instructionRules (M : CounterMachine) (i : Nat) (instr : Instr)
    (σbase σ : Config) (dst st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hstate : σ.state = i) :
    ∃ (env : Env) (tr : Trace),
      fireOnce (instructionRules M i instr) (subject (machineTransition σ dst)) st
          (runShape σbase σ dst) b
        = some ⟨env, runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), tr⟩ := by
  cases instr with
  | inc c target =>
      have h := tryFireRule_incrementRule M i c target σbase σ dst st hwf hlen hstate
      refine ⟨counterEnvOn (counterNames M) σ.counters Env.nil,
        machineRuleTrace (configPattern M i) machineName
          (.pair (.int (Int.ofNat target))
            (counterValue (counterSet σ.counters c (counterAt σ.counters c + 1)))), ?_⟩
      simp only [instructionRules, fireOnce, h, Option.some.injEq]
      rfl
  | dec c zeroTarget nonzeroTarget =>
      by_cases hzero : counterAt σ.counters c = 0
      · have h := tryFireRule_zeroRule M i c zeroTarget σbase σ dst st hwf hlen hstate hzero
        refine ⟨counterZeroEnvOn (counterNames M) σ.counters c Env.nil,
          machineRuleTrace (configZeroPattern M i c) machineName
            (.pair (.int (Int.ofNat zeroTarget)) (counterValue σ.counters)), ?_⟩
        simp only [instructionRules, fireOnce, h, Option.some.injEq]
        simp only [instrSuccConfig, instrSuccState, hzero, ite_true]
      · have hpos : 0 < counterAt σ.counters c := by omega
        have hnone := tryFireRule_zeroRule_none' (b := b) M i c zeroTarget σbase σ dst st hlen
          hstate hzero
        have h := tryFireRule_decrementRule M i c nonzeroTarget σbase σ dst st hwf hlen
          hstate hpos
        refine ⟨counterEnvOn (counterNames M) σ.counters Env.nil,
          machineRuleTrace (configPattern M i) machineName
            (.pair (.int (Int.ofNat nonzeroTarget))
              (counterValue (counterSet σ.counters c (counterAt σ.counters c - 1)))), ?_⟩
        simp only [instructionRules, fireOnce, hnone, h, Option.some.injEq]
        simp only [instrSuccConfig, instrSuccState, hzero, ite_false]
  | halt accepts =>
      have h := tryFireRule_haltRule M i accepts σbase σ dst st hwf hlen hstate
      refine ⟨counterEnvOn (counterNames M) σ.counters Env.nil,
        machineRuleTrace (configPattern M i) (if accepts then acceptName else rejectName)
          (configValue σ), ?_⟩
      simp only [instructionRules, fireOnce, h, Option.some.injEq]
      simp only [instrSuccConfig, instrSuccState]

/--
The rules of a list of instructions select the rule of the instruction the
machine is at.
-/
theorem fireOnce_machineRulesFrom (M : CounterMachine) (i : Nat) (instrs : List Instr)
    (σbase σ : Config) (dst st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hinstr : nth instrs k = some instr) (hk : i + k = σ.state) :
    ∃ (env : Env) (tr : Trace),
      fireOnce (machineRulesFrom M i instrs) (subject (machineTransition σ dst)) st
          (runShape σbase σ dst) b
        = some ⟨env, runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), tr⟩ := by
  induction instrs generalizing i k with
  | nil =>
      have h := hinstr
      simp only [nth] at h
      cases h
  | cons instr₀ rest ih =>
      by_cases hstate : σ.state = i
      · have hk0 : k = 0 := by omega
        have hrest : instr₀ = instr := by
          have h := hinstr
          rw [hk0] at h
          simp only [nth] at h
          exact Option.some.inj h
        subst hrest
        obtain ⟨env, tr, h1⟩ :=
          fireOnce_instructionRules M i instr₀ σbase σ dst st hwf hlen hstate
        rw [machineRulesFrom, fireOnce_append]
        rw [h1]
        exact ⟨env, ⟨tr, rfl⟩⟩
      · have hnone := instructionRules_none (b := b) M i instr₀ σbase σ dst st hlen hstate
        cases k with
        | zero => omega
        | succ k' =>
            have hrest : nth rest k' = some instr := by
              have h := hinstr
              simp only [nth] at h
              exact h
            have hk' : (i + 1) + k' = σ.state := by omega
            obtain ⟨env, tr, h1⟩ := ih (i + 1) hrest hk'
            rw [machineRulesFrom, fireOnce_append]
            rw [hnone]
            exact ⟨env, ⟨tr, h1⟩⟩

/--
The rules of the machine select the rule of the instruction the machine is at.
-/
theorem fireOnce_machineRules (M : CounterMachine) (σbase σ : Config) (dst st : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hinstr : nth M.instrs σ.state = some instr) :
    ∃ (env : Env) (tr : Trace),
      fireOnce (machineRules M) (subject (machineTransition σ dst)) st
          (runShape σbase σ dst) b
        = some ⟨env, runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), tr⟩ := by
  have h := fireOnce_machineRulesFrom M 0 M.instrs σbase σ dst st hwf hlen hinstr (by omega)
  simpa [machineRules] using h

/-! ## The step of the machine -/

/--
The loading rule does not fire on the internal transition of the machine.
-/
theorem tryFireRule_loadRule_none (M : CounterMachine) (σ : Config) (dst st : String)
    (σbase : Config) :
    tryFireRule (loadRule M) (subject (machineTransition σ dst)) st (runShape σbase σ dst) b = none := by
  have hpat0 : matchTerm (loadPattern M) (subject (machineTransition σ dst)) Env.nil = none :=
    matchTerm_loadPattern_machine M σ dst
  have ht : typeCompatibleImpl (loadPattern M) (subject (machineTransition σ dst)) = true := by
    simp [typeCompatibleImpl, patternType, valueType, loadPattern, subject, machineTransition]
  exact tryFireRule_none (loadPattern M) none
    [ machineInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
        (.pair (.sym loadName) (configUpdate M M.start 0 1)))
    , machineInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
        (.pair (.sym machineName) (configUpdate M M.start 0 1)))
    , machineInsertion (machineTerm machineName (configUpdate M M.start 0 1)) ]
    (subject (machineTransition σ dst)) st (runShape σbase σ dst) ht hpat0

/--
The step of the run at a transition, when the rules of the encoded program
fire on it: the run reaches the target of the transition the rules left
behind.
-/
theorem step_fires (M : CounterMachine) (t : Transition) (m : Automaton) (r : ClauseResult)
    (t₂ : Transition)
    (hlookup : lookup m t.source t.label = some t)
    (hfire : fireOnce (encodeRules M) (subject t) t.source m b = some r)
    (hnew : lookup r.automaton t.source t.label = some t₂) :
    step t.source t.label m (encodeStrategy M) b
      = ⟨some t₂.target, r.automaton, [traceStep t.source t.label t] ++ r.trace⟩ := by
  simp only [step]
  rw [hlookup]
  simp only [encodeStrategy, rewriteStep, hfire]
  rw [hnew]
  rfl

/--
The step of the encoded program at the internal transition of the machine
executes the instruction the machine is at.
-/
theorem step_machine (M : CounterMachine) (σbase σ : Config) (dst : String)
    (hwf : M.Encodable b) (hlen : σ.counters.length = M.counterCount)
    (hinstr : nth M.instrs σ.state = some instr) :
    ∃ (tr : Trace),
      step machineName .internal (runShape σbase σ dst) (encodeStrategy M) b
        = ⟨some (instrSuccState instr),
            runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), tr⟩ := by
  obtain ⟨env, tr0, hfire⟩ := fireOnce_machineRules M σbase σ dst machineName hwf hlen hinstr
  have hloadnone := tryFireRule_loadRule_none (b := b) M σ dst machineName σbase
  have henc : fireOnce (encodeRules M) (subject (machineTransition σ dst)) machineName
      (runShape σbase σ dst) b
      = some ⟨env, runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), tr0⟩ := by
    rw [encodeRules, fireOnce_append]
    simp only [fireOnce]
    rw [hloadnone]
    exact hfire
  have hres : rewriteStep .first defaultMaxIterations (encodeRules M)
      (subject (machineTransition σ dst)) machineName (runShape σbase σ dst) b
      = ⟨runShape σbase (instrSuccConfig instr σ) (instrSuccState instr), true, true, tr0⟩ := by
    simp only [rewriteStep, henc]
  refine ⟨[traceStep machineName .internal (machineTransition σ dst)] ++ tr0, ?_⟩
  simp only [step]
  rw [lookup_runShape_internal σbase σ dst]
  simp only [encodeStrategy, hres]
  rw [lookup_runShape_internal σbase (instrSuccConfig instr σ) (instrSuccState instr)]
  rfl

/-! ## The computation of the machine -/

/-- The last configuration of a list of configurations. -/
def lastConfig : List Config → Config
  | [] => ⟨0, []⟩
  | c :: rest => match rest with
    | [] => c
    | _ => lastConfig rest

/-- The last configuration of a non-empty list is the last one of its tail. -/
theorem lastConfig_cons (c : Config) (rest : List Config) (h : rest ≠ []) :
    lastConfig (c :: rest) = lastConfig rest := by
  cases rest with
  | nil => contradiction
  | cons d rest' => rfl

/-- The update of a counter does not change the number of counters. -/
theorem counterSet_length : ∀ (cs : List Nat) (c v : Nat),
    (counterSet cs c v).length = cs.length := by
  intro cs
  induction cs with
  | nil => intro c v; rfl
  | cons x xs ih =>
      intro c v
      cases c with
      | zero => rfl
      | succ c =>
          simp [counterSet, ih c v]

/-- The successor of a configuration has as many counters as it has. -/
theorem instrSuccConfig_counters_length (instr : Instr) (σ : Config) :
    (instrSuccConfig instr σ).counters.length = σ.counters.length := by
  cases instr with
  | inc c target => simp [instrSuccConfig, counterSet_length]
  | dec c zeroTarget nonzeroTarget =>
      by_cases h : counterAt σ.counters c = 0
      · simp [instrSuccConfig, h]
      · simp [instrSuccConfig, h, counterSet_length]
  | halt accepts => rfl

/--
A computation of the counter machine that halts: the machine starts at the
given configuration, and the list is the chain of the configurations it goes
through, the last one being the configuration at which it halts.
-/
inductive Computation (M : CounterMachine) (accepts : Bool) : Config → List Config → Prop
  | halt {c : Config} (h : M.halt c = some accepts) : Computation M accepts c [c]
  | step {c c' : Config} {rest : List Config} (h : M.step c = some c')
      (hr : Computation M accepts c' rest) : Computation M accepts c (c' :: rest)

/-- The list of a computation is never empty. -/
theorem Computation.ne_nil {M : CounterMachine} {accepts : Bool} {σ : Config}
    {σs : List Config} (h : Computation M accepts σ σs) : σs ≠ [] := by
  cases h with
  | halt _ => simp
  | step _ _ => simp

/--
The instruction the machine is at, when it takes a step: the instruction is
not a halt, and the configuration that follows is the one the encoded program
carries.
-/
theorem step_instr (M : CounterMachine) (σ : Config) (c' : Config)
    (h : M.step σ = some c') :
    ∃ (instr : Instr), nth M.instrs σ.state = some instr ∧ instrSuccConfig instr σ = c' := by
  cases hn : nth M.instrs σ.state with
  | none => simp [CounterMachine.step, hn] at h
  | some instr =>
      cases instr with
      | inc c target =>
          refine ⟨.inc c target, rfl, ?_⟩
          have h' := h
          simp [CounterMachine.step, hn] at h'
          simp only [instrSuccConfig]
          exact h'
      | dec c zeroTarget nonzeroTarget =>
          refine ⟨.dec c zeroTarget nonzeroTarget, rfl, ?_⟩
          cases hca : counterAt σ.counters c with
          | zero =>
              have h' := h
              simp [CounterMachine.step, hn, hca] at h'
              simp only [instrSuccConfig, hca, ite_true]
              exact h'
          | succ n =>
              have h' := h
              simp [CounterMachine.step, hn, hca] at h'
              have hsub : n + 1 - 1 = n := by omega
              simp only [instrSuccConfig, hca, Nat.succ_ne_zero, ite_false]
              rw [hsub]
              exact h'
      | halt accepts => simp [CounterMachine.step, hn] at h

/--
The state the run of the encoded program reaches when the machine takes a
step: the state of the machine, because the instruction that was executed is
not a halt.
-/
theorem step_instr_state (M : CounterMachine) (σ : Config) (c' : Config)
    (h : M.step σ = some c') (instr : Instr) (hinstr : nth M.instrs σ.state = some instr) :
    instrSuccState instr = machineName := by
  cases instr with
  | inc c target => simp [instrSuccState]
  | dec c zeroTarget nonzeroTarget => simp [instrSuccState]
  | halt a =>
      have h' := h
      simp [CounterMachine.step, hinstr] at h'

/--
The instruction the machine is at, when it halts.
-/
theorem halt_instr (M : CounterMachine) (σ : Config) (accepts : Bool)
    (h : M.halt σ = some accepts) :
    nth M.instrs σ.state = some (.halt accepts) := by
  cases hn : nth M.instrs σ.state with
  | none => simp [CounterMachine.halt, hn] at h
  | some instr =>
      cases instr with
      | inc c target => simp [CounterMachine.halt, hn] at h
      | dec c zeroTarget nonzeroTarget => simp [CounterMachine.halt, hn] at h
      | halt a =>
          have h' := h
          simp [CounterMachine.halt, hn] at h'
          exact congrArg (fun b => some (Instr.halt b)) h'

/-! ## The closure of the state of the machine -/

/--
The closure of a state that has no internal transition is the state itself.
-/
theorem closeInternally_none (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (hlookup : lookup m state .internal = none) (hfuel : 1 ≤ fuel) :
    closeInternally fuel state m s b = some (fuel, state, m, []) := by
  cases fuel with
  | zero => omega
  | succ f =>
      simp only [closeInternally]
      rw [hlookup]

/--
The closure of a state that has an internal transition follows it, and then
closes the state it reaches.
-/
theorem closeInternally_unfold (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (t : Transition) (next : String) (m' : Automaton) (tr : Trace)
    (hlookup : lookup m state .internal = some t)
    (hstep : step state .internal m s b = ⟨some next, m', tr⟩) :
    closeInternally (fuel + 1) state m s b =
      match closeInternally fuel next m' s b with
      | none => none
      | some (g', state', m'', tr') => some (g', state', m'', tr ++ tr') := by
  simp only [closeInternally]
  rw [hlookup]
  rw [hstep]
  rfl

/--
The closure of the state of the machine follows the chain of the
configurations of a computation of the machine.

The closure ends in the accepting or in the rejecting state, according to the
outcome of the computation, and the automaton it leaves behind is the one of
the last configuration of the computation.
-/
theorem closeInternally_machine (M : CounterMachine) (hwf : M.Encodable b) (σbase : Config)
    (accepts : Bool) (σ : Config) (σs : List Config) (dst : String) (g : Nat)
    (hlen : σ.counters.length = M.counterCount)
    (hcomp : Computation M accepts σ σs)
    (hg : σs.length + 1 ≤ g) :
    ∃ (tr : Trace),
      closeInternally g machineName (runShape σbase σ dst) (encodeStrategy M) b
        = some ⟨g - σs.length, (if accepts then acceptName else rejectName),
            runShape σbase (lastConfig σs) (if accepts then acceptName else rejectName), tr⟩ := by
  induction hcomp generalizing dst g with
  | halt hhalt =>
      rename_i c
      obtain ⟨tr0, hstep0⟩ := step_machine M σbase c dst hwf hlen (halt_instr M c accepts hhalt)
      cases g with
      | zero => omega
      | succ fuel =>
          have hlen1 : [c].length = 1 := by simp
          have hdst : instrSuccState (.halt accepts) = if accepts then acceptName else rejectName := by
            simp [instrSuccState]
          have hsucc : instrSuccConfig (.halt accepts) c = c := by
            simp [instrSuccConfig]
          have hstep : step machineName .internal (runShape σbase c dst) (encodeStrategy M) b
              = ⟨some (if accepts then acceptName else rejectName),
                  runShape σbase c (if accepts then acceptName else rejectName), tr0⟩ := by
            rw [hstep0, hsucc, hdst]
          have hne : (if accepts then acceptName else rejectName) ≠ machineName := by
            cases accepts <;> simp [acceptName, rejectName, machineName]
          have hnext : lookup (runShape σbase c (if accepts then acceptName else rejectName))
              (if accepts then acceptName else rejectName) .internal = none :=
            lookup_runShape_internal_none σbase c (if accepts then acceptName else rejectName)
              (if accepts then acceptName else rejectName) hne
          refine ⟨tr0, ?_⟩
          rw [closeInternally_unfold fuel machineName (runShape σbase c dst)
              (encodeStrategy M) (machineTransition c dst)
              (if accepts then acceptName else rejectName)
              (runShape σbase c (if accepts then acceptName else rejectName)) tr0
              (lookup_runShape_internal σbase c dst) hstep]
          rw [closeInternally_none fuel (if accepts then acceptName else rejectName)
              (runShape σbase c (if accepts then acceptName else rejectName))
              (encodeStrategy M) hnext (by omega)]
          simp only [List.append_nil]
          have h1 : fuel = (fuel + 1) - [c].length := by omega
          have h2 : runShape σbase c (if accepts then acceptName else rejectName)
              = runShape σbase (lastConfig [c]) (if accepts then acceptName else rejectName) := by
            congr 1
          rw [← h1, ← h2]
  | step hstepM hr ih =>
      rename_i c c' rest
      obtain ⟨instr, hinstr, hsucc⟩ := step_instr M c c' hstepM
      have hst : instrSuccState instr = machineName :=
        step_instr_state M c c' hstepM instr hinstr
      obtain ⟨tr0, hstep0⟩ := step_machine M σbase c dst hwf hlen hinstr
      have hlen' : c'.counters.length = M.counterCount := by
        rw [← hsucc]
        exact (instrSuccConfig_counters_length instr c).trans hlen
      have hrest : rest ≠ [] := hr.ne_nil
      cases g with
      | zero => omega
      | succ fuel =>
          have hlen1 : (c' :: rest).length = rest.length + 1 := by simp
          have hstep : step machineName .internal (runShape σbase c dst) (encodeStrategy M) b
              = ⟨some machineName, runShape σbase c' machineName, tr0⟩ := by
            rw [hstep0, hsucc, hst]
          obtain ⟨tr1, hrec'⟩ := ih machineName fuel hlen' (by omega)
          refine ⟨tr0 ++ tr1, ?_⟩
          rw [closeInternally_unfold fuel machineName (runShape σbase c dst)
              (encodeStrategy M) (machineTransition c dst)
              machineName
              (runShape σbase c' machineName) tr0
              (lookup_runShape_internal σbase c dst) hstep]
          rw [hrec']
          have h1 : fuel - rest.length = (fuel + 1) - (c' :: rest).length := by omega
          have h2 : runShape σbase (lastConfig (c' :: rest))
                  (if accepts then acceptName else rejectName)
              = runShape σbase (lastConfig rest) (if accepts then acceptName else rejectName) := by
            rw [lastConfig_cons _ rest hrest]
          rw [← h1, h2]

/-! ## The loading phase -/

/--
The names of the counters of the machine are the names of variables.
-/
theorem mem_counterNames_imp (M : CounterMachine) (x : String) (hx : x ∈ counterNames M) :
    x.startsWith "$" = true := by
  obtain ⟨j, hj1, hj2, heq⟩ := (mem_counterNamesFrom M.counterCount 0 x).mp hx
  rw [heq]
  exact counterVarName_isVar j

/--
A name that is not the name of a variable is never the name of a counter.
-/
theorem not_mem_counterNames_of (M : CounterMachine) (x : String)
    (hx : x.startsWith "$" = false) : x ∉ counterNames M := by
  intro hm
  have h := mem_counterNames_imp M x hm
  rw [hx] at h
  exact Bool.noConfusion h

/-- The name of the loading state is not the name of a counter. -/
theorem loadName_not_mem_counterNames (M : CounterMachine) : loadName ∉ counterNames M :=
  not_mem_counterNames_of M loadName (by simp [loadName])

/-- The symbol that stands for an input symbol is not the name of a counter. -/
theorem loadSymbol_not_mem_counterNames (M : CounterMachine) : loadSymbol ∉ counterNames M :=
  not_mem_counterNames_of M loadSymbol (by simp [loadSymbol])

/-- The name of the marker is not the name of a counter. -/
theorem markerName_not_mem_counterNames (M : CounterMachine) : markerName ∉ counterNames M :=
  not_mem_counterNames_of M markerName (by simp [markerName])

/--
The automaton of the encoded program at the loading phase, with the given
counters.

The three transitions of the automaton carry the same configuration, which is
the one the loading phase has read so far.
-/
def loadAutomatonOf (M : CounterMachine) (cs : List Nat) : Automaton :=
  runShape ⟨M.start, cs⟩ ⟨M.start, cs⟩ machineName

/-- The counters after one more symbol of the input has been read. -/
def loadCounters (cs : List Nat) : List Nat := counterSet cs 0 (counterAt cs 0 + 1)

/--
The evaluation of the term of a transition of the loading phase: the source
state and the label of the transition, and the payload.

The target of the transition on the right-hand side may differ from the source
state on the left-hand side: this is the case of the transition of the marker,
which is inserted by the loading rule.

The payload is evaluated with the budget the term leaves to it, that is two
units less than the budget of the whole evaluation.
-/
theorem eval_loadTerm (target target' label : String) (V : Expr) (v : Value)
    (env : Env) (st : String) (m : Automaton)
    (hevalV : evalExpr (b.evalFuel - 2) V env st m = some (v, m, []))
    (hlookupT : env.lookup target = none)
    (hlookupL : env.lookup label = none)
    (hlookupT' : env.lookup target' = none)
    (hfuel : 3 ≤ b.evalFuel) :
    eval (.arrow (.pair (.sym target) (.sym label)) (.pair (.sym target') V)) env st m b
      = some (.pair (.pair (.symbol (.symbol target)) (.symbol (.symbol label)))
                 (.pair (.symbol (.symbol target')) v), m, []) := by
  have hleft : evalExpr (b.evalFuel - 1) (.pair (.sym target) (.sym label)) env st m
      = some (.pair (.symbol (.symbol target)) (.symbol (.symbol label)), m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym target) env st m
        = some (.symbol (.symbol target), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) target env st m (by omega) hlookupT
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) (.sym label) env st m
        = some (.symbol (.symbol label), m, []) := by
      have h3 := evalExpr_sym_none ((b.evalFuel - 1) - 1) label env st m (by omega) hlookupL
      simpa only [Value.symbolOf] using h3
    exact evalExpr_pair (b.evalFuel - 1) (.sym target) (.sym label) env st m (by omega)
      (.symbol (.symbol target)) (.symbol (.symbol label)) m m [] [] h1 h2
  have hright : evalExpr (b.evalFuel - 1) (.pair (.sym target') V) env st m
      = some (.pair (.symbol (.symbol target')) v, m, []) := by
    have h1 : evalExpr ((b.evalFuel - 1) - 1) (.sym target') env st m
        = some (.symbol (.symbol target'), m, []) := by
      have h2 := evalExpr_sym_none ((b.evalFuel - 1) - 1) target' env st m (by omega) hlookupT'
      simpa only [Value.symbolOf] using h2
    have h2 : evalExpr ((b.evalFuel - 1) - 1) V env st m = some (v, m, []) := by
      have h' : (b.evalFuel - 1) - 1 = b.evalFuel - 2 := by omega
      rw [h']
      exact hevalV
    exact evalExpr_pair (b.evalFuel - 1) (.sym target') V env st m (by omega)
      (.symbol (.symbol target')) v m m [] [] h1 h2
  have ha := evalExpr_arrow b.evalFuel (.pair (.sym target) (.sym label))
    (.pair (.sym target') V) env st m (by omega)
    (.pair (.symbol (.symbol target)) (.symbol (.symbol label)))
    (.pair (.symbol (.symbol target')) v) m m [] [] hleft hright
  simpa only [eval, List.nil_append] using ha

/-- The transitions of the term that reads one more symbol of the input. -/
theorem transitionsOf_loadA (v' : Value) :
    transitionsOf (.pair (.pair (.symbol (.symbol loadName)) (.symbol (.symbol loadSymbol)))
      (.pair (.symbol (.symbol loadName)) v'))
      = [⟨loadName, .symbol loadSymbol, loadName, v'⟩] := by
  simp [transitionsOf, transitionsOfPair, bulkTransitions, symbolLabels, symbolNames,
    Label.text, loadName, loadSymbol]

/-- The transitions of the term that keeps the transition of the marker in
step with the counters. -/
theorem transitionsOf_loadZ (v' : Value) :
    transitionsOf (.pair (.pair (.symbol (.symbol loadName)) (.symbol (.symbol markerName)))
      (.pair (.symbol (.symbol machineName)) v'))
      = [⟨loadName, .symbol markerName, machineName, v'⟩] := by
  simp [transitionsOf, transitionsOfPair, bulkTransitions, symbolLabels, symbolNames,
    Label.text, loadName, markerName, machineName]

/-- The transitions of the term that keeps the internal transition of the
machine in step with the counters. -/
theorem transitionsOf_loadM (v' : Value) :
    transitionsOf (machineTermValue machineName v')
      = [⟨machineName, .internal, machineName, v'⟩] :=
  transitionsOf_machineTermValue machineName v'

/-- The insertion of the transition that reads one more symbol of the input. -/
theorem insertTransitions_load_a (M : CounterMachine) (cs : List Nat) (v' : Value) :
    insertTransitions (loadAutomatonOf M cs)
      [⟨loadName, .symbol loadSymbol, loadName, v'⟩]
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)
        , Transition.mk machineName .internal machineName (configValue ⟨M.start, cs⟩)
        , Transition.mk loadName (.symbol loadSymbol) loadName v' ] 0 := by
  simp [insertTransitions, Automaton.addTransition, Automaton.addState, Automaton.states,
    memString, loadAutomatonOf, runShape, encodedAutomaton, machineTransition, loadName,
    machineName, acceptName, rejectName, loadSymbol, markerName]

/-- The insertion of the transition of the marker. -/
theorem insertTransitions_load_z (M : CounterMachine) (cs : List Nat) (v' : Value) :
    insertTransitions
        (Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
          [ Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)
          , Transition.mk machineName .internal machineName (configValue ⟨M.start, cs⟩)
          , Transition.mk loadName (.symbol loadSymbol) loadName v' ] 0)
      [⟨loadName, .symbol markerName, machineName, v'⟩]
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk machineName .internal machineName (configValue ⟨M.start, cs⟩)
        , Transition.mk loadName (.symbol loadSymbol) loadName v'
        , Transition.mk loadName (.symbol markerName) machineName v' ] 0 := by
  simp [insertTransitions, Automaton.addTransition, Automaton.addState, Automaton.states,
    memString, loadName, machineName, acceptName, rejectName, loadSymbol, markerName]

/-- The insertion of the internal transition of the machine. -/
theorem insertTransitions_load_m (M : CounterMachine) (cs : List Nat) (v' : Value) :
    insertTransitions
        (Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
          [ Transition.mk machineName .internal machineName (configValue ⟨M.start, cs⟩)
          , Transition.mk loadName (.symbol loadSymbol) loadName v'
          , Transition.mk loadName (.symbol markerName) machineName v' ] 0)
      [⟨machineName, .internal, machineName, v'⟩]
      = Automaton.mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
        [ Transition.mk loadName (.symbol loadSymbol) loadName v'
        , Transition.mk loadName (.symbol markerName) machineName v'
        , Transition.mk machineName .internal machineName v' ] 0 := by
  simp [insertTransitions, Automaton.addTransition, Automaton.addState, Automaton.states,
    memString, loadName, machineName, acceptName, rejectName, loadSymbol, markerName]

/-- The trace of the firing of the loading rule. -/
def loadRuleTrace (M : CounterMachine) (v' : Value) : Trace :=
  [traceInsert loadName (.symbol loadSymbol) loadName v'
  , traceInsert loadName (.symbol markerName) machineName v'
  , traceInsert machineName (.internal) machineName v'
  , traceRuleFired (loadPattern M)]

/-- The loading rule, written with the pattern the module names. -/
theorem loadRule_eq (M : CounterMachine) : loadRule M =
    machineRule (loadPattern M)
      [ machineInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
          (.pair (.sym loadName) (configUpdate M M.start 0 1)))
      , machineInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
          (.pair (.sym machineName) (configUpdate M M.start 0 1)))
      , machineInsertion (machineTerm machineName (configUpdate M M.start 0 1)) ] := by
  rfl

/--
The loading rule fires on the transition of the loading phase that reads an
input symbol.

The rule adds one to the first counter, and it keeps the transition of the
marker and the internal transition of the machine in step with it.
-/
theorem tryFireRule_loadRule (M : CounterMachine) (hwf : M.Encodable b)
    (cs : List Nat) (st : String)
    (hlen : cs.length = M.counterCount) :
    tryFireRule (loadRule M)
        (subject (Transition.mk loadName (.symbol loadSymbol) loadName
          (configValue ⟨M.start, cs⟩))) st
        (loadAutomatonOf M cs) b
      = some ⟨counterEnvOn (counterNames M) cs Env.nil,
          loadAutomatonOf M (loadCounters cs),
          loadRuleTrace M (configValue ⟨M.start, loadCounters cs⟩)⟩ := by
  have hbound : M.counterCount + 8 ≤ b.evalFuel := hwf.fitsBudget.1
  have hrewrite : 4 ≤ b.rewriteFuel := hwf.fitsBudget.2
  have hfuel : 3 ≤ b.evalFuel := by
    have hcc : 0 < M.counterCount := hwf.wellFormed.pos
    omega
  have hnames : (counterNames M).length = M.counterCount := counterNames_length M
  have hcs : (counterNames M).length = cs.length := hnames.trans hlen.symm
  have hlookupM : (counterEnvOn (counterNames M) cs Env.nil).lookup "m" = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil "m" hcs
      (machineName_not_mem_counterNames M)
    rw [h]
    simp [Env.lookup]
  have hlookupLoad : (counterEnvOn (counterNames M) cs Env.nil).lookup loadName = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil loadName hcs
      (loadName_not_mem_counterNames M)
    rw [h]
    simp [Env.lookup]
  have hlookupA : (counterEnvOn (counterNames M) cs Env.nil).lookup loadSymbol = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil loadSymbol hcs
      (loadSymbol_not_mem_counterNames M)
    rw [h]
    simp [Env.lookup]
  have hlookupZ : (counterEnvOn (counterNames M) cs Env.nil).lookup markerName = none := by
    have h := counterEnvOn_lookup_notin (counterNames M) cs Env.nil markerName hcs
      (markerName_not_mem_counterNames M)
    rw [h]
    simp [Env.lookup]
  have hpat0 : matchTerm (loadPattern M)
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      Env.nil = some (counterEnvOn (counterNames M) cs Env.nil) := by
    rw [matchTerm_loadPattern_load M ⟨M.start, cs⟩ hlen]
    simp
  have hcfg (m : Automaton) : evalExpr (b.evalFuel - 2) (configUpdate M M.start 0 1)
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (configValue ⟨M.start, loadCounters cs⟩, m, []) := by
    have h := eval_configUpdate M M.start 0 (counterAt cs 0 + 1) 1 cs Env.nil st m
      (b.evalFuel - (counterNames M).length - 5) hcs
      ((int_inc (counterAt cs 0)).symm)
    have h' : (b.evalFuel - (counterNames M).length - 5) + (counterNames M).length + 3
        = b.evalFuel - 2 := by omega
    rw [h'] at h
    simpa only [loadCounters, configValue] using h
  have heval1 : eval (.arrow (.pair (.sym loadName) (.sym loadSymbol))
      (.pair (.sym loadName) (configUpdate M M.start 0 1)))
      (counterEnvOn (counterNames M) cs Env.nil) st (loadAutomatonOf M cs) b
      = some (.pair (.pair (.symbol (.symbol loadName)) (.symbol (.symbol loadSymbol)))
          (.pair (.symbol (.symbol loadName)) (configValue ⟨M.start, loadCounters cs⟩)),
          loadAutomatonOf M cs, []) := by
    exact eval_loadTerm loadName loadName loadSymbol (configUpdate M M.start 0 1)
      (configValue ⟨M.start, loadCounters cs⟩)
      (counterEnvOn (counterNames M) cs Env.nil) st (loadAutomatonOf M cs)
      (hcfg (loadAutomatonOf M cs)) hlookupLoad hlookupA hlookupLoad hfuel
  have heval2 : eval (.arrow (.pair (.sym loadName) (.sym markerName))
      (.pair (.sym machineName) (configUpdate M M.start 0 1)))
      (counterEnvOn (counterNames M) cs Env.nil) st
      (insertTransitions (loadAutomatonOf M cs)
        [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩]) b
      = some (.pair (.pair (.symbol (.symbol loadName)) (.symbol (.symbol markerName)))
          (.pair (.symbol (.symbol machineName)) (configValue ⟨M.start, loadCounters cs⟩)),
          insertTransitions (loadAutomatonOf M cs)
            [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩], []) := by
    exact eval_loadTerm loadName machineName markerName (configUpdate M M.start 0 1)
      (configValue ⟨M.start, loadCounters cs⟩)
      (counterEnvOn (counterNames M) cs Env.nil) st
      (insertTransitions (loadAutomatonOf M cs)
        [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
      (hcfg (insertTransitions (loadAutomatonOf M cs)
        [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩]))
      hlookupLoad hlookupZ hlookupM hfuel
  have heval3 : eval (machineTerm machineName (configUpdate M M.start 0 1))
      (counterEnvOn (counterNames M) cs Env.nil) st
      (insertTransitions
          (insertTransitions (loadAutomatonOf M cs)
            [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
          [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩]) b
      = some (machineTermValue machineName (configValue ⟨M.start, loadCounters cs⟩),
          insertTransitions
            (insertTransitions (loadAutomatonOf M cs)
              [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
            [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩], []) := by
    exact eval_machineTerm_gen machineName (configUpdate M M.start 0 1)
      (configValue ⟨M.start, loadCounters cs⟩)
      (counterEnvOn (counterNames M) cs Env.nil) st
      (insertTransitions
          (insertTransitions (loadAutomatonOf M cs)
            [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
          [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩])
      (hcfg (insertTransitions
          (insertTransitions (loadAutomatonOf M cs)
            [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
          [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩]))
      hlookupM hlookupM hfuel
  have htrans1 : transitionsOf (.pair (.pair (.symbol (.symbol loadName))
        (.symbol (.symbol loadSymbol)))
        (.pair (.symbol (.symbol loadName)) (configValue ⟨M.start, loadCounters cs⟩)))
      = [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩] := by
    exact transitionsOf_loadA _
  have htrans2 : transitionsOf (.pair (.pair (.symbol (.symbol loadName))
        (.symbol (.symbol markerName)))
        (.pair (.symbol (.symbol machineName)) (configValue ⟨M.start, loadCounters cs⟩)))
      = [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩] := by
    exact transitionsOf_loadZ _
  have htrans3 : transitionsOf (machineTermValue machineName (configValue ⟨M.start, loadCounters cs⟩))
      = [⟨machineName, .internal, machineName, configValue ⟨M.start, loadCounters cs⟩⟩] := by
    exact transitionsOf_loadM _
  have hins1 : applyInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
        (.pair (.sym loadName) (configUpdate M M.start 0 1))) .wildcard
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      (counterEnvOn (counterNames M) cs Env.nil) (loadAutomatonOf M cs) st b
      = some ⟨counterEnvOn (counterNames M) cs Env.nil,
          insertTransitions (loadAutomatonOf M cs)
            [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩],
          [traceInsert loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, loadCounters cs⟩)]⟩ := by
    simp only [applyInsertion]
    have hwild : matchTerm .wildcard
        (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
        (counterEnvOn (counterNames M) cs Env.nil)
        = some (counterEnvOn (counterNames M) cs Env.nil) := by
      simp [matchTerm]
    simp only [hwild, heval1, htrans1]
    rfl
  have hins2 : applyInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
        (.pair (.sym machineName) (configUpdate M M.start 0 1))) .wildcard
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      (counterEnvOn (counterNames M) cs Env.nil)
      (insertTransitions (loadAutomatonOf M cs)
        [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩]) st b
      = some ⟨counterEnvOn (counterNames M) cs Env.nil,
          insertTransitions
              (insertTransitions (loadAutomatonOf M cs)
                [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
              [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩],
          [traceInsert loadName (.symbol markerName) machineName (configValue ⟨M.start, loadCounters cs⟩)]⟩ := by
    simp only [applyInsertion]
    have hwild : matchTerm .wildcard
        (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
        (counterEnvOn (counterNames M) cs Env.nil)
        = some (counterEnvOn (counterNames M) cs Env.nil) := by
      simp [matchTerm]
    simp only [hwild, heval2, htrans2]
    rfl
  have hins3 : applyInsertion (machineTerm machineName (configUpdate M M.start 0 1)) .wildcard
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      (counterEnvOn (counterNames M) cs Env.nil)
      (insertTransitions
          (insertTransitions (loadAutomatonOf M cs)
            [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
          [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩]) st b
      = some ⟨counterEnvOn (counterNames M) cs Env.nil,
          insertTransitions
              (insertTransitions
                  (insertTransitions (loadAutomatonOf M cs)
                    [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
                  [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩])
              [⟨machineName, .internal, machineName, configValue ⟨M.start, loadCounters cs⟩⟩],
          [traceInsert machineName (.internal) machineName (configValue ⟨M.start, loadCounters cs⟩)]⟩ := by
    simp only [applyInsertion]
    have hwild : matchTerm .wildcard
        (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
        (counterEnvOn (counterNames M) cs Env.nil)
        = some (counterEnvOn (counterNames M) cs Env.nil) := by
      simp [matchTerm]
    simp only [hwild, heval3, htrans3]
    rfl
  have hclauses : applyClauses b.rewriteFuel
      [ machineInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
          (.pair (.sym loadName) (configUpdate M M.start 0 1)))
      , machineInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
          (.pair (.sym machineName) (configUpdate M M.start 0 1)))
      , machineInsertion (machineTerm machineName (configUpdate M M.start 0 1)) ]
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      (counterEnvOn (counterNames M) cs Env.nil) (loadAutomatonOf M cs) st b
      = some ⟨counterEnvOn (counterNames M) cs Env.nil,
          insertTransitions
              (insertTransitions
                  (insertTransitions (loadAutomatonOf M cs)
                    [⟨loadName, .symbol loadSymbol, loadName, configValue ⟨M.start, loadCounters cs⟩⟩])
                  [⟨loadName, .symbol markerName, machineName, configValue ⟨M.start, loadCounters cs⟩⟩])
              [⟨machineName, .internal, machineName, configValue ⟨M.start, loadCounters cs⟩⟩],
          [ traceInsert loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, loadCounters cs⟩)
          , traceInsert loadName (.symbol markerName) machineName (configValue ⟨M.start, loadCounters cs⟩)
          , traceInsert machineName (.internal) machineName (configValue ⟨M.start, loadCounters cs⟩) ]⟩ := by
    rw [applyClauses_flat b.rewriteFuel
      [ machineInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
          (.pair (.sym loadName) (configUpdate M M.start 0 1)))
      , machineInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
          (.pair (.sym machineName) (configUpdate M M.start 0 1)))
      , machineInsertion (machineTerm machineName (configUpdate M M.start 0 1)) ]
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      st b
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp [FlatClause, machineInsertion])
      (by simp [hwf.fitsBudget.2])
      4 (by simp)]
    simp only [applyClauses.eq_def, machineInsertion, applyClause]
    rw [hins1]
    simp only
    rw [hins2]
    simp only
    rw [hins3]
    rfl
  have htype : typeCompatibleImpl (loadPattern M)
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      = true := by
    simp [typeCompatibleImpl, patternType, valueType, loadPattern, subject]
  have hguard : guardHolds none (counterEnvOn (counterNames M) cs Env.nil) st (loadAutomatonOf M cs) b
      = some (true, []) := by
    simp [guardHolds]
  rw [loadRule_eq M]
  simp only [tryFireRule, machineRule]
  simp only [htype]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [hpat0]
  simp only [hguard, hclauses]
  simp only [Option.some.injEq]
  rw [insertTransitions_load_a M cs (configValue ⟨M.start, loadCounters cs⟩)]
  rw [insertTransitions_load_z M cs (configValue ⟨M.start, loadCounters cs⟩)]
  rw [insertTransitions_load_m M cs (configValue ⟨M.start, loadCounters cs⟩)]
  rw [loadAutomatonOf, runShape_eq]
  rfl

/-! ## The counters of the loading phase -/

/-- The counters of the machine after the input of `n` symbols has been read. -/
def loadedCounters (M : CounterMachine) (n : Nat) : List Nat :=
  counterSet (List.replicate M.counterCount 0) 0 n

/-- The counters of the configuration the machine starts at when the input is a
word of `n` symbols are the counters the loading phase computes. -/
theorem loadedConfig_counters (M : CounterMachine) (n : Nat) :
    (loadedConfig M n).counters = loadedCounters M n := rfl

/-- Setting the first counter twice is the same as setting it once, to the last
value. -/
theorem counterSet_counterSet_zero (cs : List Nat) (v w : Nat) :
    counterSet (counterSet cs 0 v) 0 w = counterSet cs 0 w := by
  cases cs <;> rfl

/-- The value of the first counter after it has been set. -/
theorem counterAt_counterSet_zero (cs : List Nat) (v : Nat) (hlen : 0 < cs.length) :
    counterAt (counterSet cs 0 v) 0 = v := by
  cases cs with
  | nil => simp at hlen
  | cons y xs => rfl

/-- The first counter of a machine whose counters are all zero is zero. -/
theorem counterAt_replicate (cc : Nat) (hlen : 0 < cc) :
    counterAt (List.replicate cc 0) 0 = 0 := by
  cases cc with
  | zero => simp at hlen
  | succ cc' => rfl

/-- Reading one more symbol increments the first counter. -/
theorem loadCounters_set (cs : List Nat) (i : Nat) (hlen : 0 < cs.length) :
    loadCounters (counterSet cs 0 i) = counterSet cs 0 (i + 1) := by
  rw [loadCounters, counterAt_counterSet_zero cs i hlen, counterSet_counterSet_zero]

/-- The counters after `n` symbols have been read, starting from `cs`. -/
def loadCountersN : Nat → List Nat → List Nat
  | 0, cs => cs
  | n+1, cs => loadCountersN n (loadCounters cs)

/-- Reading `n` symbols adds `n` to the first counter. -/
theorem loadCountersN_counterSet (cs : List Nat) (n : Nat) (hlen : 0 < cs.length) :
    loadCountersN n cs = counterSet cs 0 (counterAt cs 0 + n) := by
  induction n generalizing cs with
  | zero =>
      cases cs with
      | nil => rfl
      | cons y xs => rfl
  | succ n ih =>
      have hlen' : 0 < (loadCounters cs).length := by
        rw [loadCounters, counterSet_length cs 0 (counterAt cs 0 + 1)]
        exact hlen
      have h1 := ih (loadCounters cs) hlen'
      rw [loadCounters, counterAt_counterSet_zero cs (counterAt cs 0 + 1) hlen] at h1
      have h2 : loadCountersN (n + 1) cs = loadCountersN n (loadCounters cs) := rfl
      rw [h2, loadCounters, h1, counterSet_counterSet_zero]
      congr 1
      omega

/-- The counters the loading phase computes are the counters of the machine
after the input of `n` symbols has been read. -/
theorem loadCountersN_loaded (M : CounterMachine) (hwf : M.WellFormed) (n : Nat) :
    loadCountersN n (List.replicate M.counterCount 0) = loadedCounters M n := by
  have hlen : 0 < (List.replicate M.counterCount 0).length := by simp [hwf.pos]
  have h0 : counterAt (List.replicate M.counterCount 0) 0 = 0 :=
    counterAt_replicate M.counterCount hwf.pos
  rw [loadCountersN_counterSet (List.replicate M.counterCount 0) n hlen]
  simp only [h0, Nat.zero_add, loadedCounters]

/-- Reading one more symbol, from the counters the loading phase has computed,
gives the counters of the next symbol. -/
theorem loadCounters_loaded (M : CounterMachine) (hwf : M.WellFormed) (n : Nat) :
    loadCounters (loadedCounters M n) = loadedCounters M (n + 1) := by
  have h1 : counterAt (counterSet (List.replicate M.counterCount 0) 0 n) 0 = n :=
    counterAt_counterSet_zero (List.replicate M.counterCount 0) n (by simp [hwf.pos])
  simp only [loadedCounters, loadCounters, h1, counterSet_counterSet_zero]

/-! ## The rules of the machine do not fire outside of the machine -/

/--
The matching of a pair fails when the matching of its second half fails, the
first half having matched.
-/
theorem matchTerm_pair_none' (l r : Expr) (a b : Value) (env env2 : Env)
    (h1 : matchTerm l a env = some env2) (h2 : matchTerm r b env2 = none) :
    matchTerm (.pair l r) (.pair a b) env = none := by
  simp only [matchTerm]
  simp [h1, h2]

/-- The rules of the machine do not match a transition that does not leave the
state of the machine. -/
theorem matchTerm_machinePattern_source (P : Expr) (src : String) (lab : Label)
    (dst : String) (v : Value) (hne : src ≠ machineName) :
    matchTerm (machinePattern P) (subject (Transition.mk src lab dst v)) Env.nil = none := by
  have hne' : src ≠ "m" := by simpa [machineName] using hne
  have h1 : matchTerm (.sym machineName) (.symbolOf src) Env.nil = none := by
    simp [matchTerm, matchSym, matchLiteralSymbol, Value.symbolOf, machineName, hne']
  have hleft : matchTerm (.pair (.sym machineName) .epsilon)
      (.pair (.symbolOf src) (.symbol lab)) Env.nil = none := by
    rw [matchTerm_pair_none _ _ _ _ _ h1]
  simp only [machinePattern, subject]
  rw [matchTerm_arrow_none _ _ _ _ _ hleft]

/-- The type check of the rules of the machine always succeeds. -/
theorem typeCompatibleImpl_machinePattern_source (P : Expr) (src : String) (lab : Label)
    (dst : String) (v : Value) :
    typeCompatibleImpl (machinePattern P) (subject (Transition.mk src lab dst v)) = true := by
  simp [typeCompatibleImpl, patternType, valueType, machinePattern, subject]

/-- None of the rules of an instruction fires on a transition that does not
leave the state of the machine. -/
theorem instructionRules_none_source (M : CounterMachine) (i : Nat) (instr : Instr)
    (src : String) (lab : Label) (dst : String) (v : Value) (st : String) (m : Automaton)
    (hne : src ≠ machineName) :
    fireOnce (instructionRules M i instr) (subject (Transition.mk src lab dst v)) st m b = none := by
  cases instr with
  | inc c target =>
      have hnone : tryFireRule (incrementRule M i c target)
          (subject (Transition.mk src lab dst v)) st m b = none := by
        exact tryFireRule_none (machinePattern (configPattern M i)) none
          [machineRemoval (machinePattern (configPattern M i)),
           machineInsertion (machineTerm machineName (configUpdate M target c 1))]
          (subject (Transition.mk src lab dst v)) st m
          (typeCompatibleImpl_machinePattern_source (configPattern M i) src lab dst v)
          (matchTerm_machinePattern_source (configPattern M i) src lab dst v hne)
      simp only [instructionRules, fireOnce]
      rw [hnone]
  | dec c zeroTarget nonzeroTarget =>
      have hnone1 : tryFireRule (zeroRule M i c zeroTarget)
          (subject (Transition.mk src lab dst v)) st m b = none := by
        exact tryFireRule_none (machinePattern (configZeroPattern M i c)) none
          [machineRemoval (machinePattern (configZeroPattern M i c)),
           machineInsertion (machineTerm machineName (configZeroValue M zeroTarget c))]
          (subject (Transition.mk src lab dst v)) st m
          (typeCompatibleImpl_machinePattern_source (configZeroPattern M i c) src lab dst v)
          (matchTerm_machinePattern_source (configZeroPattern M i c) src lab dst v hne)
      have hnone2 : tryFireRule (decrementRule M i c nonzeroTarget)
          (subject (Transition.mk src lab dst v)) st m b = none := by
        exact tryFireRule_none (machinePattern (configPattern M i)) none
          [machineRemoval (machinePattern (configPattern M i)),
           machineInsertion (machineTerm machineName (configUpdate M nonzeroTarget c (-1)))]
          (subject (Transition.mk src lab dst v)) st m
          (typeCompatibleImpl_machinePattern_source (configPattern M i) src lab dst v)
          (matchTerm_machinePattern_source (configPattern M i) src lab dst v hne)
      simp only [instructionRules, fireOnce]
      rw [hnone1]
      rw [hnone2]
  | halt accepts =>
      have hnone : tryFireRule (haltRule M i accepts)
          (subject (Transition.mk src lab dst v)) st m b = none := by
        exact tryFireRule_none (machinePattern (configPattern M i)) none
          [machineRemoval (machinePattern (configPattern M i)),
           machineInsertion (machineTerm (if accepts then acceptName else rejectName)
             (configPattern M i))]
          (subject (Transition.mk src lab dst v)) st m
          (typeCompatibleImpl_machinePattern_source (configPattern M i) src lab dst v)
          (matchTerm_machinePattern_source (configPattern M i) src lab dst v hne)
      simp only [instructionRules, fireOnce]
      rw [hnone]

/-- None of the rules of a list of instructions fires on a transition that does
not leave the state of the machine. -/
theorem machineRulesFrom_none_source (M : CounterMachine) (i : Nat) (instrs : List Instr)
    (src : String) (lab : Label) (dst : String) (v : Value) (st : String) (m : Automaton)
    (hne : src ≠ machineName) :
    fireOnce (machineRulesFrom M i instrs) (subject (Transition.mk src lab dst v)) st m b = none := by
  induction instrs generalizing i with
  | nil => rfl
  | cons instr rest ih =>
      have h1 : machineRulesFrom M i (instr :: rest)
          = instructionRules M i instr ++ machineRulesFrom M (i + 1) rest := rfl
      rw [h1, fireOnce_append]
      rw [instructionRules_none_source M i instr src lab dst v st m hne]
      exact ih (i + 1)

/-- None of the rules of the machine fires on a transition that does not leave
the state of the machine. -/
theorem machineRules_none_source (M : CounterMachine) (src : String) (lab : Label)
    (dst : String) (v : Value) (st : String) (m : Automaton) (hne : src ≠ machineName) :
    fireOnce (machineRules M) (subject (Transition.mk src lab dst v)) st m b = none := by
  have h := machineRulesFrom_none_source (b := b) M 0 M.instrs src lab dst v st m hne
  simpa [machineRules] using h

/-- The loading rule does not match the transition of the marker. -/
theorem matchTerm_loadPattern_marker (M : CounterMachine) (v : Value) :
    matchTerm (loadPattern M)
      (subject (Transition.mk loadName (.symbol markerName) machineName v)) Env.nil = none := by
  have h2 : matchTerm (.sym loadSymbol) (.symbol (.symbol markerName)) Env.nil = none := by
    simp [matchTerm, matchSym, matchLiteralSymbol, loadSymbol, markerName]
  have h1 : matchTerm (.sym loadName) (.symbolOf loadName) Env.nil = some Env.nil := by
    simp [matchTerm, matchSym, matchLiteralSymbol, Value.symbolOf, loadName]
  have hleft : matchTerm (.pair (.sym loadName) (.sym loadSymbol))
      (.pair (.symbolOf loadName) (.symbol (.symbol markerName))) Env.nil = none := by
    rw [matchTerm_pair_none' _ _ _ _ _ _ h1 h2]
  simp only [loadPattern, subject]
  rw [matchTerm_arrow_none _ _ _ _ _ hleft]

/-- The type check of the loading rule succeeds on the transition of the
marker. -/
theorem typeCompatibleImpl_loadPattern_marker (M : CounterMachine) (v : Value) :
    typeCompatibleImpl (loadPattern M)
      (subject (Transition.mk loadName (.symbol markerName) machineName v)) = true := by
  simp [typeCompatibleImpl, patternType, valueType, loadPattern, subject]

/-! ## The steps of the loading phase -/

/-- The step at the transition of the loading phase that reads a symbol: the
loading rule fires, the first counter of the machine grows by one, and the run
stays in the loading state. -/
theorem step_load (M : CounterMachine) (hwf : M.Encodable b) (cs : List Nat)
    (hlen : cs.length = M.counterCount) :
    ∃ (tr : Trace),
      step loadName (.symbol loadSymbol) (loadAutomatonOf M cs) (encodeStrategy M) b
        = ⟨some loadName, loadAutomatonOf M (loadCounters cs), tr⟩ := by
  have hlookup : lookup (loadAutomatonOf M cs) loadName (.symbol loadSymbol)
      = some (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)) := by
    rw [loadAutomatonOf]
    exact lookup_runShape_load_a ⟨M.start, cs⟩ ⟨M.start, cs⟩ machineName
  have hfire : fireOnce (encodeRules M)
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs) b
      = some ⟨counterEnvOn (counterNames M) cs Env.nil,
          loadAutomatonOf M (loadCounters cs),
          loadRuleTrace M (configValue ⟨M.start, loadCounters cs⟩)⟩ := by
    rw [encodeRules, fireOnce_append]
    simp only [fireOnce]
    rw [tryFireRule_loadRule M hwf cs loadName hlen]
  have hres : rewriteStep .first defaultMaxIterations (encodeRules M)
      (subject (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs) b
      = ⟨loadAutomatonOf M (loadCounters cs), true, true,
          loadRuleTrace M (configValue ⟨M.start, loadCounters cs⟩)⟩ := by
    simp only [rewriteStep]
    rw [hfire]
  have hlookup2 : lookup (loadAutomatonOf M (loadCounters cs)) loadName (.symbol loadSymbol)
      = some (Transition.mk loadName (.symbol loadSymbol) loadName
          (configValue ⟨M.start, loadCounters cs⟩)) := by
    rw [loadAutomatonOf]
    exact lookup_runShape_load_a ⟨M.start, loadCounters cs⟩ ⟨M.start, loadCounters cs⟩ machineName
  refine ⟨[traceStep loadName (.symbol loadSymbol)
      (Transition.mk loadName (.symbol loadSymbol) loadName (configValue ⟨M.start, cs⟩))]
      ++ loadRuleTrace M (configValue ⟨M.start, loadCounters cs⟩), ?_⟩
  simp only [step]
  rw [hlookup]
  simp only [encodeStrategy, hres]
  rw [hlookup2]
  rfl

/-- The step at the transition of the marker: no rule fires, and the run moves
to the state of the machine. -/
theorem step_marker (M : CounterMachine) (cs : List Nat) :
    ∃ (tr : Trace),
      step loadName (.symbol markerName) (loadAutomatonOf M cs) (encodeStrategy M) b
        = ⟨some machineName, loadAutomatonOf M cs, tr⟩ := by
  have hlookup : lookup (loadAutomatonOf M cs) loadName (.symbol markerName)
      = some (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)) := by
    rw [loadAutomatonOf]
    exact lookup_runShape_load_z ⟨M.start, cs⟩ ⟨M.start, cs⟩ machineName
  have hloadnone : tryFireRule (loadRule M)
      (subject (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs) b = none := by
    exact tryFireRule_none (loadPattern M) none
      [ machineInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
          (.pair (.sym loadName) (configUpdate M M.start 0 1)))
      , machineInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
          (.pair (.sym machineName) (configUpdate M M.start 0 1)))
      , machineInsertion (machineTerm machineName (configUpdate M M.start 0 1)) ]
      (subject (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs)
      (typeCompatibleImpl_loadPattern_marker M (configValue ⟨M.start, cs⟩))
      (matchTerm_loadPattern_marker M (configValue ⟨M.start, cs⟩))
  have hmachnone : fireOnce (machineRules M)
      (subject (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs) b = none :=
    machineRules_none_source M loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)
      loadName (loadAutomatonOf M cs) (by simp [loadName, machineName])
  have hfire : fireOnce (encodeRules M)
      (subject (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs) b = none := by
    rw [encodeRules, fireOnce_append]
    simp only [fireOnce]
    rw [hloadnone]
    exact hmachnone
  have hres : rewriteStep .first defaultMaxIterations (encodeRules M)
      (subject (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩)))
      loadName (loadAutomatonOf M cs) b
      = ⟨loadAutomatonOf M cs, false, false, []⟩ := by
    simp only [rewriteStep]
    rw [hfire]
  refine ⟨[traceStep loadName (.symbol markerName)
      (Transition.mk loadName (.symbol markerName) machineName (configValue ⟨M.start, cs⟩))]
      ++ [traceNoRule], ?_⟩
  simp only [step]
  rw [hlookup]
  simp only [encodeStrategy, hres]
  rfl

/-- The closure of the loading state: the run stays there. -/
theorem closeInternally_load (M : CounterMachine) (cs : List Nat) (fuel : Nat)
    (s : Option Strategy) (hfuel : 1 ≤ fuel) :
    closeInternally fuel loadName (loadAutomatonOf M cs) s b
      = some (fuel, loadName, loadAutomatonOf M cs, []) := by
  have hlookup : lookup (loadAutomatonOf M cs) loadName .internal = none := by
    rw [loadAutomatonOf]
    exact lookup_runShape_internal_none ⟨M.start, cs⟩ ⟨M.start, cs⟩ machineName loadName
      (by simp [loadName, machineName])
  exact closeInternally_none fuel loadName (loadAutomatonOf M cs) s hlookup hfuel

/-- The recognition of an empty input: the run comes to rest where it is, and
the input is accepted when that state is accepting. -/
theorem recognizeLoop_nil (fuel : Nat) (state : String) (m : Automaton) (s : Option Strategy)
    (hfuel : 1 ≤ fuel) :
    recognizeLoop fuel [] state m s b = some (memString state m.accepting, []) := by
  cases fuel with
  | zero => omega
  | succ f => rfl

/--
The loading phase: the run reads the symbols one at a time, and the first
counter of the machine grows by one at every symbol.

The budget of the run is `k + n`: the run spends one unit of it on every
symbol it reads, and it has `k` units left when it reaches the rest of the
input.
-/
theorem recognizeLoop_load (M : CounterMachine) (hwf : M.Encodable b)
    (n k : Nat) (rest : List String) (cs : List Nat)
    (hlen : cs.length = M.counterCount)
    (accepted : Bool) (tr : Trace)
    (hfin : recognizeLoop k rest loadName (loadAutomatonOf M (loadCountersN n cs))
        (encodeStrategy M) b = some (accepted, tr))
    (hk : 1 ≤ k) :
    ∃ (tr' : Trace),
      recognizeLoop (k + n) (List.replicate n loadSymbol ++ rest) loadName
          (loadAutomatonOf M cs) (encodeStrategy M) b
        = some (accepted, tr') := by
  induction n generalizing k cs with
  | zero =>
      refine ⟨tr, ?_⟩
      have h0 : loadCountersN 0 cs = cs := rfl
      rw [h0] at hfin
      simp only [Nat.add_zero, List.replicate_zero, List.nil_append]
      exact hfin
  | succ n ih =>
      have hlen1 : (loadCounters cs).length = M.counterCount := by
        rw [loadCounters, counterSet_length cs 0 (counterAt cs 0 + 1)]
        exact hlen
      have h2 : loadCountersN (Nat.succ n) cs = loadCountersN n (loadCounters cs) := rfl
      rw [h2] at hfin
      obtain ⟨tr2, h2'⟩ := ih k (loadCounters cs) hlen1 hfin hk
      obtain ⟨tr1, hstep⟩ := step_load M hwf cs hlen
      refine ⟨tr1 ++ tr2, ?_⟩
      rw [Nat.add_succ]
      rw [List.replicate_succ, List.cons_append]
      simp only [recognizeLoop]
      rw [hstep]
      simp only
      rw [closeInternally_load M (loadCounters cs) (k + n) (encodeStrategy M) (by omega)]
      simp only
      rw [h2']
      simp only [List.append_nil]

/--
The marker starts the machine: the run follows the internal transition of the
machine, and comes to rest in the accepting or in the rejecting state.
-/
theorem recognizeLoop_marker (M : CounterMachine) (hwf : M.Encodable b)
    (n : Nat) (accepts : Bool) (σs : List Config)
    (hcomp : Computation M accepts (loadedConfig M n) σs)
    (fuel : Nat) (hfuel : σs.length + 2 ≤ fuel) :
    ∃ (tr : Trace),
      recognizeLoop fuel [markerName] loadName (loadAutomatonOf M (loadedCounters M n))
          (encodeStrategy M) b = some (accepts, tr) := by
  have hlen' : (loadedCounters M n).length = M.counterCount := by
    rw [loadedCounters, counterSet_length]
    simp
  obtain ⟨trm, hstep⟩ := step_marker M (loadedCounters M n)
  cases fuel with
  | zero => omega
  | succ f =>
      have hf : σs.length + 1 ≤ f := by omega
      obtain ⟨tr, hclose⟩ := closeInternally_machine M hwf
        ⟨M.start, loadedCounters M n⟩ accepts ⟨M.start, loadedCounters M n⟩ σs machineName
        f hlen' hcomp hf
      have hshape : loadAutomatonOf M (loadedCounters M n)
          = runShape ⟨M.start, loadedCounters M n⟩ ⟨M.start, loadedCounters M n⟩ machineName := rfl
      have hclose' : closeInternally f machineName (loadAutomatonOf M (loadedCounters M n))
          (encodeStrategy M) b
          = some ⟨f - σs.length, (if accepts then acceptName else rejectName),
              runShape ⟨M.start, loadedCounters M n⟩ (lastConfig σs)
                (if accepts then acceptName else rejectName), tr⟩ := by
        rw [hshape]
        exact hclose
      refine ⟨trm ++ tr, ?_⟩
      simp only [recognizeLoop]
      rw [hstep]
      simp only
      rw [hclose']
      simp only
      rw [recognizeLoop_nil (f - σs.length) (if accepts then acceptName else rejectName)
        (runShape ⟨M.start, loadedCounters M n⟩ (lastConfig σs)
          (if accepts then acceptName else rejectName)) (encodeStrategy M) (by omega)]
      simp only
      cases accepts with
      | false =>
          simp [memString, runShape, encodedAutomaton, Automaton.accepting,
            acceptName, rejectName]
      | true =>
          simp [memString, runShape, encodedAutomaton, Automaton.accepting,
            acceptName, rejectName]

/--
The forward half of the paper's theorem of Turing-completeness: the encoded
program accepts the encoded word when the machine accepts it.
-/
theorem acceptedResult_of_computation (M : CounterMachine) (hwf : M.Encodable b)
    (n : Nat) (accepts : Bool) (σs : List Config)
    (hcomp : Computation M accepts (loadedConfig M n) σs)
    (F : Nat) (hF : n + σs.length + 2 ≤ F) :
    acceptedResult (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M) (encodeStrategy M)
      (b.withMaxSteps F) = some accepts := by
  cases F with
  | zero => omega
  | succ f =>
      have hwfF : M.Encodable (b.withMaxSteps (Nat.succ f)) := hwf.withMaxSteps _
      have hf : n + σs.length + 1 ≤ f := by omega
      have hk : 1 ≤ Nat.succ f - n := by omega
      have hkm : σs.length + 2 ≤ Nat.succ f - n := by omega
      have hlen : (List.replicate M.counterCount 0).length = M.counterCount := by simp
      have hload : loadCountersN n (List.replicate M.counterCount 0) = loadedCounters M n :=
        loadCountersN_loaded M hwf.wellFormed n
      have hmarker : ∃ (tr : Trace),
          recognizeLoop (Nat.succ f - n) [markerName] loadName
              (loadAutomatonOf M (loadedCounters M n)) (encodeStrategy M)
              (b.withMaxSteps (Nat.succ f))
            = some (accepts, tr) :=
        recognizeLoop_marker (b := b.withMaxSteps (Nat.succ f)) M hwfF n accepts σs hcomp
          (Nat.succ f - n) hkm
      obtain ⟨tr, hmarker⟩ := hmarker
      rw [← hload] at hmarker
      have hloadres : ∃ (tr' : Trace),
          recognizeLoop ((Nat.succ f - n) + n) (List.replicate n loadSymbol ++ [markerName]) loadName
              (loadAutomatonOf M (List.replicate M.counterCount 0)) (encodeStrategy M)
              (b.withMaxSteps (Nat.succ f))
            = some (accepts, tr') :=
        recognizeLoop_load (b := b.withMaxSteps (Nat.succ f)) M hwfF n (Nat.succ f - n) [markerName]
          (List.replicate M.counterCount 0) hlen accepts tr hmarker hk
      obtain ⟨tr', hloadres⟩ := hloadres
      have hsum : (Nat.succ f - n) + n = f + 1 := by
        have h1 : (Nat.succ f - n) + n = Nat.succ f := Nat.sub_add_cancel (by omega)
        rw [h1, Nat.succ_eq_add_one]
      have hauto : loadAutomaton M = loadAutomatonOf M (List.replicate M.counterCount 0) := rfl
      have hstart : (loadAutomaton M).start = loadName := by
        rw [hauto, loadAutomatonOf, runShape_eq]
        rfl
      have hrec : recognize (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M)
          (encodeStrategy M) (b.withMaxSteps (Nat.succ f)) = some (accepts, tr') := by
        unfold recognize
        rw [show (b.withMaxSteps (Nat.succ f)).maxSteps = Nat.succ f from rfl]
        rw [hstart]
        simp only [recognizeAux]
        rw [hauto]
        rw [closeInternally_load (b := b.withMaxSteps (Nat.succ f)) M
          (List.replicate M.counterCount 0) (f + 1) (encodeStrategy M) (by omega)]
        simp only
        rw [encodeInput]
        simp only [List.length_replicate]
        rw [← hsum]
        rw [hloadres]
        simp only [List.nil_append]
      unfold acceptedResult
      rw [hrec]
      rfl

/-! ## The relation to the run of the machine -/

/--
A machine that takes a step does not halt.
-/
theorem halt_none_of_step (M : CounterMachine) (c c' : Config) (h : M.step c = some c') :
    M.halt c = none := by
  cases hn : nth M.instrs c.state with
  | none => simp [CounterMachine.step, hn] at h
  | some instr =>
      cases instr with
      | inc i target => simp [CounterMachine.halt, hn]
      | dec i zt nt => simp [CounterMachine.halt, hn]
      | halt a => simp [CounterMachine.step, hn] at h

/--
The run of a machine that halts ends at once, and the halt counts as one of
the instructions the machine executes.
-/
theorem runTo_halt (M : CounterMachine) (c : Config) (accepts : Bool) (k : Nat)
    (h : M.halt c = some accepts) :
    M.runTo (Nat.succ k) c = some ⟨accepts, 1, c⟩ := by
  rw [CounterMachine.runTo.eq_2]
  rw [h]

/--
The run of a machine that takes a step goes on from the configuration that
follows.
-/
theorem runTo_step (M : CounterMachine) (c c' : Config) (k : Nat) (r : MachineRun)
    (hstep : M.step c = some c') (hr : M.runTo (k + 1) c' = some r) :
    M.runTo (Nat.succ (Nat.succ k)) c = some ⟨r.outcome, r.steps + 1, r.final⟩ := by
  have hhalt : M.halt c = none := halt_none_of_step M c c' hstep
  rw [CounterMachine.runTo.eq_2]
  rw [hhalt]
  simp only
  rw [hstep]
  simp only
  rw [hr]

/--
A computation of the machine is a run of the machine: the machine executes one
instruction per configuration of the computation, and the halt counts as one
instruction.
-/
theorem runTo_of_computation (M : CounterMachine) (accepts : Bool) (σ : Config) (σs : List Config)
    (hcomp : Computation M accepts σ σs) :
    M.runTo (Nat.succ σs.length) σ = some ⟨accepts, σs.length, lastConfig σs⟩ := by
  induction hcomp with
  | halt hhalt =>
      rename_i c
      have h1 := runTo_halt M c accepts 1 hhalt
      have h2 : Nat.succ [c].length = Nat.succ 1 := rfl
      rw [← h2] at h1
      have h3 : lastConfig [c] = c := rfl
      rw [h3]
      exact h1
  | step hstepM hr ih =>
      rename_i c c' rest
      have hlast : lastConfig (c' :: rest) = lastConfig rest :=
        lastConfig_cons c' rest hr.ne_nil
      have hrun : M.runTo (rest.length + 1) c' = some ⟨accepts, rest.length, lastConfig rest⟩ := ih
      have h1 := runTo_step M c c' rest.length ⟨accepts, rest.length, lastConfig rest⟩
        hstepM hrun
      have h2 : Nat.succ (Nat.succ rest.length) = Nat.succ (rest.length + 1) := rfl
      rw [← h2] at h1
      simp only [List.length_cons] at ⊢
      rw [hlast] at ⊢
      exact h1

/--
A run of the machine that halts is a computation of the machine.
-/
theorem computation_of_runTo (M : CounterMachine) (fuel : Nat) (σ : Config) (r : MachineRun)
    (h : M.runTo fuel σ = some r) :
    ∃ (σs : List Config), Computation M r.outcome σ σs ∧ σs.length = r.steps
      ∧ lastConfig σs = r.final := by
  induction fuel generalizing σ r with
  | zero => simp [CounterMachine.runTo] at h
  | succ k ih =>
      cases hn : M.halt σ with
      | none =>
          cases hs : M.step σ with
          | none => simp [CounterMachine.runTo, hn, hs] at h
          | some σ' =>
              have hrec : ∃ (r' : MachineRun), M.runTo k σ' = some r'
                  ∧ r = ⟨r'.outcome, r'.steps + 1, r'.final⟩ := by
                rw [CounterMachine.runTo.eq_2] at h
                rw [hn] at h
                rw [hs] at h
                simp only at h
                have hne : M.runTo k σ' ≠ none := by
                  intro hn2
                  rw [hn2] at h
                  simp at h
                obtain ⟨r', hrun'⟩ := Option.ne_none_iff_exists.mp hne
                have hrun : M.runTo k σ' = some r' := hrun'.symm
                rw [hrun] at h
                simp only at h
                exact ⟨r', hrun, (Option.some.inj h).symm⟩
              obtain ⟨r', hrun, hr⟩ := hrec
              obtain ⟨σs, hcomp, hlen, hlast⟩ := ih σ' r' hrun
              rw [hr]
              refine ⟨σ' :: σs, Computation.step hs hcomp, ?_, ?_⟩
              · simp only [List.length_cons]
                omega
              · rw [lastConfig_cons _ _ hcomp.ne_nil, hlast]
      | some accepts =>
          have hr : r = ⟨accepts, 1, σ⟩ := by
            rw [CounterMachine.runTo.eq_2] at h
            rw [hn] at h
            simp only at h
            exact (Option.some.inj h).symm
          rw [hr]
          exact ⟨[σ], Computation.halt hn, by simp, rfl⟩

/--
The forward half of the theorem of Turing-completeness of the paper, in the
terms of the run of the machine: when the machine halts on the word that has
been loaded, the encoded program accepts the encoded word exactly when the
machine accepts it.
-/
theorem acceptedResult_of_runTo (M : CounterMachine) (hwf : M.Encodable b)
    (n : Nat) (fuel : Nat) (r : MachineRun)
    (h : M.runTo fuel (loadedConfig M n) = some r)
    (F : Nat) (hF : n + r.steps + 2 ≤ F) :
    acceptedResult (encodeInput (List.replicate n loadSymbol)) (loadAutomaton M) (encodeStrategy M)
      (b.withMaxSteps F) = some r.outcome := by
  obtain ⟨σs, hcomp, hlen, hlast⟩ := computation_of_runTo M fuel (loadedConfig M n) r h
  have hF' : n + σs.length + 2 ≤ F := by omega
  exact acceptedResult_of_computation M hwf n r.outcome σs hcomp F hF'

end

end Quiver
