/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Programs

public meta import Quiver.Programs

/-!
# The results of the examples of the reference implementation

Every theorem of this module is a computation: the result of a recognition,
or the trace of a run, is *equal* to the one the reference implementation
prints.

The traces are the ones the reference implementation prints, minus the last
line, which is the result of the recognition: the result is the first
component of the value `recognize` returns, and it is checked by the same
theorem.

The programs themselves are in `Quiver.Programs`.
-/

namespace Quiver

@[expose] public section

/-! ## The two programs without rules -/

/-- The results of `simple.quiver`: the word `ab` is the only one it
accepts. -/
theorem simple_tab :
    accepts ["a", "b"] simpleAutomaton none = true ∧
    accepts ["a", "a", "b", "b", "c", "c"] simpleAutomaton none = false ∧
    accepts ["a", "b", "c"] simpleAutomaton none = false ∧
    accepts ["a", "a", "a", "b", "b", "b", "c", "c", "c"] simpleAutomaton none = false ∧
    accepts ["a"] simpleAutomaton none = false ∧
    accepts ["a", "a", "b", "b"] simpleAutomaton none = false ∧
    accepts ["a", "c"] simpleAutomaton none = false ∧
    accepts ["b"] simpleAutomaton none = false ∧
    accepts ["a", "a", "b", "b", "c", "c", "d"] simpleAutomaton none = false ∧
    accepts [] simpleAutomaton none = false := by native_decide

/-- The results of `rec.quiver`: it accepts the words of `a⁺b⁺c⁺`. -/
theorem rec_tab :
    accepts ["a", "b"] recAutomaton none = false ∧
    accepts ["a", "a", "b", "b", "c", "c"] recAutomaton none = true ∧
    accepts ["a", "b", "c"] recAutomaton none = true ∧
    accepts ["a", "a", "a", "b", "b", "b", "c", "c", "c"] recAutomaton none = true ∧
    accepts ["a"] recAutomaton none = false ∧
    accepts ["a", "a", "b", "b"] recAutomaton none = false ∧
    accepts ["a", "c"] recAutomaton none = false ∧
    accepts ["b"] recAutomaton none = false ∧
    accepts ["a", "a", "b", "b", "c", "c", "d"] recAutomaton none = false ∧
    accepts [] recAutomaton none = false := by native_decide

/-! ## The trace of `abn.quiver` -/

/-- The trace of `abn.quiver` on the word `aabb`. -/
theorem abn_trace :
    recognize ["a", "a", "b", "b"] abnAutomaton (firstStrategy abnRules) = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q0,0)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q0,1)",
      "trace   insert transition (q0,b)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace step state=q0 symbol=a transition=(q0,a)->(q0,1)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q0,2)",
      "trace   insert transition (q0,b)->(q1,2)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace step state=q0 symbol=b transition=(q0,b)->(q1,2)",
      "trace   insert transition (q0,b)->(q1,1)",
      "trace   insert transition (q1,b)->(q1,1)",
      "trace   rule fired: (q0,b) -> ($x,$n)",
      "trace step state=q1 symbol=b transition=(q1,b)->(q1,1)",
      "trace   insert transition (q1,b)->(q2,0)",
      "trace   rule fired: (q1,b) -> ($x,1)"
    ]) := by native_decide

/-- The results of `abn.quiver`: the program accepts the words of `aⁿbⁿ`. -/
theorem abn_tab :
    accepts ["a", "b"] abnAutomaton (firstStrategy abnRules) = true ∧
    accepts ["a", "a", "b", "b"] abnAutomaton (firstStrategy abnRules) = true ∧
    accepts ["a", "a", "a", "b", "b", "b"] abnAutomaton (firstStrategy abnRules) = true ∧
    accepts ["a", "a", "b"] abnAutomaton (firstStrategy abnRules) = false ∧
    accepts ["a", "b", "b"] abnAutomaton (firstStrategy abnRules) = false ∧
    accepts ["a", "a", "a", "b", "b", "b", "b"] abnAutomaton (firstStrategy abnRules) = false ∧
    accepts ["a"] abnAutomaton (firstStrategy abnRules) = false ∧
    accepts ["b"] abnAutomaton (firstStrategy abnRules) = false := by native_decide

/-! ## The three adaptive actions -/

/-- The trace of `adaptive-insert.quiver` on the word `ab`. -/
theorem adaptiveInsert_trace :
    recognize ["a", "b"] adaptiveInsertAutomaton (firstStrategy adaptiveInsertRules) =
      some (true, [
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,0)",
        "trace   insert transition (q0,b)->(q1,0)",
        "trace   rule fired: (q0,a) -> ($x,$n)",
        "trace step state=q0 symbol=b transition=(q0,b)->(q1,0)",
        "trace   no rule fired"
      ]) := by native_decide

/-- The trace of `adaptive-threshold.quiver` on the word `aaaa`. -/
theorem adaptiveThreshold_trace :
    recognize ["a", "a", "a", "a"] adaptiveThresholdAutomaton
      (firstStrategy adaptiveThresholdRules) = some (true, [
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,0)",
        "trace   remove transition (q0,a)->*",
        "trace   insert transition (q0,a)->(q0,1)",
        "trace   rule fired: (q0,a) -> ($x,$n)",
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,1)",
        "trace   remove transition (q0,a)->*",
        "trace   insert transition (q0,a)->(q0,2)",
        "trace   rule fired: (q0,a) -> ($x,$n)",
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,2)",
        "trace   remove transition (q0,a)->*",
        "trace   insert transition (q0,a)->(q0,3)",
        "trace   rule fired: (q0,a) -> ($x,$n)",
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,3)",
        "trace   remove transition (q0,a)->*",
        "trace   insert transition (q0,a)->(q2,0)",
        "trace   rule fired: (q0,a) -> ($x,3)"
      ]) := by native_decide

/-- The results of `adaptive-threshold.quiver`: the fourth `a` is accepted. -/
theorem adaptiveThreshold_tab :
    accepts ["a", "a", "a", "a"] adaptiveThresholdAutomaton (firstStrategy adaptiveThresholdRules) = true ∧
    accepts ["a", "a", "a"] adaptiveThresholdAutomaton (firstStrategy adaptiveThresholdRules) = false ∧
    accepts ["a", "a", "a", "a", "a"] adaptiveThresholdAutomaton
      (firstStrategy adaptiveThresholdRules) = false := by native_decide

/-- The trace of `adaptive-remove.quiver` on the word `aaa`. -/
theorem adaptiveRemove_trace :
    recognize ["a", "a", "a"] adaptiveRemoveAutomaton (firstStrategy adaptiveRemoveRules) =
      some (false, [
        "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
        "trace   no rule fired",
        "trace step state=q1 symbol=a transition=(q1,a)->(q1,0)",
        "trace   remove transition (q1,a)->*",
        "trace   rule fired: (q1,a) -> ($x,$n)",
        "trace step state=q1 symbol=a transition=NULL (no transition)"
      ]) := by native_decide

/-! ## The remaining constructs -/

/-- The output of `primitives.quiver` on the word `abc`: three lines are
printed, and the input is accepted. -/
theorem primitives_output :
    (recognize ["a", "b", "c"] primitivesAutomaton (firstStrategy primitivesRules)).map
        (fun p => p.2) = some ([
          "trace step state=q0 symbol=a transition=(q0,a)->(q0,0)",
          "q0",
          "trace   insert transition (q0,a)->(q0,1)",
          "trace   rule fired: (q0,a) -> ($x,$n)",
          "trace step state=q0 symbol=b transition=(q0,b)->(q1,0)",
          "[seq (b,q1),(a,q0)]",
          "trace   insert transition (q0,b)->(q1,1)",
          "trace   rule fired: (q0,b) -> ($x,$n)",
          "trace step state=q1 symbol=c transition=(q1,c)->(q2,0)",
          "<automaton states=3 transitions=4>",
          "trace   insert transition (q2,c)->(q2,0)",
          "trace   rule fired: (q1,c) -> ($x,$n)"
        ]) ∧
    (recognize ["a", "b", "c"] primitivesAutomaton (firstStrategy primitivesRules)).map
        (fun p => emittedLines p.2) = some ([
          "q0",
          "[seq (b,q1),(a,q0)]",
          "<automaton states=3 transitions=4>"
        ]) := by native_decide

/-- The trace of `seq.quiver` on the word `ab`. -/
theorem seq_trace :
    recognize ["a", "b"] seqAutomaton (firstStrategy seqRules) = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "trace   insert transition (q1,b)->(q2,[seq q1,0])",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace step state=q1 symbol=b transition=(q1,b)->(q2,[seq q1,0])",
      "[seq q1,0]",
      "trace   rule fired: (q1,b) -> ($to,[seq $from,$n])"
    ]) := by native_decide

/-- The trace of `sweep.quiver` on the word `bz`. -/
theorem sweep_trace :
    recognize ["b", "z"] sweepAutomaton (firstStrategy sweepRules) = some (true, [
      "trace step state=q0 symbol=b transition=(q0,b)->(q1,0)",
      "trace   no rule fired",
      "trace step state=q1 symbol=z transition=(q1,z)->(q2,0)",
      "trace   sweep: (q0,$s) -> ($t,$v) on (q0,a)->(q0,0)",
      "a",
      "trace   insert transition (q0,a)->(q2,0)",
      "trace   sweep: (q0,$s) -> ($t,$v) on (q0,b)->(q1,0)",
      "b",
      "trace   insert transition (q0,b)->(q2,0)",
      "trace   sweep: (q0,$s) -> ($t,$v) on (q0,c)->(q1,0)",
      "c",
      "trace   insert transition (q0,c)->(q2,0)",
      "trace   rule fired: (q1,z) -> ($to,$n)"
    ]) := by native_decide

/-- The trace of `set.quiver` on the word `ab`. -/
theorem set_trace :
    recognize ["a", "b"] setAutomaton (firstStrategy setRules) = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q0,{b,c})",
      "{b,c}",
      "trace   insert transition (q0,b)->(q1,0)",
      "trace   insert transition (q0,c)->(q1,0)",
      "trace   rule fired: (q0,a) -> ($to,%syms)",
      "trace step state=q0 symbol=b transition=(q0,b)->(q1,0)",
      "trace   sweep: (q0,%s) -> ($t,$v) on (q0,a)->(q0,{b,c})",
      "trace   sweep: (q0,%s) -> ($t,$v) on (q0,b)->(q1,0)",
      "trace   sweep: (q0,%s) -> ($t,$v) on (q0,c)->(q1,0)",
      "{a,b,c}",
      "trace   insert transition (q0,b)->(q1,{a,b,c})",
      "trace   rule fired: (q0,b) -> ($to,$n)"
    ]) := by native_decide

/-- The results of `set.quiver`. -/
theorem set_tab :
    accepts ["a", "b"] setAutomaton (firstStrategy setRules) = true ∧
    accepts ["a", "c"] setAutomaton (firstStrategy setRules) = true ∧
    accepts ["a", "d"] setAutomaton (firstStrategy setRules) = false ∧
    accepts ["a"] setAutomaton (firstStrategy setRules) = false := by native_decide

/-- The trace of `strategy.quiver` on the word `a`: the `repeat` strategy
fires the rule three times. -/
theorem strategy_trace :
    recognize ["a"] strategyAutomaton strategyRepeat = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)"
    ]) := by native_decide

/-! ## The non-deterministic recognition -/

/-- The trace of `nondet.quiver` on the word `a`, in the non-deterministic
mode: both paths are followed. -/
theorem nondet_trace :
    recognizeNondet ["a"] nondetAutomaton none = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "trace   no rule fired",
      "trace step state=q0 symbol=a transition=(q0,a)->(q2,0)",
      "trace   no rule fired"
    ]) := by native_decide

/-- The deterministic and the non-deterministic results of `nondet.quiver`. -/
theorem nondet_tab :
    accepts ["a"] nondetAutomaton none = false ∧
    accepts ["a", "b"] nondetAutomaton none = false ∧
    accepts ["a", "c"] nondetAutomaton none = false ∧
    accepts ["b"] nondetAutomaton none = false ∧
    acceptsNondet ["a"] nondetAutomaton none = true ∧
    acceptsNondet ["a", "b"] nondetAutomaton none = false ∧
    acceptsNondet ["a", "c"] nondetAutomaton none = false ∧
    acceptsNondet ["b"] nondetAutomaton none = false := by native_decide

/-- The trace of `nondet-adaptive.quiver` on the word `ab`, in the
non-deterministic mode. -/
theorem nondetAdaptive_trace :
    recognizeNondet ["a", "b"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) =
      some (true, [
        "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
        "trace   no rule fired",
        "trace step state=q0 symbol=a transition=(q0,a)->(q2,0)",
        "trace   no rule fired",
        "trace step state=q1 symbol=b transition=(q1,b)->(q1,0)",
        "trace   remove transition (q1,b)->*",
        "trace   insert transition (q1,b)->(q3,0)",
        "trace   rule fired: (q1,b) -> ($x,$n)",
        "trace step state=q2 symbol=b transition=NULL (no transition)"
      ]) := by native_decide

/-- The deterministic and the non-deterministic results of
`nondet-adaptive.quiver`. -/
theorem nondetAdaptive_tab :
    accepts ["a", "b"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) = true ∧
    accepts ["a", "c"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) = false ∧
    accepts ["a"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) = false ∧
    acceptsNondet ["a", "b"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) = true ∧
    acceptsNondet ["a", "c"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) = true ∧
    acceptsNondet ["a"] nondetAdaptiveAutomaton (firstStrategy nondetAdaptiveRules) = false := by
  native_decide

/-! ## The programs that exercise the constructs -/

/-- The result of `guard.quiver`: the `b` is accepted only after an `a`. -/
theorem guard_tab :
    accepts ["a", "b"] guardAutomaton (firstStrategy guardRules) = true ∧
    accepts ["b"] guardAutomaton (firstStrategy guardRules) = false := by native_decide

/-- The result of `guard-literal.quiver`: the rule whose guard is `true`
fires, and the one whose guard is `false` does not. -/
theorem guardLiteral_tab :
    accepts ["a"] guardLiteralAutomaton (firstStrategy guardLiteralRules) = true := by native_decide

/-- The output of `emit.quiver` on the word `aab`: the counter is printed. -/
theorem emit_output :
    (recognize ["a", "a", "b"] emitAutomaton (firstStrategy emitRules)).map
        (fun p => emittedLines p.2) = some (["1", "2"]) := by native_decide

/-- The result of `closure.quiver`: the closure is applied to `21`. -/
theorem closure_tab :
    accepts ["a", "b", "c"] closureAutomaton (firstStrategy closureRules) = true ∧
    accepts ["a", "b"] closureAutomaton (firstStrategy closureRules) = false ∧
    accepts ["a"] closureAutomaton (firstStrategy closureRules) = false := by native_decide

/-- The result of `binding.quiver`: the binding names the transition that the
rule removes. -/
theorem binding_tab :
    accepts ["a", "b"] bindingAutomaton (firstStrategy bindingRules) = true ∧
    accepts ["a"] bindingAutomaton (firstStrategy bindingRules) = false ∧
    accepts ["b"] bindingAutomaton (firstStrategy bindingRules) = false ∧
    accepts ["a", "a"] bindingAutomaton (firstStrategy bindingRules) = false := by native_decide

/-- The output of `inspect.quiver` on the word `ab`: the four inspection
primitives print four lines. -/
theorem inspect_output :
    (recognize ["a", "b"] inspectAutomaton (firstStrategy inspectRules)).map
        (fun p => emittedLines p.2) = some (["[seq q0,q1]", "[seq a,b]", "2", "true"]) := by
  native_decide

/-! ## The newest constructs of the language -/

/--
The trace of `fresh.quiver` on the word `ab`: the run rewrites the first
transition so that it leads to a state the generator mints, and the sweep
gives the fresh state a transition of its own.
-/
theorem fresh_trace :
    recognize ["a", "b"] freshAutomaton (firstStrategy freshRules) = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "trace   insert transition (q0,a)->(g0,0)",
      "trace   sweep: (q0,$sym) -> ($target,$v) on (q0,a)->(g0,0)",
      "trace   insert transition (g0,b)->(q2,0)",
      "trace   rule fired: (q0,a) -> ($to,$n)",
      "trace step state=g0 symbol=b transition=(g0,b)->(q2,0)",
      "trace   no rule fired"
    ]) := by native_decide

/-- The result of `fresh.quiver`: the word `ab` is accepted, and the word `a`
alone is not, because the fresh state has no transition on `b` of its own
before the sweep gives it one. -/
theorem fresh_tab :
    accepts ["a", "b"] freshAutomaton (firstStrategy freshRules) = true ∧
    accepts ["a"] freshAutomaton (firstStrategy freshRules) = false := by native_decide

/-- The generator of `fresh.quiver` mints the name `g0`, and the automaton it
returns is the automaton with that state added to it. -/
theorem fresh_generator :
    (evalExpr defaultEvalFuel .freshState Env.nil "q0" freshAutomaton).map
      (fun r => r.2.1.states) = some (freshAutomaton.states ++ ["g0"]) := by
  native_decide

/--
The trace of `input.quiver` on the input it declares: the program declares the
word `ab`, and the run on it accepts.
-/
theorem input_trace :
    recognize inputDeclared inputAutomaton none = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "trace   no rule fired",
      "trace step state=q1 symbol=b transition=(q1,b)->(q2,0)",
      "trace   no rule fired"
    ]) := by native_decide

/--
The trace of `symbols.quiver` on the word `golf epsilon`: the three labels are
rendered as the interpreter renders them, the plain name bare, the internal
marker bare as well, and the quoted name quoted.
-/
theorem symbols_trace :
    recognize symbolsInput symbolsAutomaton none = some (true, [
      "trace step state=q0 symbol=golf transition=(q0,golf)->(q1,0)",
      "trace   no rule fired",
      "trace step state=q1 symbol=epsilon transition=(q1,epsilon)->(q2,0)",
      "trace   no rule fired",
      "trace step state=q2 symbol=\"epsilon\" transition=(q2,\"epsilon\")->(q3,0)",
      "trace   no rule fired"
    ]) := by native_decide

/-- The result of `symbols.quiver`: the word it reads is accepted, and the
internal marker never enters the input. -/
theorem symbols_tab :
    accepts symbolsInput symbolsAutomaton none = true ∧
    accepts ["golf"] symbolsAutomaton none = false := by native_decide

/--
The trace of `nondet-repeat.quiver` on the word `a`, in the non-deterministic
mode: the rule fires three times on each path, because the strategy is
`repeat max 3`.
-/
theorem nondetRepeat_trace :
    recognizeNondet ["a"] nondetRepeatAutomaton (some nondetRepeatStrategy) = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q1,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace step state=q0 symbol=a transition=(q0,a)->(q2,0)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q2,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q2,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace   remove transition (q0,a)->*",
      "trace   insert transition (q0,a)->(q2,1)",
      "trace   rule fired: (q0,a) -> ($x,$n)"
    ]) := by native_decide

/-- The result of `nondet-repeat.quiver`: the word `a` is accepted, because
both paths end in an accepting state. -/
theorem nondetRepeat_tab :
    acceptsNondet ["a"] nondetRepeatAutomaton (some nondetRepeatStrategy) = true ∧
    acceptsNondet ["b"] nondetRepeatAutomaton (some nondetRepeatStrategy) = false := by native_decide

/--
The trace of `nondet-strategy.quiver` on the word `a`, in the non-deterministic
mode: the strategy is `all`, so the rule fires once on each path, and the
value it prints appears twice.
-/
theorem nondetStrategy_trace :
    recognizeNondet ["a"] nondetStrategyAutomaton (some nondetStrategyStrategy) = some (true, [
      "trace step state=q0 symbol=a transition=(q0,a)->(q1,0)",
      "1",
      "trace   rule fired: (q0,a) -> ($x,$n)",
      "trace step state=q0 symbol=a transition=(q0,a)->(q2,0)",
      "1",
      "trace   rule fired: (q0,a) -> ($x,$n)"
    ]) := by native_decide

/-- The result of `nondet-strategy.quiver`: the word `a` is accepted, and the
value the rule prints appears once per path. -/
theorem nondetStrategy_tab :
    acceptsNondet ["a"] nondetStrategyAutomaton (some nondetStrategyStrategy) = true ∧
    acceptsNondet ["b"] nondetStrategyAutomaton (some nondetStrategyStrategy) = false ∧
    (recognizeNondet ["a"] nondetStrategyAutomaton (some nondetStrategyStrategy)).map
        (fun p => emittedLines p.2) = some (["1", "1"]) := by native_decide

/-! ## The counter machine -/

/--
The trace of `counter-machine.quiver` on the word `aaz`: the whole
computation of the machine, one internal step per instruction.
-/
theorem counterMachine_trace :
    recognize ["a", "a", "z"] counterMachineAutomaton (firstStrategy counterMachineRules) =
      some (true, [
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,(0,0))",
        "trace   insert transition (q0,a)->(q0,(1,0))",
        "trace   insert transition (q0,z)->(L1,(1,0))",
        "trace   rule fired: (q0,a) -> ($to,($c1,$c2))",
        "trace step state=q0 symbol=a transition=(q0,a)->(q0,(1,0))",
        "trace   insert transition (q0,a)->(q0,(2,0))",
        "trace   insert transition (q0,z)->(L1,(2,0))",
        "trace   rule fired: (q0,a) -> ($to,($c1,$c2))",
        "trace step state=q0 symbol=z transition=(q0,z)->(L1,(2,0))",
        "trace   insert transition (L1,epsilon)->(L1,(2,0))",
        "trace   rule fired: (q0,z) -> ($to,($c1,$c2))",
        "trace step state=L1 symbol=epsilon transition=(L1,epsilon)->(L1,(2,0))",
        "trace   remove transition (L1,epsilon)->*",
        "trace   insert transition (L1,epsilon)->(L2,(0,1))",
        "trace   insert transition (L2,epsilon)->(L2,(0,1))",
        "trace   rule fired: (L1,epsilon) -> ($next,($c1,$c2))",
        "trace step state=L2 symbol=epsilon transition=(L2,epsilon)->(L2,(0,1))",
        "trace   remove transition (L2,epsilon)->*",
        "trace   insert transition (L2,epsilon)->(L1,(0,0))",
        "trace   insert transition (L1,epsilon)->(L1,(0,0))",
        "trace   rule fired: (L2,epsilon) -> ($next,($c1,$c2))",
        "trace step state=L1 symbol=epsilon transition=(L1,epsilon)->(L1,(0,0))",
        "trace   remove transition (L1,epsilon)->*",
        "trace   insert transition (L1,epsilon)->(accept,(0,0))",
        "trace   rule fired: (L1,epsilon) -> ($next,(0,$c2))"
      ]) := by native_decide

/--
The results of `counter-machine.quiver`.

The machine tells whether the unary number it reads is even; the marker `z`
starts it, and a word without the marker never starts it.
-/
theorem counterMachine_tab :
    accepts ["z"] counterMachineAutomaton (firstStrategy counterMachineRules) = true ∧
    accepts ["a", "z"] counterMachineAutomaton (firstStrategy counterMachineRules) = false ∧
    accepts ["a", "a", "z"] counterMachineAutomaton (firstStrategy counterMachineRules) = true ∧
    accepts ["a", "a", "a", "z"] counterMachineAutomaton (firstStrategy counterMachineRules) = false ∧
    accepts ["a", "a"] counterMachineAutomaton (firstStrategy counterMachineRules) = false ∧
    accepts ["a", "a", "z", "z"] counterMachineAutomaton (firstStrategy counterMachineRules) = false := by
  native_decide

end

end Quiver
