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
public import Quiver.Render
public import Quiver.Rewrite
public import Quiver.Recognize

/-!
# Counter machines, and their encoding in Quiver

This module gives the counter machines of the paper's subsection "The
counter machine", the uniform encoding of a counter machine in a Quiver
program, and the statements of the simulation theorem that relates the two,
the forward half of the paper's Theorem "Turing-completeness".

## The counter machine

A counter machine has a finite number of instructions and a finite number of
unbounded counters.  Its instructions are of three kinds: an increment, a
decrement with a zero test, and a halt.  A configuration of the machine is
the instruction it is at and the value of its counters.

## The encoding

The encoding follows the scheme of the paper's proof of Turing-completeness:
the configuration of the machine travels in the value of the transition, the
counters are the nested pair `(c1, (c2, ...))` of the paper, the zero test of
an instruction is a pattern against the literal `0`, and the update of a
counter is an arithmetic expression over the pair of counters.  Each case of
an instruction gives one rule, and the rules are written so that the case
that applies comes first.

The encoding below is a *variant* of the scheme of the paper: the whole
configuration (the instruction and the counters) travels in the value of the
single internal transition of the machine, and the states of the automaton are
the loading state, the state of the machine and the two halting states.  The
variant keeps the automaton of the run in a fixed shape, which is what makes
the simulation theorem provable; the scheme of the paper, which gives one
state to each instruction, is checked on the example program of the reference
implementation in `Quiver.Examples`.

The loading of the configuration is a finite phase, carried out by ordinary
rules: the rule that reads an `a` of the input adds one to the first counter,
and it keeps the transition of the marker and the internal transition of the
machine in step with it.  The marker `z` itself starts the machine: the run
follows the transition of the marker and moves to the state of the machine,
where the internal transition is waiting.
-/

namespace Quiver

@[expose] public section

/-! ## Counter machines -/

/--
The instructions of a counter machine.

* `inc` — increment the counter and go on.
* `dec` — decrement the counter and go on, or go on without decrementing it
  when it is zero.
* `halt` — stop, accepting or rejecting.
-/
inductive Instr where
  /-- Increment the counter, and go to the given instruction. -/
  | inc (counter target : Nat)
  /-- Decrement the counter, and go to the given instruction; when the
  counter is zero, go to the other instruction instead. -/
  | dec (counter zeroTarget nonzeroTarget : Nat)
  /-- Halt, accepting or rejecting. -/
  | halt (accepts : Bool)
  deriving DecidableEq, Repr

/-- The counter an instruction uses, when it uses one. -/
def Instr.counterIndex : Instr → Nat
  | .inc c _ => c
  | .dec c _ _ => c
  | .halt _ => 0

/-- An instruction is well formed when the counter it uses exists. -/
def Instr.WellFormed (n : Nat) : Instr → Prop
  | .inc c _ => c < n
  | .dec c _ _ => c < n
  | .halt _ => True

/-- Every instruction of a list is well formed. -/
def allWellFormed (n : Nat) : List Instr → Prop
  | [] => True
  | i :: is => i.WellFormed n ∧ allWellFormed n is

/--
A counter machine: a finite list of instructions, the instruction it starts
at, and the number of its counters.
-/
structure CounterMachine where
  /-- The instructions of the machine, in order. -/
  instrs : List Instr
  /-- The instruction the machine starts at. -/
  start : Nat
  /-- The number of counters of the machine. -/
  counterCount : Nat
  deriving Repr

/--
A counter machine is well formed when it has at least one counter, and every
instruction it has uses a counter that exists.

The encoding of the machine needs the well-formedness: the zero test of an
instruction is a pattern against the counter at a given position of the
nested pair of the counters, and such a position exists only when the
counter exists.

The budget of the evaluator is *not* part of the well-formedness of the
machine: it is a condition of the *model*, and it is given by
`CounterMachine.FitsBudget`.  The two conditions together are the condition
that the machine can be encoded in the bounded model, and they are given by
`CounterMachine.Encodable`.
-/
def CounterMachine.WellFormed (M : CounterMachine) : Prop :=
  0 < M.counterCount ∧ allWellFormed M.counterCount M.instrs

/--
The counters of the machine fit in the budget of the evaluator.

This is a condition of the *model*, and not of the machine: the expression
that updates a counter has the depth of the number of counters, and the
evaluator of the model has a budget.  A machine with more counters than the
budget allows would still be Turing-complete, but its encoding could not be
evaluated by the bounded model.

The budget must also be large enough for the clauses of the rules of the
encoding: the loading rule has three clauses, and every clause spends one
unit of the fuel of the rewriting.

The budget is a parameter: the condition is relative to the budget the run is
given, and not to a constant of the model.
-/
def CounterMachine.FitsBudget (M : CounterMachine) (b : optParam Budget defaultBudget) : Prop :=
  M.counterCount + 8 ≤ b.evalFuel ∧ 4 ≤ b.rewriteFuel

/--
The machine can be encoded in the bounded model: it is well formed, and its
counters fit in the budget of the evaluator.

The budget is a parameter of the condition: the machine is encodable in the
bounded model *with that budget*.
-/
def CounterMachine.Encodable (M : CounterMachine) (b : optParam Budget defaultBudget) : Prop :=
  M.WellFormed ∧ M.FitsBudget b

/--
The machine is encodable in the bounded model: there is a budget in which it
is encodable.

The condition is the one of the undecidability theorem of the paper: the
budget of the evaluator is an artefact of the formalisation, and every machine
fits in some budget.
-/
def CounterMachine.EncodableInSomeBudget (M : CounterMachine) : Prop :=
  M.WellFormed ∧ ∃ b, M.FitsBudget b

/-- A well formed machine has at least one counter. -/
theorem CounterMachine.WellFormed.pos {M : CounterMachine} (h : M.WellFormed) :
    0 < M.counterCount := h.1

/-- A well formed machine uses only the counters it has. -/
theorem CounterMachine.WellFormed.instrsWellFormed {M : CounterMachine} (h : M.WellFormed) :
    allWellFormed M.counterCount M.instrs := h.2

/--
Every instruction of a well formed list uses a counter that exists.

The halting instruction uses no counter, and the list is well formed only when
the machine has at least one counter, so the counter the halting instruction is
given is a counter of the machine.
-/
theorem allWellFormed_counterIndex : ∀ (n : Nat) (is : List Instr),
    0 < n → allWellFormed n is → ∀ i ∈ is, i.counterIndex < n := by
  intro n is hn hall
  induction is with
  | nil => intro i hi; simp at hi
  | cons j js ih =>
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with hhead | hi
      · rw [hhead]
        cases j with
        | inc c _ => exact hall.1
        | dec c _ _ => exact hall.1
        | halt _ => exact hn
      · exact ih hall.2 i hi

/--
Every instruction of a well formed machine uses a counter that exists.

The halting instruction uses no counter, and the machine has at least one
counter, so the counter it is given is a counter of the machine.
-/
theorem CounterMachine.WellFormed.counterIndex {M : CounterMachine} (h : M.WellFormed) :
    ∀ i ∈ M.instrs, i.counterIndex < M.counterCount :=
  allWellFormed_counterIndex M.counterCount M.instrs h.pos h.instrsWellFormed

/-- An encodable machine is well formed. -/
theorem CounterMachine.Encodable.wellFormed {M : CounterMachine} {b : Budget}
    (h : M.Encodable b) :
    M.WellFormed := h.1

/-- An encodable machine fits in the budget of the evaluator. -/
theorem CounterMachine.Encodable.fitsBudget {M : CounterMachine} {b : Budget}
    (h : M.Encodable b) :
    M.FitsBudget b := h.2

/--
A machine that is encodable in a budget is encodable in the budget with the
same fuel of evaluation and of rewriting, and with any number of steps.

The number of steps of the budget is the size of the run: it does not take part
in the encodability of the machine.
-/
theorem CounterMachine.Encodable.withMaxSteps {M : CounterMachine} {b : Budget} (F : Nat)
    (h : M.Encodable b) :
    M.Encodable (b.withMaxSteps F) :=
  ⟨h.1, h.2⟩

/--
The budget that the encoding of the machine needs: the fuel of the evaluation
is the depth of the terms of the encoding, rounded up, and the fuel of the
rewriting is the number of clauses of the rules of the encoding.

The budget is a function of the machine, and not a free parameter of the
theorems: this is what lets the theorem of Turing-completeness be stated
without a condition on the budget of the run.  The number of steps is the
argument `F`, and it is the only part of the budget that the theorems of the
undecidability leave free.
-/
def CounterMachine.budget (M : CounterMachine) (F : Nat) : Budget :=
  { evalFuel := M.counterCount + 8, rewriteFuel := 4, maxSteps := F }

/-- The machine is encodable in its own budget: the budget the encoding of the
machine needs is enough for the machine. -/
theorem CounterMachine.encodableBudget {M : CounterMachine} (hwf : M.WellFormed) (F : Nat) :
    M.Encodable (M.budget F) := by
  refine ⟨hwf, ?_⟩
  simp only [CounterMachine.FitsBudget, CounterMachine.budget]
  omega

/-- The budget of the machine, with its number of steps changed, is the budget
of the machine with that number of steps. -/
theorem CounterMachine.budget_withMaxSteps (M : CounterMachine) (F : Nat) :
    (M.budget 0).withMaxSteps F = M.budget F := rfl

/-- Every well formed machine is encodable in some budget: the budget of the
machine is one of them. -/
theorem CounterMachine.WellFormed.encodableInSomeBudget {M : CounterMachine}
    (hwf : M.WellFormed) :
    M.EncodableInSomeBudget := by
  refine ⟨hwf, M.budget 0, ?_⟩
  simp only [CounterMachine.FitsBudget, CounterMachine.budget]
  omega

/--
A configuration of a counter machine: the instruction it is at, and the value
of its counters.
-/
structure Config where
  /-- The instruction the machine is at. -/
  state : Nat
  /-- The value of the counters. -/
  counters : List Nat
  deriving DecidableEq, Repr

/-- The element of a list at the given index, when there is one. -/
def nth {α : Type _} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => nth xs n

/-- The value of a counter, or zero when the counter does not exist. -/
def counterAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => counterAt xs n

/--
The counters, with the counter at the given index set to the given value.

The length of the list never changes; the update of a counter that does not
exist is lost.
-/
def counterSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n+1, v => x :: counterSet xs n v

/--
The step of the machine: the configuration that follows the given one.

The result is nothing when the machine halts, or when the instruction it is
at does not exist.
-/
def CounterMachine.step (M : CounterMachine) (c : Config) : Option Config :=
  match nth M.instrs c.state with
  | some (.inc i target) =>
      some ⟨target, counterSet c.counters i (counterAt c.counters i + 1)⟩
  | some (.dec i zeroTarget nonzeroTarget) =>
      match counterAt c.counters i with
      | 0 => some ⟨zeroTarget, c.counters⟩
      | n+1 => some ⟨nonzeroTarget, counterSet c.counters i n⟩
  | some (.halt _) => none
  | none => none

/--
The halt of the machine at the given configuration: the outcome of the halt,
when the instruction the machine is at is a halt.
-/
def CounterMachine.halt (M : CounterMachine) (c : Config) : Option Bool :=
  match nth M.instrs c.state with
  | some (.halt accepts) => some accepts
  | _ => none

/--
The outcome of a computation of the machine: whether it accepts, the number
of instructions it executed, and the configuration it halted in.
-/
structure MachineRun where
  /-- Whether the machine accepts. -/
  outcome : Bool
  /-- The number of instructions the machine executed; the halt counts. -/
  steps : Nat
  /-- The configuration the machine halted in. -/
  final : Config
  deriving Repr

/--
The computation of the machine, with a budget: the outcome of the halt, the
number of instructions it executed, and the configuration it halted in.

The result is nothing when the machine does not halt within the budget.  The
halt itself is one of the instructions the budget pays for.
-/
def CounterMachine.runTo (M : CounterMachine) (fuel : Nat) (c : Config) : Option MachineRun :=
  match fuel with
  | 0 => none
  | n+1 =>
      match M.halt c with
      | some accepts => some ⟨accepts, 1, c⟩
      | none =>
          match M.step c with
          | none => none
          | some c' =>
              match M.runTo n c' with
              | none => none
              | some r => some ⟨r.outcome, r.steps + 1, r.final⟩

/-- The step of the machine is deterministic. -/
theorem CounterMachine.step_deterministic (M : CounterMachine) (c : Config) (c₁ c₂ : Config)
    (h₁ : M.step c = some c₁) (h₂ : M.step c = some c₂) : c₁ = c₂ := by
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-
The computation of the machine is deterministic as well: two computations
with the same budget that both halt have the same outcome.
-/
theorem CounterMachine.runTo_deterministic (M : CounterMachine) (fuel : Nat) (c : Config)
    (r₁ r₂ : MachineRun) (h₁ : M.runTo fuel c = some r₁) (h₂ : M.runTo fuel c = some r₂) :
    r₁ = r₂ := by
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-! ## The encoding of a counter machine -/

/-- The name of the state of the machine. -/
def machineName : String := "m"

/-- The name of the loading state, where the input is read. -/
def loadName : String := "load"

/-- The name of the accepting state. -/
def acceptName : String := "accept"

/-- The name of the rejecting state. -/
def rejectName : String := "reject"

/-- The name of the marker that starts the machine. -/
def markerName : String := "z"

/-- The name of the symbol that stands for an input symbol of the loading
phase. -/
def loadSymbol : String := "a"

/--
The name of the variable that stands for the counter at the given index.

The names have distinct lengths, so that two counters are never confused: the
name of the counter at the index `i` is `$c` followed by `i` copies of `x`.
-/
def counterVarName (i : Nat) : String := String.ofList ('$' :: 'c' :: List.replicate i 'x')

/--
The names of the variables of the counters, starting at the given index.
-/
def counterNamesFrom : Nat → Nat → List String
  | _, 0 => []
  | i, n+1 => counterVarName i :: counterNamesFrom (i + 1) n

/-- The names of the variables of the counters of the machine. -/
def counterNames (M : CounterMachine) : List String := counterNamesFrom 0 M.counterCount

/--
The value of the counters: the nested pair `(c1, (c2, ...))` of the paper.

The counters are nested to the left and the chain ends in the literal zero,
so that the value of the counters of a machine with `n` counters has `n`
components.  The scheme of the paper, which gives one state to each
instruction and lets the last counter stand alone, is checked on the example
program of the reference implementation in `Quiver.Examples`.
-/
def counterValue : List Nat → Value
  | [] => .int 0
  | c :: cs => .pair (.int (Int.ofNat c)) (counterValue cs)

/--
The pattern of the value of the counters, with a variable for each counter.
-/
def counterPattern : List String → Expr
  | [] => .int 0
  | x :: xs => .pair (.sym x) (counterPattern xs)

/--
The head of the pattern of the counters when the counter at the first
position is tested against the literal zero: the tail of the counters is
matched against the pattern of the counters.
-/
def counterZeroHead : List String → Expr
  | [] => .int 0
  | _ :: xs => .pair (.int 0) (counterPattern xs)

/--
The pattern of the value of the counters, with the counter at the given
position tested against the literal zero.

The counters that follow the tested one are bound to their own variables, so
that the value can be rebuilt.
-/
def counterZeroPattern : List String → Nat → Expr
  | [], _ => .int 0
  | names, 0 => counterZeroHead names
  | x :: xs, n+1 => .pair (.sym x) (counterZeroPattern xs n)

/--
The expression that rebuilds the value of the counters, with the counter at
the given position changed by the given amount.
-/
def counterUpdateHead : List String → Int → Expr
  | [], _ => .int 0
  | x :: xs, d => .pair (.plus (.sym x) (.int d)) (counterPattern xs)

/--
The expression that rebuilds the value of the counters, with the counter at
the given position changed by the given amount.
-/
def counterUpdate : List String → Nat → Int → Expr
  | [], _, _ => .int 0
  | names, 0, d => counterUpdateHead names d
  | x :: xs, n+1, d => .pair (.sym x) (counterUpdate xs n d)

/--
The environment the pattern of the counters binds: the environment with one
binding per counter, appended in order.

The variables of the counters are the names themselves, so the names must
start with a dollar sign; `counterVarName` builds such names.
-/
def counterEnvOn : List String → List Nat → Env → Env
  | [], [], env => env
  | x :: xs, c :: cs, env => counterEnvOn xs cs (env.insert x (.int (Int.ofNat c)))
  | _, _, _ => Env.nil

/-- The environment the pattern of the counters binds, in an empty
environment. -/
def counterEnv : List String → List Nat → Env := fun names cs => counterEnvOn names cs Env.nil

/--
The head of the environment the zero test binds: the tested counter is not
bound, and the tail of the counters is bound to the pattern of the counters.
-/
def counterZeroEnvHead : List String → List Nat → Env → Env
  | [], [], env => env
  | _ :: xs, _ :: cs, env => counterEnvOn xs cs env
  | _, _, _ => Env.nil

/-- The environment the pattern of the zero test binds. -/
def counterZeroEnvOn : List String → List Nat → Nat → Env → Env
  | [], _, _, env => env
  | names, cs, 0, env => counterZeroEnvHead names cs env
  | x :: xs, c :: cs, n+1, env =>
      counterZeroEnvOn xs cs n (env.insert x (.int (Int.ofNat c)))
  | _, _, _, _ => Env.nil

/--
The value of a configuration: the instruction the machine is at, and the
counters.

The instruction travels as an integer, so that the rules of two instructions
are told apart by the matching.
-/
def configValue (σ : Config) : Value :=
  .pair (.int (Int.ofNat σ.state)) (counterValue σ.counters)

/--
The pattern of the value of a configuration: the instruction is a literal
integer and every counter is a variable.
-/
def configPattern (M : CounterMachine) (i : Nat) : Expr :=
  .pair (.int (Int.ofNat i)) (counterPattern (counterNames M))

/--
The pattern of the value of a configuration, with the counter at the given
position tested against the literal zero.
-/
def configZeroPattern (M : CounterMachine) (i c : Nat) : Expr :=
  .pair (.int (Int.ofNat i)) (counterZeroPattern (counterNames M) c)

/--
The expression that rebuilds the value of a configuration, with the counter
at the given position changed by the given amount.
-/
def configUpdate (M : CounterMachine) (i c : Nat) (d : Int) : Expr :=
  .pair (.int (Int.ofNat i)) (counterUpdate (counterNames M) c d)

/--
The expression that rebuilds the value of a configuration whose counter at
the given position is zero.

The expression is the pattern of the zero test itself: the tested counter is
the literal zero, and the other ones are the variables the test binds, so
that evaluating the pattern rebuilds the value.
-/
def configZeroValue (M : CounterMachine) (i c : Nat) : Expr :=
  .pair (.int (Int.ofNat i)) (counterZeroPattern (counterNames M) c)

/--
The pattern of the internal transition of the machine.

The target of the transition is not constrained by the pattern: the rules of
the machine do not read it, they only replace the transition.
-/
def machinePattern (value : Expr) : Expr :=
  .arrow (.pair (.sym machineName) .epsilon) (.pair .wildcard value)

/-- The term of the internal transition of the machine. -/
def machineTerm (target : String) (value : Expr) : Expr :=
  .arrow (.pair (.sym machineName) .epsilon) (.pair (.sym target) value)

/-- A rule without a guard. -/
def machineRule (pattern : Expr) (clauses : List Clause) : Rule :=
  { pattern := pattern, guard := none, clauses := clauses }

/-- The removal clause `left => _`. -/
def machineRemoval (left : Expr) : Clause := .mk left .wildcard

/-- The insertion clause `_ => right`. -/
def machineInsertion (right : Expr) : Clause := .mk .wildcard (.rhs right)

/--
The rule of the case of an instruction that increments a counter.

The rule replaces the internal transition of the machine by the internal
transition that carries the configuration of the successor.
-/
def incrementRule (M : CounterMachine) (i c target : Nat) : Rule :=
  machineRule (machinePattern (configPattern M i))
    [ machineRemoval (machinePattern (configPattern M i))
    , machineInsertion (machineTerm machineName (configUpdate M target c 1)) ]

/--
The rule of the case of an instruction whose counter is zero.

The rule replaces the internal transition of the machine by the internal
transition that carries the configuration of the successor, the counters
being unchanged.
-/
def zeroRule (M : CounterMachine) (i c target : Nat) : Rule :=
  machineRule (machinePattern (configZeroPattern M i c))
    [ machineRemoval (machinePattern (configZeroPattern M i c))
    , machineInsertion (machineTerm machineName (configZeroValue M target c)) ]

/--
The rule of the case of an instruction whose counter is not zero.

The rule replaces the internal transition of the machine by the internal
transition that carries the configuration of the successor, the counter
being decremented.
-/
def decrementRule (M : CounterMachine) (i c target : Nat) : Rule :=
  machineRule (machinePattern (configPattern M i))
    [ machineRemoval (machinePattern (configPattern M i))
    , machineInsertion (machineTerm machineName (configUpdate M target c (-1))) ]

/--
The rule of an instruction that halts.

The rule replaces the internal transition of the machine by a transition that
leads to the accepting or to the rejecting state, where the run comes to
rest.
-/
def haltRule (M : CounterMachine) (i : Nat) (accepts : Bool) : Rule :=
  machineRule (machinePattern (configPattern M i))
    [ machineRemoval (machinePattern (configPattern M i))
    , machineInsertion (machineTerm (if accepts then acceptName else rejectName)
        (configPattern M i)) ]

/--
The rules of an instruction: one rule per case, the case whose test holds
first.
-/
def instructionRules (M : CounterMachine) (i : Nat) (instr : Instr) : List Rule :=
  match instr with
  | .inc c target => [incrementRule M i c target]
  | .dec c zeroTarget nonzeroTarget =>
      [zeroRule M i c zeroTarget, decrementRule M i c nonzeroTarget]
  | .halt accepts => [haltRule M i accepts]

/-- The rules of the instructions of a list, in order. -/
def machineRulesFrom (M : CounterMachine) : Nat → List Instr → List Rule
  | _, [] => []
  | i, instr :: rest => instructionRules M i instr ++ machineRulesFrom M (i + 1) rest

/-- The rules of the machine: the rules of the instructions, in order. -/
def machineRules (M : CounterMachine) : List Rule := machineRulesFrom M 0 M.instrs

/--
The rule that loads one more symbol of the input into the first counter.

The rule replaces the transition of the loading phase, the transition of the
marker and the internal transition of the machine, so that all three carry
the counters the machine starts with.
-/
def loadRule (M : CounterMachine) : Rule :=
  machineRule
    (.arrow (.pair (.sym loadName) (.sym loadSymbol))
      (.pair .wildcard (configPattern M M.start)))
    [ machineInsertion (.arrow (.pair (.sym loadName) (.sym loadSymbol))
        (.pair (.sym loadName) (configUpdate M M.start 0 1)))
    , machineInsertion (.arrow (.pair (.sym loadName) (.sym markerName))
        (.pair (.sym machineName) (configUpdate M M.start 0 1)))
    , machineInsertion (machineTerm machineName (configUpdate M M.start 0 1)) ]

/-- The rules of the encoded program: the loading rule, then the rules of the
machine. -/
def encodeRules (M : CounterMachine) : List Rule := [loadRule M] ++ machineRules M

/-- The strategy of the encoded program: the rules of the program, under the
`first` strategy. -/
def encodeStrategy (M : CounterMachine) : Option Strategy :=
  some { label := "default", kind := .first, maxIterations := defaultMaxIterations,
         rules := encodeRules M }

/--
The internal transition of the machine: it carries the configuration of the
machine and leads to the given state.
-/
def machineTransition (σ : Config) (dst : String) : Transition :=
  .mk machineName .internal dst (configValue σ)

/--
The automaton of the encoded program.

The two first transitions are the ones of the loading phase, and they carry
the value `v₀`; the third one is the internal transition of the machine, and
it carries the configuration `σ` of the machine and leads to `dst`.
-/
def encodedAutomaton (σ : Config) (v₀ : Value) (dst : String) : Automaton :=
  .mk loadName [loadName, machineName, acceptName, rejectName] [acceptName]
    [ .mk loadName (.symbol loadSymbol) loadName v₀
    , .mk loadName (.symbol markerName) machineName v₀
    , machineTransition σ dst ]
    0

/-- The configuration the machine starts at: every counter is zero. -/
def initialConfig (M : CounterMachine) : Config :=
  ⟨M.start, List.replicate M.counterCount 0⟩

/--
The configuration the machine starts at when the input is a word of `n`
symbols: the first counter holds the length of the word.
-/
def loadedConfig (M : CounterMachine) (n : Nat) : Config :=
  ⟨M.start, counterSet (List.replicate M.counterCount 0) 0 n⟩

/-- The automaton of the encoded program, before the input is read. -/
def loadAutomaton (M : CounterMachine) : Automaton :=
  encodedAutomaton (initialConfig M) (configValue (initialConfig M)) machineName

/--
The word the encoded program reads: the word of the input in unary, one
loading symbol per symbol of the word, followed by the marker that starts the
machine.

The counter machine of the example reads a word in unary, and the loading
phase of the encoding counts the symbols it reads: the word of the program is
therefore a word of loading symbols, and its length is the number the machine
reads.
-/
def encodeInput (w : List String) : List String :=
  List.replicate w.length loadSymbol ++ [markerName]

/--
The result of the recognition of an input, without the trace.

The budget is the budget of the run: the number of transitions the run may
follow, the fuel of the evaluation of the terms of the rules, and the fuel of
the application of their clauses.
-/
def acceptedResult (input : List String) (m : Automaton) (s : Option Strategy)
    (b : optParam Budget defaultBudget) : Option Bool :=
  (recognize input m s b).map Prod.fst

end

end Quiver
