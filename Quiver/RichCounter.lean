/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality

/-!
# Counter machines with several cases

The counter machine of the paper's subsection "The counter machine" has
instructions with several cases: the instruction `L1` of the example of the
reference implementation first tests whether the first counter is zero, then
whether it is one, and acts accordingly.  The machine of `Quiver.Counter` has
one case per instruction only, so this module gives the richer model the
literal scheme of the paper needs.

An instruction is a list of *cases*, and the first case whose test holds is
the one that applies.  A case tests a counter against a number, or is the
*fallback* case `other`, which applies when no other case does.

The counters of a configuration travel in the value of the transition of the
automaton, in the shape of the paper: the pair `(c1, c2)`, the nested pair
`(c1, (c2, c3))`, and so on.  The module gives the expressions that match that
shape and the expressions that update it, which are what the rules of the
encoded program are made of.
-/

namespace Quiver

@[expose] public section

/-! ## The cases of an instruction -/

/-- The test a case of an instruction makes on a counter. -/
inductive QTest where
  /-- The counter is exactly the given number. -/
  | is (n : Int)
  /-- The counter is none of the numbers the other cases of the instruction
  test: the case is the fallback of the instruction. -/
  | other
  deriving DecidableEq, Inhabited, Repr

/-- The change an action makes on a counter. -/
structure QUpdate where
  /-- The counter the change is made on. -/
  counter : Nat
  /-- The amount the counter changes by. -/
  delta : Int
  deriving DecidableEq, BEq, Inhabited, Repr

/-- What the case of an instruction does. -/
inductive QAction where
  /-- The machine halts, accepting or rejecting. -/
  | halt (accepts : Bool)
  /-- The machine goes on to the given state, changing the counters. -/
  | goto (target : String) (updates : List QUpdate)
  deriving DecidableEq, BEq, Inhabited, Repr

/-- A case of an instruction: a test on a counter, and an action. -/
structure QCase where
  /-- The counter the test is made on. -/
  counter : Nat
  /-- The test. -/
  test : QTest
  /-- The action. -/
  action : QAction
  deriving DecidableEq, BEq, Inhabited, Repr

/--
An instruction of a machine: the name of its state, and its cases, in order.

The first case whose test holds is the one that applies; the fallback case
`other` applies when no other case does, and is therefore the last case of
the instruction.
-/
structure QInstr where
  /-- The name of the state of the instruction. -/
  name : String
  /-- The cases of the instruction, in order. -/
  cases : List QCase
  deriving DecidableEq, BEq, Inhabited, Repr

/-- A machine whose instructions may have several cases. -/
structure QMachine where
  /-- The instructions of the machine. -/
  instrs : List QInstr
  /-- The state the machine starts at. -/
  start : String
  /-- The number of counters of the machine. -/
  counterCount : Nat
  deriving Inhabited, Repr

/-- A configuration of the machine: the state it is at, and the value of its
counters. -/
structure QConfig where
  /-- The state the machine is at. -/
  state : String
  /-- The value of the counters. -/
  counters : List Int
  deriving Inhabited, Repr

/-! ## The counters -/

/-- The counter of a list at the given position, zero when the position is
beyond the counters the list has. -/
def qcounterAt : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n + 1 => qcounterAt cs n

/--
The value of a list of counters, in the shape of the paper: the pair
`(c1, c2)`, the nested pair `(c1, (c2, c3))`, and so on.

The last counter of the list is the second component of the innermost pair,
and not a pair of its own.
-/
def qcounterValue : List Int → Value
  | [] => .int 0
  | c :: [] => .int c
  | c :: d :: cs => .pair (.int c) (qcounterValue (d :: cs))

/-- The name of the variable that holds the counter at the given position:
`$c1`, `$c2`, and so on. -/
def qcounterVarName (p : Nat) : String := "$c" ++ toString (p + 1)

/-- The variable that holds the counter at the given position. -/
def qcounterVar (p : Nat) : Expr := .sym (qcounterVarName p)

/--
The pattern of a list of counters, where every counter is matched by the
variable of its position.

The first argument is the number of counters, the second one the position of
the first of them.
-/
def qcounterVarsPatternFrom : Nat → Nat → Expr
  | 0, _ => .wildcard
  | 1, off => qcounterVar off
  | k + 1, off => .pair (qcounterVar off) (qcounterVarsPatternFrom k (off + 1))

/--
The pattern of the counters of a configuration, where the counter at the
position `p` is matched by `e` and the others by the variables of their
positions.

The positions are the positions of the whole list of counters, and the second
argument is the position of the first counter the pattern covers.
-/
def qcounterPatternFrom : Nat → Nat → Nat → Expr → Expr
  | 0, _, _, _ => .wildcard
  | 1, off, p, e => if p == off then e else qcounterVar off
  | k + 1, off, p, e =>
      if p == off then .pair e (qcounterVarsPatternFrom k (off + 1))
      else .pair (qcounterVar off) (qcounterPatternFrom k (off + 1) p e)

/--
The change a list of updates makes on the counter at the given position: the
sum of the changes the updates make on it, when there is one.

The sum is what the updates do to the counter in the end, so the expression the
scheme builds and the configuration the machine goes to agree, even when two
updates change the same counter.
-/
def qupdateOf : List QUpdate → Nat → Option Int
  | [], _ => none
  | u :: us, p =>
      if u.counter == p then some (u.delta + (qupdateOf us p).getD 0) else qupdateOf us p

/--
The expression of the counter at the position `p` in the value that the rule
of a case inserts: the counter of the configuration, changed as the case
requires.

The second argument is the position of the counter the test is made on, when
the test is one against a number; the counter itself is then the literal of
the test, and not a variable of the pattern.
-/
def qcounterUpdateExprFrom (updates : List QUpdate) (p : Nat) (tested : Option Nat)
    (test : QTest) : Expr :=
  let base := match test with
    | .is n =>
        match tested with
        | some t => if p == t then .int n else qcounterVar p
        | none => qcounterVar p
    | .other => qcounterVar p
  match qupdateOf updates p with
  | none => base
  | some d => if d < 0 then .minus base (.int (-d)) else .plus base (.int d)

/-- The tested position of the tail of the counters: the tested counter is
gone when it was the head. -/
def qtailTested : Nat → Option Nat → Option Nat
  | _, none => none
  | off, some t => if t == off then none else some t

/--
The expression of the value of the counters that the rule of a case inserts:
the counters of the configuration, changed as the case requires.

The first argument is the number of counters, the second one the position of
the first of them.
-/
def qcounterValueExprFrom (k : Nat) (off : Nat) (updates : List QUpdate)
    (tested : Option Nat) (test : QTest) : Expr :=
  match k with
  | 0 => .int 0
  | 1 => qcounterUpdateExprFrom updates off tested test
  | k + 1 =>
      .pair (qcounterUpdateExprFrom updates off tested test)
        (qcounterValueExprFrom k (off + 1) updates (qtailTested off tested) test)

/-- The pattern of the value of the counters that the rule of a case
matches: the counter the test is made on is the literal of the test, and the
others are the variables of their positions. -/
def qcasePattern (k off p : Nat) (test : QTest) : Expr :=
  match test with
  | .is n => qcounterPatternFrom k off p (.int n)
  | .other => qcounterVarsPatternFrom k off

/-- The expression of the value of the counters that the rule of a case
inserts. -/
def qcaseValueExpr (k : Nat) (p : Nat) (test : QTest) (updates : List QUpdate) : Expr :=
  qcounterValueExprFrom k 0 updates
    (match test with | .is _ => some p | .other => none) test

/-! ## The instructions -/

/-- The test of a case holds when the counter is the number the test gives. -/
def QTest.holds (t : QTest) (c : Int) : Bool :=
  match t with
  | .is n => c == n
  | .other => false

/-- The change an amount makes on the counter at the given position. -/
def qaddAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | c :: cs, 0, d => (c + d) :: cs
  | c :: cs, n + 1, d => c :: qaddAt cs n d

/-- The change a list of updates makes on a list of counters. -/
def qapplyUpdates : List QUpdate → List Int → List Int
  | [], cs => cs
  | u :: us, cs =>
      qapplyUpdates us (qaddAt cs u.counter u.delta)

/--
The case of an instruction that applies to a configuration: the first one
whose test holds, or the fallback case when no test holds.
-/
def QInstr.applicable (i : QInstr) (σ : QConfig) : Option QCase :=
  match i.cases.find? (fun c => c.test.holds (qcounterAt σ.counters c.counter)) with
  | some c => some c
  | none => i.cases.find? (fun c => c.test == .other)

/-- The outcome of an instruction on a configuration: the next configuration,
or the answer the machine gives when it halts. -/
inductive QOutcome where
  /-- The machine goes on to the given configuration. -/
  | step (σ : QConfig)
  /-- The machine halts, accepting or rejecting. -/
  | halt (accepts : Bool)
  deriving Repr

/-- The outcome of an instruction on a configuration. -/
def QInstr.outcome (i : QInstr) (σ : QConfig) : Option QOutcome :=
  match i.applicable σ with
  | none => none
  | some c =>
      match c.action with
      | .halt accepts => some (.halt accepts)
      | .goto target updates =>
          some (.step ⟨target, qapplyUpdates updates σ.counters⟩)

/-- The instruction of the machine the given state names. -/
def QMachine.instrAt (M : QMachine) (state : String) : Option QInstr :=
  M.instrs.find? (fun i => i.name == state)

/-- The outcome of the machine on a configuration. -/
def QMachine.outcome (M : QMachine) (σ : QConfig) : Option QOutcome :=
  match M.instrAt σ.state with
  | none => none
  | some i => i.outcome σ

/-- The configuration the machine goes to, when it goes on. -/
def QMachine.step (M : QMachine) (σ : QConfig) : Option QConfig :=
  match M.outcome σ with
  | some (.step σ') => some σ'
  | _ => none

/-- The answer the machine gives, when it halts. -/
def QMachine.halt (M : QMachine) (σ : QConfig) : Option Bool :=
  match M.outcome σ with
  | some (.halt accepts) => some accepts
  | _ => none

/-! ## The well-formedness of a machine -/

/-- The cases of an instruction are well formed when the fallback case is the
last one: the rules of the encoded program are tried in order, and the rule of
the fallback case matches every value. -/
def QCase.isFallback (c : QCase) : Bool := c.test == .other

/--
The cases of an instruction are well formed when the fallback case is the
last one: the rules of the encoded program are tried in order, and the rule of
the fallback case matches every value.

The predicate is a boolean, and the statement is the equation that says it
holds: a predicate that recurses on a list has no decision procedure of its
own.
-/
def QCases.WellFormedB : List QCase → Bool
  | [] => true
  | [_] => true
  | c :: cs => !c.isFallback && QCases.WellFormedB cs

/-- The cases of an instruction are well formed when the fallback case, if
there is one, is the last. -/
def QCases.WellFormed (cs : List QCase) : Prop := QCases.WellFormedB cs = true

/-- Every case of a list tests a counter that exists. -/
def QCases.CountersBelowB (n : Nat) : List QCase → Bool
  | [] => true
  | c :: cs => decide (c.counter < n) && QCases.CountersBelowB n cs

/-- Every case of a list tests a counter that exists. -/
def QCases.CountersBelow (n : Nat) (cs : List QCase) : Prop :=
  QCases.CountersBelowB n cs = true

/-- Every case of a list that goes on goes to an instruction of the machine. -/
def QCases.TargetsKnownB (M : QMachine) : List QCase → Bool
  | [] => true
  | c :: cs =>
      (match c.action with
       | .halt _ => true
       | .goto target _ => (M.instrAt target).isSome) && QCases.TargetsKnownB M cs

/-- Every case of a list that goes on goes to an instruction of the machine. -/
def QCases.TargetsKnown (M : QMachine) (cs : List QCase) : Prop :=
  QCases.TargetsKnownB M cs = true

/-- An instruction is well formed when its cases use counters that exist, the
fallback case is the last one, and the cases that go on go to an instruction
of the machine. -/
def QInstr.WellFormedB (M : QMachine) (i : QInstr) : Bool :=
  QCases.CountersBelowB M.counterCount i.cases &&
  QCases.WellFormedB i.cases &&
  QCases.TargetsKnownB M i.cases

/-- An instruction is well formed when its cases use counters that exist, the
fallback case is the last one, and the cases that go on go to an instruction
of the machine. -/
def QInstr.WellFormed (M : QMachine) (i : QInstr) : Prop :=
  QInstr.WellFormedB M i = true

/-- Every instruction of a list is well formed. -/
def allQWellFormedB (M : QMachine) : List QInstr → Bool
  | [] => true
  | i :: is => QInstr.WellFormedB M i && allQWellFormedB M is

/-- Every instruction of a list is well formed. -/
def allQWellFormed (M : QMachine) (is : List QInstr) : Prop :=
  allQWellFormedB M is = true

/-- The states of the machine are the names of its instructions. -/
def QMachine.states (M : QMachine) : List String := M.instrs.map QInstr.name

/--
A machine is well formed when it has at least one counter, every instruction
is well formed, and the start state names an instruction.
-/
def QMachine.WellFormedB (M : QMachine) : Bool :=
  (0 < M.counterCount) && allQWellFormedB M M.instrs && (M.instrAt M.start).isSome

/--
A machine is well formed when it has at least one counter, every instruction
is well formed, and the start state names an instruction.
-/
def QMachine.WellFormed (M : QMachine) : Prop := QMachine.WellFormedB M = true

/-! ## The computations of a machine -/

/--
A computation of the machine that halts: the machine starts at the given
configuration, and the list is the chain of the configurations it goes
through, the last one being the configuration at which it halts.
-/
inductive QComputation (M : QMachine) (accepts : Bool) : QConfig → List QConfig → Prop
  | halt {σ : QConfig} (h : M.halt σ = some accepts) : QComputation M accepts σ [σ]
  | step {σ σ' : QConfig} {rest : List QConfig} (h : M.step σ = some σ')
      (hr : QComputation M accepts σ' rest) : QComputation M accepts σ (σ' :: rest)

/-- The list of a computation is never empty. -/
theorem QComputation.ne_nil {M : QMachine} {accepts : Bool} {σ : QConfig}
    {σs : List QConfig} (h : QComputation M accepts σ σs) : σs ≠ [] := by
  cases h with
  | halt _ => simp
  | step _ _ => simp

/-- The initial counters of the machine: the length of the word in the first
counter, and zero in the others. -/
def qinitialCounters (k n : Nat) : List Int :=
  match k with
  | 0 => []
  | _ => Int.ofNat n :: List.replicate (k - 1) 0

/-- The configuration the machine starts at, when it reads a word of `n`
symbols in unary. -/
def QMachine.initialConfig (M : QMachine) (n : Nat) : QConfig :=
  ⟨M.start, qinitialCounters M.counterCount n⟩

/-- The machine accepts the word of `n` symbols when it halts, accepting. -/
def QMachine.accepts (M : QMachine) (n : Nat) : Prop :=
  ∃ σs, QComputation M true (M.initialConfig n) σs

/-- The machine rejects the word of `n` symbols when it halts, rejecting. -/
def QMachine.rejects (M : QMachine) (n : Nat) : Prop :=
  ∃ σs, QComputation M false (M.initialConfig n) σs

end

end Quiver
