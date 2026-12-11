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
public import Quiver.RichCounter

public meta import Quiver.Syntax
public meta import Quiver.Equality
public meta import Quiver.Automaton
public meta import Quiver.Match
public meta import Quiver.Eval
public meta import Quiver.Render
public meta import Quiver.Rewrite
public meta import Quiver.Recognize

/-!
# The example programs of the reference implementation

This module transcribes the example programs of the reference implementation
into Lean.

The programs are transcribed by hand: the abstract syntax of `Quiver.Syntax`
is the one of the reference implementation, and the transcription of a
program is a list of transitions, a list of rules and a strategy.

The results and the traces the reference implementation gives are checked in
`Quiver.Examples`.
-/

namespace Quiver

@[expose] public section

/-! ## The vocabulary of the transcriptions -/

/-- A transition of a mapping. -/
def trans (src label tgt : String) (value : Value) : Transition :=
  .mk src (.symbol label) tgt value

/-- The automaton of a program: the start state, the accepting states and the
transitions of the mapping.

The accepting states join the states of the automaton, and every state a
transition names joins them as well, as the reference implementation does.
-/
def mkAutomaton (start : String) (accepting : List String) (ts : List Transition) : Automaton :=
  let empty : Automaton := .mk start ([start] ++ accepting) accepting [] 0
  ts.foldl (fun m tr => m.addTransition tr.source tr.label tr.target tr.value) empty

/-- The pattern of a transition, `(src, label) -> ($tgt, $value)`: the source
and the label are literal symbols, the target and the value are variables. -/
def patVar (src label : String) (tgt value : String) : Expr :=
  .arrow (.pair (.sym src) (.sym label)) (.pair (.sym ("$" ++ tgt)) (.sym ("$" ++ value)))

/-- The pattern of a transition whose label, target and value are variables,
`(src, $label) -> ($tgt, $value)`. -/
def patVars (src : String) (label tgt value : String) : Expr :=
  .arrow (.pair (.sym src) (.sym ("$" ++ label))) (.pair (.sym ("$" ++ tgt)) (.sym ("$" ++ value)))

/-- The pattern of a transition whose value is a sequence pattern,
`(src, label) -> ($tgt, [items])`. -/
def patSeq (src label tgt : String) (items : List Expr) : Expr :=
  .arrow (.pair (.sym src) (.sym label)) (.pair (.sym ("$" ++ tgt)) (.seq items))

/-- The pattern of a transition whose label is a set variable,
`(src, %label) -> ($tgt, $value)`. -/
def patSetLabel (src label tgt value : String) : Expr :=
  .arrow (.pair (.sym src) (.sym ("%" ++ label))) (.pair (.sym ("$" ++ tgt)) (.sym ("$" ++ value)))

/-- The pattern of a transition whose value is a literal term,
`(src, label) -> ($tgt, value)`. -/
def patLit (src label tgt : String) (value : Expr) : Expr :=
  .arrow (.pair (.sym src) (.sym label)) (.pair (.sym ("$" ++ tgt)) value)

/-- The pattern of a transition whose target is a literal symbol and whose
value is a variable, `(src, label) -> (tgt, $value)`. -/
def patTargetVar (src label tgt : String) (value : String) : Expr :=
  .arrow (.pair (.sym src) (.sym label)) (.pair (.sym tgt) (.sym ("$" ++ value)))

/-- The pattern of a transition on the internal marker,
`(src, epsilon) -> ($tgt, value)`. -/
def patInternal (src tgt : String) (value : Expr) : Expr :=
  .arrow (.pair (.sym src) .epsilon) (.pair (.sym ("$" ++ tgt)) value)

/-- The term of a transition on the internal marker,
`(src, epsilon) -> (tgt, value)`. -/
def insInternal (src tgt : String) (value : Expr) : Expr :=
  .arrow (.pair (.sym src) .epsilon) (.pair (.sym tgt) value)

/-- The term of a transition, `(src, label) -> (tgt, value)`. -/
def ins (src label tgt : String) (value : Expr) : Expr :=
  .arrow (.pair (.sym src) (.sym label)) (.pair (.sym tgt) value)

/-- The term of a transition whose label and target are arbitrary terms,
`(src, label) -> (tgt, value)`. -/
def insExpr (src : String) (label tgt value : Expr) : Expr :=
  .arrow (.pair (.sym src) label) (.pair tgt value)

/-- The variable `$name`. -/
def var (name : String) : Expr := .sym ("$" ++ name)

/-- The set variable `%name`. -/
def setVar (name : String) : Expr := .sym ("%" ++ name)

/-- The removal clause `left => _`. -/
def removal (left : Expr) : Clause := .mk left .wildcard

/-- The insertion clause `_ => right`. -/
def insertion (right : Expr) : Clause := .mk .wildcard (.rhs right)

/-- The nested block clause `left => { clauses }`. -/
def block (left : Expr) (clauses : List Clause) : Clause := .mk left (.block clauses)

/-- The sweep clause `each pattern => { clauses }`. -/
def sweep (pattern : Expr) (clauses : List Clause) : Clause := .mk pattern (.sweep clauses)

/-- A rule without a guard. -/
def rule (pattern : Expr) (clauses : List Clause) : Rule :=
  { pattern := pattern, guard := none, clauses := clauses }

/-- A rule with a guard. -/
def guardedRule (pattern : Expr) (guard : Expr) (clauses : List Clause) : Rule :=
  { pattern := pattern, guard := some guard, clauses := clauses }

/-- The strategy of a program: the rules of the program, under the `first`
strategy. -/
def firstStrategy (rules : List Rule) : Option Strategy :=
  some { label := "default", kind := .first, maxIterations := defaultMaxIterations, rules := rules }

/-- The result of the recognition of an input, without the trace. -/
def accepts (input : List String) (m : Automaton) (s : Option Strategy) : Bool :=
  match recognize input m s with
  | some (b, _) => b
  | none => false

/-- The result of the non-deterministic recognition of an input, without the
trace. -/
def acceptsNondet (input : List String) (m : Automaton) (s : Option Strategy) : Bool :=
  match recognizeNondet input m s with
  | some (b, _) => b
  | none => false

/-- The lines of a trace that are not step lines: the output of `emit`. -/
def emittedLines (tr : Trace) : Trace := tr.filter fun l => !l.startsWith "trace "

/-! ## The programs without rules -/

/-- The automaton of `simple.quiver`: the program that recognizes the word
`ab`. -/
def simpleAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [trans "q0" "a" "q1" (.int 0), trans "q1" "b" "q2" (.int 0)]

/-- The automaton of `rec.quiver`: the phase recognizer, which reads one or
more `a`s, then one or more `b`s, then one or more `c`s. -/
def recAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [ trans "q0" "a" "q0" (.int 0)
    , trans "q0" "b" "q1" (.int 0)
    , trans "q1" "b" "q1" (.int 0)
    , trans "q1" "c" "q2" (.int 0)
    , trans "q2" "c" "q2" (.int 0) ]

/-! ## The adaptive programs -/

/-- The automaton of `abn.quiver`: the program that recognizes `aⁿbⁿ`. -/
def abnAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [ trans "q0" "a" "q0" (.int 0)
    , trans "q0" "b" "q1" (.int 0)
    , trans "q1" "b" "q1" (.int 0) ]

/--
The rules of `abn.quiver`.

The target of the first insertion is the variable `$x` of the pattern, and
not the state the pattern matches: the two agree, because the pattern binds
`$x` to the target of the transition it matches.
-/
def abnRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ removal (patVar "q0" "a" "x" "n")
      , insertion (ins "q0" "a" "$x" (.plus (var "n") (.int 1)))
      , insertion (ins "q0" "b" "q1" (.plus (var "n") (.int 1))) ]
  , rule (patLit "q0" "b" "x" (.int 1))
      [ insertion (ins "q0" "b" "q2" (.int 0)) ]
  , rule (patVar "q0" "b" "x" "n")
      [ insertion (ins "q0" "b" "q1" (.minus (var "n") (.int 1)))
      , insertion (ins "q1" "b" "q1" (.minus (var "n") (.int 1))) ]
  , rule (patLit "q1" "b" "x" (.int 1))
      [ insertion (ins "q1" "b" "q2" (.int 0)) ]
  , rule (patVar "q1" "b" "x" "n")
      [ insertion (ins "q1" "b" "q1" (.minus (var "n") (.int 1))) ] ]

/-- The automaton of `adaptive-insert.quiver`. -/
def adaptiveInsertAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"] [trans "q0" "a" "q0" (.int 0)]

/-- The rules of `adaptive-insert.quiver`. -/
def adaptiveInsertRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n") [insertion (ins "q0" "b" "q1" (.int 0))] ]

/-- The automaton of `adaptive-threshold.quiver`. -/
def adaptiveThresholdAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"] [trans "q0" "a" "q0" (.int 0)]

/-- The rules of `adaptive-threshold.quiver`. -/
def adaptiveThresholdRules : List Rule :=
  [ rule (patLit "q0" "a" "x" (.int 3))
      [ removal (patLit "q0" "a" "x" (.int 3))
      , insertion (ins "q0" "a" "q2" (.int 0)) ]
  , rule (patVar "q0" "a" "x" "n")
      [ removal (patVar "q0" "a" "x" "n")
      , insertion (ins "q0" "a" "q0" (.plus (var "n") (.int 1))) ] ]

/-- The automaton of `adaptive-remove.quiver`. -/
def adaptiveRemoveAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"]
    [trans "q0" "a" "q1" (.int 0), trans "q1" "a" "q1" (.int 0)]

/-- The rules of `adaptive-remove.quiver`. -/
def adaptiveRemoveRules : List Rule :=
  [ rule (patVar "q1" "a" "x" "n") [removal (patVar "q1" "a" "x" "n")] ]

/-- The automaton of `primitives.quiver`. -/
def primitivesAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [ trans "q0" "a" "q0" (.int 0)
    , trans "q0" "b" "q1" (.int 0)
    , trans "q1" "b" "q2" (.int 0)
    , trans "q1" "c" "q2" (.int 0) ]

/--
The rules of `primitives.quiver`.

The target of the first insertion is the variable `$x` of the pattern, and
not the state the pattern matches: the two agree, because the pattern binds
`$x` to the target of the transition it matches.
-/
def primitivesRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ insertion (.emit .stateRef)
      , insertion (insExpr "q0" (.sym "a") (var "x") (.plus (var "n") (.int 1))) ]
  , rule (patVar "q0" "b" "x" "n")
      [ insertion (.emit (.transitionsFrom (.sym "q0")))
      , insertion (insExpr "q0" (.sym "b") (var "x") (.plus (var "n") (.int 1))) ]
  , rule (patVar "q1" "c" "x" "n")
      [ insertion (.emit .cloneAutomaton)
      , insertion (insExpr "q2" (.sym "c") (var "x") (.int 0)) ] ]

/-- The automaton of `seq.quiver`. -/
def seqAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"] [trans "q0" "a" "q1" (.int 0)]

/-- The rules of `seq.quiver`. -/
def seqRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [insertion (ins "q1" "b" "q2" (.seq [var "x", var "n"])) ]
  , rule (patSeq "q1" "b" "to" [var "from", var "n"])
      [insertion (.emit (.seq [var "from", var "n"])) ] ]

/-- The automaton of `sweep.quiver`. -/
def sweepAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [ trans "q0" "a" "q0" (.int 0)
    , trans "q0" "b" "q1" (.int 0)
    , trans "q0" "c" "q1" (.int 0)
    , trans "q1" "z" "q2" (.int 0) ]

/-- The rules of `sweep.quiver`. -/
def sweepRules : List Rule :=
  [ rule (patVar "q1" "z" "to" "n")
      [ sweep (patVars "q0" "s" "t" "v")
          [ insertion (.emit (var "s"))
          , insertion (insExpr "q0" (var "s") (.sym "q2") (var "v")) ] ] ]

/-- The automaton of `set.quiver`: the automaton carries the alphabet of the
input as a set of symbols. -/
def setAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"]
    [trans "q0" "a" "q0" (.set [.symbolOf "b", .symbolOf "c"])]

/-- The rules of `set.quiver`. -/
def setRules : List Rule :=
  [ rule (patLit "q0" "a" "to" (setVar "syms"))
      [ insertion (.emit (setVar "syms"))
      , insertion (insExpr "q0" (setVar "syms") (.sym "q1") (.int 0)) ]
  , rule (patVar "q0" "b" "to" "n")
      [ sweep (patSetLabel "q0" "s" "t" "v") []
      , insertion (.emit (setVar "s"))
      , insertion (insExpr "q0" (.sym "b") (var "to") (setVar "s")) ] ]

/-- The automaton of `strategy.quiver`. -/
def strategyAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"] [trans "q0" "a" "q1" (.int 0)]

/-- The rules of `strategy.quiver`. -/
def strategyRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ removal (patVar "q0" "a" "x" "n")
      , insertion (insExpr "q0" (.sym "a") (var "x") (.plus (var "n") (.int 1))) ] ]

/-- The strategy of `strategy.quiver`: the `repeat` strategy, with three
iterations at the most. -/
def strategyRepeat : Option Strategy :=
  some { label := "repeatTest", kind := .repeat, maxIterations := 3, rules := strategyRules }

/-- The automaton of `nondet.quiver`: two transitions out of `q0` on the
symbol `a`. -/
def nondetAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [ trans "q0" "a" "q1" (.int 0)
    , trans "q0" "a" "q2" (.int 0)
    , trans "q1" "b" "q1" (.int 0) ]

/-- The automaton of `nondet-adaptive.quiver`. -/
def nondetAdaptiveAutomaton : Automaton :=
  mkAutomaton "q0" ["q3"]
    [ trans "q0" "a" "q1" (.int 0)
    , trans "q0" "a" "q2" (.int 0)
    , trans "q1" "b" "q1" (.int 0)
    , trans "q2" "c" "q2" (.int 0) ]

/-- The rules of `nondet-adaptive.quiver`. -/
def nondetAdaptiveRules : List Rule :=
  [ rule (patVar "q1" "b" "x" "n")
      [ removal (patVar "q1" "b" "x" "n")
      , insertion (ins "q1" "b" "q3" (.int 0)) ]
  , rule (patVar "q2" "c" "x" "n")
      [ removal (patVar "q2" "c" "x" "n")
      , insertion (ins "q2" "c" "q3" (.int 0)) ] ]

/-- The automaton of `guard.quiver`. -/
def guardAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [trans "q0" "a" "q0" (.int 0), trans "q0" "b" "q1" (.int 0)]

/--
The rules of `guard.quiver`.

The target of the first insertion is the variable `$x` of the pattern, and
not the state the pattern matches: the two agree, because the pattern binds
`$x` to the target of the transition it matches.
-/
def guardRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ removal (patVar "q0" "a" "x" "n")
      , insertion (insExpr "q0" (.sym "a") (var "x") (.plus (var "n") (.int 1)))
      , insertion (ins "q0" "b" "q1" (.plus (var "n") (.int 1))) ]
  , guardedRule (patVar "q0" "b" "x" "n") (var "n")
      [insertion (ins "q0" "b" "q2" (.int 0))] ]

/-- The automaton of `guard-literal.quiver`. -/
def guardLiteralAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"] [trans "q0" "a" "q1" (.int 0)]

/-- The rules of `guard-literal.quiver`. -/
def guardLiteralRules : List Rule :=
  [ guardedRule (patVar "q0" "a" "x" "n") (.bool true)
      [insertion (ins "q1" "a" "q1" (.int 0))]
  , guardedRule (patVar "q0" "a" "x" "n") (.bool false)
      [insertion (ins "q1" "a" "q2" (.int 0))] ]

/-- The automaton of `emit.quiver`. -/
def emitAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"]
    [trans "q0" "a" "q0" (.int 0), trans "q0" "b" "q1" (.int 0)]

/-- The rules of `emit.quiver`. -/
def emitRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ removal (patVar "q0" "a" "x" "n")
      , insertion (ins "q0" "a" "q0" (.plus (var "n") (.int 1)))
      , insertion (.emit (.plus (var "n") (.int 1))) ]
  , rule (patVar "q0" "b" "x" "n")
      [insertion (ins "q0" "b" "q1" (.int 0))] ]

/-- The automaton of `closure.quiver`. -/
def closureAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"] [trans "q0" "a" "q1" (.int 5)]

/-- The rules of `closure.quiver`. -/
def closureRules : List Rule :=
  [ rule (patTargetVar "q0" "a" "q1" "n")
      [ removal (patTargetVar "q0" "a" "q1" "n")
      , insertion (ins "q1" "b" "q1" (.lam ["$x"] (.plus (var "x") (var "x")))) ]
  , rule (patTargetVar "q1" "b" "q1" "f")
      [ removal (patTargetVar "q1" "b" "q1" "f")
      , insertion (ins "q1" "c" "q2" (.app (var "f") (.int 21))) ] ]

/-- The automaton of `binding.quiver`. -/
def bindingAutomaton : Automaton :=
  mkAutomaton "q0" ["q1"] [trans "q0" "a" "q0" (.int 0)]

/-- The rules of `binding.quiver`. -/
def bindingRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ block (.bind "t" (patVar "q0" "a" "x" "n"))
          [ removal (var "t")
          , insertion (ins "q0" "b" "q1" (.plus (var "n") (.int 1))) ] ] ]

/-- The automaton of `inspect.quiver`. -/
def inspectAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [ trans "q0" "a" "q0" (.int 0)
    , trans "q0" "b" "q1" (.int 0)
    , trans "q1" "b" "q2" (.int 0) ]

/-- The rules of `inspect.quiver`. -/
def inspectRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ insertion (.emit (.targetsFrom (.sym "q0")))
      , insertion (.emit (.symbolsFrom (.sym "q0")))
      , insertion (.emit (.size (.targetsFrom (.sym "q0"))))
      , insertion (.emit (.isEmpty (.targetsFrom (.sym "q2"))))
      , insertion (ins "q0" "a" "q0" (.plus (var "n") (.int 1))) ]
  , guardedRule (patVar "q0" "b" "x" "n") (.size (.targetsFrom (.sym "q0")))
      [insertion (ins "q0" "b" "q2" (.int 0))] ]

/-! ## The newest constructs of the language -/

/-- The automaton of `fresh.quiver`: the program that mints a fresh state. -/
def freshAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [trans "q0" "a" "q1" (.int 0), trans "q1" "b" "q2" (.int 0)]

/--
The rules of `fresh.quiver`.

The rule rewrites the transition out of `q0` on the symbol `a` so that it
leads to a state the generator mints, and the sweep that follows gives the
fresh state a transition of its own.  The sweep sees the transition that was
just inserted, because the insertion is the clause before it.
-/
def freshRules : List Rule :=
  [ rule (patVar "q0" "a" "to" "n")
      [ insertion (insExpr "q0" (.sym "a") .freshState (var "n"))
      , sweep (patVars "q0" "sym" "target" "v")
          [ insertion (insExpr "$target" (.sym "b") (.sym "q2") (.int 0)) ] ] ]

/-- The automaton of `input.quiver`: the program that declares its own input. -/
def inputAutomaton : Automaton :=
  mkAutomaton "q0" ["q2"]
    [trans "q0" "a" "q1" (.int 0), trans "q1" "b" "q2" (.int 0)]

/-- The input `input.quiver` declares: the word `ab`. -/
def inputDeclared : List String := ["a", "b"]

/--
The automaton of `symbols.quiver`: the program that reads the symbol `golf`
and the symbol named `epsilon`, with an internal transition between them.

The symbol named `epsilon` is written quoted in the source, because the bare
word is the internal marker; the two never collide.
-/
def symbolsAutomaton : Automaton :=
  mkAutomaton "q0" ["q3"]
    [ .mk "q0" (.symbol "golf") "q1" (.int 0)
    , .mk "q1" .internal "q2" (.int 0)
    , .mk "q2" (.symbol "epsilon") "q3" (.int 0) ]

/-- The word `symbols.quiver` reads: the symbol `golf` and the symbol named
`epsilon`. -/
def symbolsInput : List String := ["golf", "epsilon"]

/-- The automaton of `nondet-repeat.quiver`: two transitions out of `q0` on the
symbol `a`. -/
def nondetRepeatAutomaton : Automaton :=
  mkAutomaton "q0" ["q1", "q2"]
    [ trans "q0" "a" "q1" (.int 0)
    , trans "q0" "a" "q2" (.int 0) ]

/-- The rules of `nondet-repeat.quiver`. -/
def nondetRepeatRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ removal (patVar "q0" "a" "x" "n")
      , insertion (insExpr "q0" (.sym "a") (var "x") (.plus (var "n") (.int 1))) ] ]

/-- The strategy of `nondet-repeat.quiver`: the `repeat` strategy, with three
iterations at the most. -/
def nondetRepeatStrategy : Strategy :=
  { label := "repeatTest", kind := .repeat, maxIterations := 3, rules := nondetRepeatRules }

/-- The automaton of `nondet-strategy.quiver`: two transitions out of `q0` on the
symbol `a`. -/
def nondetStrategyAutomaton : Automaton :=
  mkAutomaton "q0" ["q1", "q2"]
    [ trans "q0" "a" "q1" (.int 0)
    , trans "q0" "a" "q2" (.int 0) ]

/-- The rules of `nondet-strategy.quiver`. -/
def nondetStrategyRules : List Rule :=
  [ rule (patVar "q0" "a" "x" "n")
      [ insertion (.emit (.plus (var "n") (.int 1))) ] ]

/-- The strategy of `nondet-strategy.quiver`: the `all` strategy. -/
def nondetStrategyStrategy : Strategy :=
  { label := "allTest", kind := .all, maxIterations := defaultMaxIterations,
    rules := nondetStrategyRules }

/-! ## The counter machine -/

/--
The machine of the example: it reads a unary number in its first counter and
tells whether it is even.

The instruction `L1` has three cases: the counter at zero, the counter at
one, and every other value; the instruction `L2` has one.
-/
def articleMachine : QMachine :=
  { instrs :=
      [ { name := "L1"
        , cases :=
            [ { counter := 0, test := .is 0, action := .halt true }
            , { counter := 0, test := .is 1, action := .halt false }
            , { counter := 0
              , test := .other
              , action := .goto "L2" [⟨0, -2⟩, ⟨1, 1⟩] } ] }
      , { name := "L2"
        , cases :=
            [ { counter := 0
              , test := .other
              , action := .goto "L1" [⟨1, -1⟩] } ] } ]
  , start := "L1"
  , counterCount := 2 }

/--
The automaton of `counter-machine.quiver`: the loading phase.

The program reads a word of `a`s, counts them in the first counter, and
starts the machine when it reads the marker `z`.
-/
def counterMachineAutomaton : Automaton :=
  mkAutomaton "q0" ["accept"]
    [ trans "q0" "a" "q0" (.pair (.int 0) (.int 0))
    , trans "q0" "z" "L1" (.pair (.int 0) (.int 0)) ]

/--
The rules of `counter-machine.quiver`: the simulation of the two-counter
machine that reads a unary number and tells whether it is even.

The instructions of the machine are `L1` and `L2`, and the states of the
automaton are the instructions, the loading state `q0` and the two halting
states `accept` and `reject`.  The counters travel in the value of the
internal transition, as the nested pair `(c1, c2)`.
-/
def counterMachineRules : List Rule :=
  [ -- the loading phase: every `a` adds one to the first counter
    rule (patLit "q0" "a" "to" (.pair (qcounterVar 0) (qcounterVar 1)))
      [ insertion (ins "q0" "a" "$to" (.pair (.plus (qcounterVar 0) (.int 1)) (qcounterVar 1)))
      , insertion (ins "q0" "z" "L1" (.pair (.plus (qcounterVar 0) (.int 1)) (qcounterVar 1))) ]
  , -- the `z` starts the machine
    rule (patLit "q0" "z" "to" (.pair (qcounterVar 0) (qcounterVar 1)))
      [ insertion (insInternal "L1" "$to" (.pair (qcounterVar 0) (qcounterVar 1))) ]
  , -- L1, with the counter at zero: the machine halts, accepting
    rule (patInternal "L1" "next" (.pair (.int 0) (qcounterVar 1)))
      [ removal (patInternal "L1" "next" (.pair (.int 0) (qcounterVar 1)))
      , insertion (insInternal "L1" "accept" (.pair (.int 0) (qcounterVar 1))) ]
  , -- L1, with the counter at one: the machine halts, rejecting
    rule (patInternal "L1" "next" (.pair (.int 1) (qcounterVar 1)))
      [ removal (patInternal "L1" "next" (.pair (.int 1) (qcounterVar 1)))
      , insertion (insInternal "L1" "reject" (.pair (.int 1) (qcounterVar 1))) ]
  , -- L1, with any other counter: subtract two, add one to the second
    rule (patInternal "L1" "next" (.pair (qcounterVar 0) (qcounterVar 1)))
      [ removal (patInternal "L1" "next" (.pair (qcounterVar 0) (qcounterVar 1)))
      , insertion (insInternal "L1" "L2"
          (.pair (.minus (qcounterVar 0) (.int 2)) (.plus (qcounterVar 1) (.int 1))))
      , insertion (insInternal "L2" "L2"
          (.pair (.minus (qcounterVar 0) (.int 2)) (.plus (qcounterVar 1) (.int 1)))) ]
  , -- L2: subtract one from the second counter and go back to L1
    rule (patInternal "L2" "next" (.pair (qcounterVar 0) (qcounterVar 1)))
      [ removal (patInternal "L2" "next" (.pair (qcounterVar 0) (qcounterVar 1)))
      , insertion (insInternal "L2" "L1"
          (.pair (qcounterVar 0) (.minus (qcounterVar 1) (.int 1))))
      , insertion (insInternal "L1" "L1"
          (.pair (qcounterVar 0) (.minus (qcounterVar 1) (.int 1)))) ] ]


