/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Parser
public import Quiver.Equality
public import Quiver.Loader
public import Quiver.Programs

public meta import Quiver.Parser
public meta import Quiver.Equality
public meta import Quiver.Loader
public meta import Quiver.Programs

/-!
# The examples of the parser

This module runs the parser of `Quiver.Parser` on the programs of the
reference implementation, and checks that the programs it reads are the
programs it describes.

The programs are given as text, which is the way a program reaches the
interpreter; the hand-written transcriptions of `Quiver.Programs` are the
oracle: the parser must read the same automaton and the same rules.

The checks are of three kinds:

* the automaton the parsed header builds is the automaton of the transcription;
* the rules the parser reads are the rules of the transcription;
* the run of the parsed program gives the trace of the transcription, which is
  the trace the reference implementation gives.

The last check is the strongest one: it goes through the parser, the builder
of the automaton, the matcher, the rewriter and the recogniser, and it ends
with a trace that was compared with the reference implementation byte for byte.

The texts are the texts of the example programs of the reference
implementation, comments included: the layout of a program is not
significant, for the lexer reads the tokens and the tokens do not depend on
it.
-/

namespace Quiver

@[expose] public section

/-! ## The texts of the programs -/

/-- The text of `simple.quiver`. -/
def simpleText : String :=
  "# Simple recognizer for the language \"ab\" (no adaptive rules).
@fsm => {
  start => q0
  accepting => $seq [ q2 ]
  mapping => {
    (q0, a) -> (q1, 0)
    (q1, b) -> (q2, 0)
  }
}"

/-- The text of `abn.quiver`. -/
def abnText : String :=
  "# Quiver recognizer for the language a^n b^n (n >= 1).
@fsm => {
  start => q0
  accepting => $seq [ q2 ]
  mapping => {
    (q0, a) -> (q0, 0)
    (q0, b) -> (q1, 0)
    (q1, b) -> (q1, 0)
  }
}

(q0, a) -> ($x, $n) => {
  (q0, a) -> ($x, $n) => _
  _ => (q0, a) -> ($x, $n + 1)
  _ => (q0, b) -> (q1, $n + 1)
}

(q0, b) -> ($x, 1) => {
  _ => (q0, b) -> (q2, 0)
}

(q0, b) -> ($x, $n) => {
  _ => (q0, b) -> (q1, $n - 1)
  _ => (q1, b) -> (q1, $n - 1)
}

(q1, b) -> ($x, 1) => {
  _ => (q1, b) -> (q2, 0)
}

(q1, b) -> ($x, $n) => {
  _ => (q1, b) -> (q1, $n - 1)
}"

/-- The text of `strategy.quiver`. -/
def strategyText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  strategy => repeatTest
  mapping => {
    (q0, a) -> (q1, 0)
  }
}

strategy repeatTest repeat max 3 => {
  (q0, a) -> ($x, $n) => {
    (q0, a) -> ($x, $n) => _
    _ => (q0, a) -> ($x, $n + 1)
  }
}"

/-- The text of `counter-machine.quiver`. -/
def counterMachineText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ accept ]
  mapping => {
    (q0, a) -> (q0, (0, 0))
    (q0, z) -> (L1, (0, 0))
  }
}

(q0, a) -> ($to, ($c1, $c2)) => {
  _ => (q0, a) -> ($to, ($c1 + 1, $c2))
  _ => (q0, z) -> (L1, ($c1 + 1, $c2))
}

(q0, z) -> ($to, ($c1, $c2)) => {
  _ => (L1, epsilon) -> ($to, ($c1, $c2))
}

(L1, epsilon) -> ($next, (0, $c2)) => {
  (L1, epsilon) -> ($next, (0, $c2)) => _
  _ => (L1, epsilon) -> (accept, (0, $c2))
}

(L1, epsilon) -> ($next, (1, $c2)) => {
  (L1, epsilon) -> ($next, (1, $c2)) => _
  _ => (L1, epsilon) -> (reject, (1, $c2))
}

(L1, epsilon) -> ($next, ($c1, $c2)) => {
  (L1, epsilon) -> ($next, ($c1, $c2)) => _
  _ => (L1, epsilon) -> (L2, ($c1 - 2, $c2 + 1))
  _ => (L2, epsilon) -> (L2, ($c1 - 2, $c2 + 1))
}

(L2, epsilon) -> ($next, ($c1, $c2)) => {
  (L2, epsilon) -> ($next, ($c1, $c2)) => _
  _ => (L2, epsilon) -> (L1, ($c1, $c2 - 1))
  _ => (L1, epsilon) -> (L1, ($c1, $c2 - 1))
}"

/-- The text of `include-main.quiver`. -/
def includeMainText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, a) -> (q0, 0)
    (q0, b) -> (q1, 0)
  }
}
include \"include-sub.quiver\""

/-- The text of `include-sub.quiver`. -/
def includeSubText : String :=
  "# Included rule file: counts a's up.
(q0, a) -> ($x, $n) => {
  (q0, a) -> ($x, $n) => _
  _ => (q0, a) -> ($x, $n + 1)
}"

/-- The text of `set.quiver`: the program that uses sets of symbols. -/
def setText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q1 ]
  mapping => {
    (q0, a) -> (q0, set([b, c]))
  }
}

(q0, a) -> ($to, %syms) => {
  _ => emit(%syms)
  _ => (q0, %syms) -> (q1, 0)
}

(q0, b) -> ($to, $n) => {
  each (q0, %s) -> ($t, $v) => { }
  _ => emit(%s)
  _ => (q0, b) -> ($to, %s)
}"

/-- The text of `guard.quiver`: the program whose second rule has a guard. -/
def guardText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q2 ]
  mapping => {
    (q0, a) -> (q0, 0)
    (q0, b) -> (q1, 0)
  }
}

(q0, a) -> ($x, $n) => {
  (q0, a) -> ($x, $n) => _
  _ => (q0, a) -> ($x, $n + 1)
  _ => (q0, b) -> (q1, $n + 1)
}

(q0, b) -> ($x, $n) when $n => {
  _ => (q0, b) -> (q2, 0)
}"

/-- The text of `primitives.quiver`: the program that uses the primitives. -/
def primitivesText : String :=
  "@fsm => {
  start => q0
  accepting => $seq [ q2 ]
  mapping => {
    (q0, a) -> (q0, 0)
    (q0, b) -> (q1, 0)
    (q1, b) -> (q2, 0)
    (q1, c) -> (q2, 0)
  }
}

(q0, a) -> ($x, $n) => {
  _ => emit($state)
  _ => (q0, a) -> ($x, $n + 1)
}

(q0, b) -> ($x, $n) => {
  _ => emit(transitions-from(q0))
  _ => (q0, b) -> ($x, $n + 1)
}

(q1, c) -> ($x, $n) => {
  _ => emit(clone-automaton())
  _ => (q2, c) -> ($x, 0)
}"

/-- The text of `fresh.quiver`: the program that mints a fresh state. -/
def freshText : String :=
  "# Quiver example: the generator of fresh states.
#
# `fresh-state()` mints a state the automaton does not know yet: the names
# are g0, g1, and so on, and the set of states only grows. The primitive is
# the generator of the theory: it names an element of the universe of states
# that the program has not used yet.
#
# The program below reads the word `ab`. The rule rewrites the transition out
# of q0 on `a` so that it leads to a fresh state, and the sweep that follows
# gives the fresh state a transition of its own. The automaton therefore
# grows one state per symbol, and the run ends in the accepting state q2.
#
#   quiver -i fresh.quiver a b

@fsm => {
  start => q0
  accepting => $seq [ q2 ]
  mapping => {
    (q0, a) -> (q1, 0)
    (q1, b) -> (q2, 0)
  }
}

(q0, a) -> ($to, $n) => {
  # The fresh state is the target of the rewritten transition.
  _ => (q0, a) -> (fresh-state(), $n)
  # The sweep sees the transition that was just inserted, so the fresh
  # state gets a transition of its own.
  each (q0, $sym) -> ($target, $v) => {
    _ => ($target, b) -> (q2, 0)
  }
}"

/-- The text of `input.quiver`: the program that declares its own input. -/
def inputText : String :=
  "# Quiver example: a program that declares its own input.
#
# The `input` key of the header declares the default input of the run: the
# sequence of symbols the program recognizes. The command line overrides it,
# and a program that declares no input and gets none from the command line
# fails.
#
# The program below recognizes the word `ab`:
#
#   quiver -i input.quiver            # the input of the header: a, b
#   quiver -i input.quiver x y        # the command line wins

@fsm => {
  start => q0
  accepting => $seq [ q2 ]
  input => $seq [ a, b ]
  mapping => {
    (q0, a) -> (q1, 0)
    (q1, b) -> (q2, 0)
  }
}"

/-- The text of `symbols.quiver`: the program that reads quoted symbols. -/
def symbolsText : String :=
  "# Quiver example: symbols whose names are not plain identifiers.
#
# A double-quoted string is a symbol: its name is the text of the string, and
# the name may hold spaces, commas, and any other character. The bare word
# `epsilon` is the internal transition, and the quoted string \"epsilon\" is
# the ordinary symbol named epsilon: the two never collide.
#
# The program below reads the two symbols `golf` and `epsilon`, with an
# internal transition between them:
#
#   quiver -i symbols.quiver golf epsilon

@fsm => {
  start => q0
  accepting => $seq [ q3 ]
  mapping => {
    (q0, \"golf\") -> (q1, 0)
    (q1, epsilon) -> (q2, 0)
    (q2, \"epsilon\") -> (q3, 0)
  }
}"

/-- The text of `nondet-repeat.quiver`: the non-deterministic mode with the
`repeat` strategy. -/
def nondetRepeatText : String :=
  "# Quiver non-determinism with the 'repeat' strategy.
#
# Two 'a'-transitions from q0. The 'repeat' strategy re-applies the first
# matching rule until no rule matches or maxIterations is reached, each on
# its own automaton clone.
#
# \"a\" is accepted (both paths reach accepting q1 or q2).
# \"b\" is rejected (no transition out of q0 on b).

@fsm => {
  start => q0
  accepting => $seq [ q1, q2 ]
  strategy => repeatTest
  mapping => {
    (q0, a) -> (q1, 0)
    (q0, a) -> (q2, 0)
  }
}

strategy repeatTest repeat max 3 => {
  (q0, a) -> ($x, $n) => {
    (q0, a) -> ($x, $n) => _
    _ => (q0, a) -> ($x, $n + 1)
  }
}"

/-- The text of `nondet-strategy.quiver`: the non-deterministic mode with the
`all` strategy. -/
def nondetStrategyText : String :=
  "# Quiver non-determinism with the 'all' strategy.
#
# Two 'a'-transitions from q0. The 'all' strategy fires the rule on every
# matching transition, each on its own automaton clone.
#
# \"a\" is accepted (both paths reach accepting q1 or q2).
# \"b\" is rejected (no transition out of q0 on b).

@fsm => {
  start => q0
  accepting => $seq [ q1, q2 ]
  strategy => allTest
  mapping => {
    (q0, a) -> (q1, 0)
    (q0, a) -> (q2, 0)
  }
}

strategy allTest all => {
  (q0, a) -> ($x, $n) => {
    _ => emit($n + 1)
  }
}"

/-! ## The declarations of a parsed program -/

/-- True when the program builds the given automaton. -/
def buildsAutomaton (decls : Option (List Decl)) (m : Automaton) : Bool :=
  match buildAutomaton (headerOf decls) with
  | none => false
  | some m' => automEq m' m

/-- True when the program declares the given rules. -/
def hasRules (decls : Option (List Decl)) (rules : List Rule) : Bool :=
  listRuleEq (rulesOf decls) rules

/-- True when the program declares the given strategies. -/
def hasStrategies (decls : Option (List Decl)) (strategies : List Strategy) : Bool :=
  listStrategyEq (strategiesOf decls) strategies

/-- The input the header of the program declares, when it declares one. -/
def declaredInput (decls : Option (List Decl)) : Option (List String) :=
  match headerOf decls with
  | none => none
  | some h => h.input

/-- The strategy the run of the program consults: the one the header names, or
the default one. -/
def activeStrategyOfDecls (decls : Option (List Decl)) : Option Strategy :=
  match decls with
  | none => none
  | some ds =>
      some (activeStrategyOf (headerStrategyLabel (firstHeader ds))
        (ds.filterMap Decl.strategy?) (ds.filterMap Decl.rule?))

/-! ## The checks -/

/-- The parser reads `simple.quiver`, and the automaton it builds is the one of
the transcription. -/
theorem parsed_simple_automaton : buildsAutomaton (parseSource simpleText) simpleAutomaton = true := by
  native_decide

/-- The parser reads `simple.quiver`, and the program accepts the word `ab`. -/
theorem parsed_simple_accepts :
    accepts ["a", "b"] (automatonOf (parseSource simpleText)) none = true := by
  native_decide

/-- The parser reads `abn.quiver`, and the rules it reads are the rules of the
transcription. -/
theorem parsed_abn_rules : hasRules (parseSource abnText) abnRules = true := by
  native_decide

/-- The parser reads `abn.quiver`, and the automaton it builds is the one of the
transcription. -/
theorem parsed_abn_automaton : buildsAutomaton (parseSource abnText) abnAutomaton = true := by
  native_decide

/--
The parser reads `abn.quiver`, and the run of the program it reads gives the
trace of the transcription.

The trace is the one of the reference implementation, byte for byte.
-/
theorem parsed_abn_trace :
    recognize ["a", "a", "b", "b"] (automatonOf (parseSource abnText))
      (firstStrategy (rulesOf (parseSource abnText))) =
      recognize ["a", "a", "b", "b"] abnAutomaton (firstStrategy abnRules) := by
  native_decide

/-- The parser reads `strategy.quiver`, and the strategy it reads is the one of
the transcription. -/
theorem parsed_strategy :
    hasStrategies (parseSource strategyText) (match strategyRepeat with
      | some s => [s]
      | none => []) = true := by
  native_decide

/-- The parser reads `counter-machine.quiver`, and the rules it reads are the
rules of the transcription. -/
theorem parsed_counterMachine_rules : hasRules (parseSource counterMachineText) counterMachineRules = true := by
  native_decide

/-- The parser reads `counter-machine.quiver`, and the automaton it builds is
the one of the transcription. -/
theorem parsed_counterMachine_automaton :
    buildsAutomaton (parseSource counterMachineText) counterMachineAutomaton = true := by
  native_decide

/--
The parser reads `counter-machine.quiver`, and the run of the program it reads
gives the trace of the transcription.

The trace is the one of the reference implementation, byte for byte.
-/
theorem parsed_counterMachine_trace :
    recognize ["a", "a", "z"] (automatonOf (parseSource counterMachineText))
      (firstStrategy (rulesOf (parseSource counterMachineText))) =
      recognize ["a", "a", "z"] counterMachineAutomaton (firstStrategy counterMachineRules) := by
  native_decide

/-- The parser reads `set.quiver`, and the rules it reads are the rules of the
transcription. -/
theorem parsed_set_rules : hasRules (parseSource setText) setRules = true := by
  native_decide

/-- The parser reads `set.quiver`, and the automaton it builds is the one of the
transcription. -/
theorem parsed_set_automaton : buildsAutomaton (parseSource setText) setAutomaton = true := by
  native_decide

/--
The parser reads `set.quiver`, and the run of the program it reads gives the
trace of the transcription.

The trace exercises the sweep, whose set variables collect the values they
match; it is the trace of the reference implementation, byte for byte.
-/
theorem parsed_set_trace :
    recognize ["a", "b"] (automatonOf (parseSource setText))
      (firstStrategy (rulesOf (parseSource setText))) =
      recognize ["a", "b"] setAutomaton (firstStrategy setRules) := by
  native_decide

/-- The parser reads `guard.quiver`, and the rules it reads are the rules of the
transcription. -/
theorem parsed_guard_rules : hasRules (parseSource guardText) guardRules = true := by
  native_decide

/-- The parser reads `guard.quiver`, and the automaton it builds is the one of
the transcription. -/
theorem parsed_guard_automaton : buildsAutomaton (parseSource guardText) guardAutomaton = true := by
  native_decide

/-- The parser reads `guard.quiver`, and the program it reads accepts the word
`ab`, as the transcription does. -/
theorem parsed_guard_accepts :
    accepts ["a", "b"] (automatonOf (parseSource guardText))
      (firstStrategy (rulesOf (parseSource guardText))) = true := by
  native_decide

/-- The parser reads `primitives.quiver`, and the rules it reads are the rules
of the transcription. -/
theorem parsed_primitives_rules : hasRules (parseSource primitivesText) primitivesRules = true := by
  native_decide

/-- The parser reads `primitives.quiver`, and the automaton it builds is the one
of the transcription. -/
theorem parsed_primitives_automaton :
    buildsAutomaton (parseSource primitivesText) primitivesAutomaton = true := by
  native_decide

/-- The parser reads `fresh.quiver`, and the automaton it builds is the one of
the transcription. -/
theorem parsed_fresh_automaton : buildsAutomaton (parseSource freshText) freshAutomaton = true := by
  native_decide

/-- The parser reads `fresh.quiver`, and the rules it reads are the rules of
the transcription. -/
theorem parsed_fresh_rules : hasRules (parseSource freshText) freshRules = true := by
  native_decide

/--
The parser reads `fresh.quiver`, and the run of the program it reads gives the
trace of the transcription.

The trace exercises the generator of fresh states and the sweep that follows
the insertion; it is the trace of the reference implementation, byte for byte.
-/
theorem parsed_fresh_trace :
    recognize ["a", "b"] (automatonOf (parseSource freshText))
      (firstStrategy (rulesOf (parseSource freshText))) =
      recognize ["a", "b"] freshAutomaton (firstStrategy freshRules) := by
  native_decide

/-- The parser reads `input.quiver`, and the automaton it builds is the one of
the transcription. -/
theorem parsed_input_automaton : buildsAutomaton (parseSource inputText) inputAutomaton = true := by
  native_decide

/-- The parser reads `input.quiver`, and the input the header declares is the
word `ab`. -/
theorem parsed_input_declared : declaredInput (parseSource inputText) = some inputDeclared := by
  native_decide

/-- The parser reads `input.quiver`, and the program it reads accepts the input
it declares. -/
theorem parsed_input_accepts :
    accepts inputDeclared (automatonOf (parseSource inputText)) none = true := by
  native_decide

/-- The parser reads `symbols.quiver`, and the automaton it builds is the one of
the transcription: the internal transition and the symbol named `epsilon` are
two different labels. -/
theorem parsed_symbols_automaton :
    buildsAutomaton (parseSource symbolsText) symbolsAutomaton = true := by
  native_decide

/--
The parser reads `symbols.quiver`, and the run of the program it reads gives
the trace of the transcription.

The trace shows the three labels as the interpreter renders them: the plain
name `golf` bare, the internal marker bare as well, and the quoted name
`"epsilon"` quoted.
-/
theorem parsed_symbols_trace :
    recognize symbolsInput (automatonOf (parseSource symbolsText)) none =
      recognize symbolsInput symbolsAutomaton none := by
  native_decide

/-- The parser reads `nondet-repeat.quiver`, and the automaton it builds is the
one of the transcription. -/
theorem parsed_nondetRepeat_automaton :
    buildsAutomaton (parseSource nondetRepeatText) nondetRepeatAutomaton = true := by
  native_decide

/--
The parser reads `nondet-repeat.quiver`, and the strategy it reads is the
`repeat` strategy with three iterations at the most.

The rules of the program are the rules of the strategy, and the equality of
the strategies compares them.
-/
theorem parsed_nondetRepeat_strategies :
    hasStrategies (parseSource nondetRepeatText) [nondetRepeatStrategy] = true := by
  native_decide

/-- The parser reads `nondet-repeat.quiver`, and the non-deterministic run of
the program it reads gives the trace of the transcription. -/
theorem parsed_nondetRepeat_trace :
    recognizeNondet ["a"] (automatonOf (parseSource nondetRepeatText))
      (activeStrategyOfDecls (parseSource nondetRepeatText)) =
      recognizeNondet ["a"] nondetRepeatAutomaton (some nondetRepeatStrategy) := by
  native_decide

/-- The parser reads `nondet-strategy.quiver`, and the automaton it builds is
the one of the transcription. -/
theorem parsed_nondetStrategy_automaton :
    buildsAutomaton (parseSource nondetStrategyText) nondetStrategyAutomaton = true := by
  native_decide

/--
The parser reads `nondet-strategy.quiver`, and the strategy it reads is the
`all` strategy.

The rules of the program are the rules of the strategy, and the equality of
the strategies compares them.
-/
theorem parsed_nondetStrategy_strategies :
    hasStrategies (parseSource nondetStrategyText) [nondetStrategyStrategy] = true := by
  native_decide

/-- The parser reads `nondet-strategy.quiver`, and the non-deterministic run of
the program it reads gives the trace of the transcription. -/
theorem parsed_nondetStrategy_trace :
    recognizeNondet ["a"] (automatonOf (parseSource nondetStrategyText))
      (activeStrategyOfDecls (parseSource nondetStrategyText)) =
      recognizeNondet ["a"] nondetStrategyAutomaton (some nondetStrategyStrategy) := by
  native_decide

/-! ## The loader and the parser -/
/-- The loader of the language, with the parser of the language. -/
def languageLoader : Loader :=
  Loader.mk parseSource [("./include-sub.quiver", includeSubText)] id

/--
The loader reads a program that includes another one, with the parser of the
language.

The program is `include-main.quiver`, and the file it includes is
`include-sub.quiver`; the summary of the program holds the rule of the
included file.
-/
theorem parsed_include_loaded :
    (match languageLoader.load "include-main.quiver" includeMainText "." with
      | none => false
      | some s => listRuleEq s.rules (rulesOf (parseSource includeSubText))) = true := by
  native_decide

/-- The loader fails on a program that includes a file the file system does
not have. -/
theorem parsed_include_missing :
    (Loader.mk parseSource [] id).load "include-main.quiver" includeMainText "." = none := by
  native_decide

/-! ## The malformed programs -/

/-- A program that does not parse: the header has no start state. -/
theorem malformed_header : parseSource "@fsm => { accepting => $seq [ q2 ] }" = none := by
  native_decide

/-- A program that does not parse: the rule has no body. -/
theorem malformed_rule : parseSource "(q0, a) -> ($x, $n) =>" = none := by
  native_decide

/-- A program that does not parse: the reserved word is in the wrong slot. -/
theorem malformed_epsilon : parseSource "(q0, epsilon) -> ($x, epsilon)" = none := by
  native_decide

/-- A program that does not parse: the generator is in a pattern. -/
theorem malformed_freshState :
    parseSource "fresh-state() => { _ => (q0, a) -> (q1, 0) }" = none := by
  native_decide

end

end Quiver
