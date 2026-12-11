/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton

/-!
# The rendering of the terms, the values and the traces

The reference implementation renders the terms and the values in a
human-readable form, and the trace of a run shows that rendering.  The
renderings of this module are the ones of the reference implementation, so
that its traces can be reproduced verbatim.

The rendering of an automaton value shows only its size, as the reference
implementation does: the automaton of a value is not rendered in full, because
the rendering would not terminate on a value that holds an automaton holding
such a value.
-/

namespace Quiver

@[expose] public section

/-- The trace of a run: the lines the run prints, in order. -/
abbrev Trace := List String

mutual

/--
The rendering of an expression, as the trace shows it.

The rendering of a pattern is the one of the source of the pattern: a pair is
written `(a,b)`, an arrow `a -> b`, and a variable keeps its name.
-/
def exprToString : Expr → String
  | .sym name => name
  | .epsilon => Label.internalName
  | .pair l r => "(" ++ exprToString l ++ "," ++ exprToString r ++ ")"
  | .seq items =>
      let s := listExprToString items
      if s == "" then "[seq]" else "[seq " ++ s ++ "]"
  | .arrow l r => exprToString l ++ " -> " ++ exprToString r
  | .plus l r => exprToString l ++ " + " ++ exprToString r
  | .minus l r => exprToString l ++ " - " ++ exprToString r
  | .int n => toString n
  | .bool b => if b then "true" else "false"
  | .bind _ _ => "<bind>"
  | .wildcard => "_"
  | .lam params body => "fn " ++ String.intercalate "," params ++ " => " ++ exprToString body
  | .app f a => exprToString f ++ "(" ++ exprToString a ++ ")"
  | .emit e => "emit(" ++ exprToString e ++ ")"
  | .stateRef => "$state"
  | .transitionsFrom s => "transitions-from(" ++ exprToString s ++ ")"
  | .targetsFrom s => "targets-from(" ++ exprToString s ++ ")"
  | .symbolsFrom s => "symbols-from(" ++ exprToString s ++ ")"
  | .isEmpty e => "is-empty(" ++ exprToString e ++ ")"
  | .size e => "size(" ++ exprToString e ++ ")"
  | .setOf e => "set(" ++ exprToString e ++ ")"
  | .union l r => "union(" ++ exprToString l ++ "," ++ exprToString r ++ ")"
  | .intersection l r => "intersection(" ++ exprToString l ++ "," ++ exprToString r ++ ")"
  | .difference l r => "difference(" ++ exprToString l ++ "," ++ exprToString r ++ ")"
  | .contains s e => "contains(" ++ exprToString s ++ "," ++ exprToString e ++ ")"
  | .cloneAutomaton => "clone-automaton()"
  | .freshState => "fresh-state()"

/-- The rendering of a list of expressions. -/
def listExprToString : List Expr → String
  | [] => ""
  | [e] => exprToString e
  | e :: es => exprToString e ++ "," ++ listExprToString es

/--
The rendering of a value, as the output of `emit` and the trace show it.
-/
def valueToString : Value → String
  | .symbol l => l.render
  | .pair l r => "(" ++ valueToString l ++ "," ++ valueToString r ++ ")"
  | .seq items =>
      let s := listValueToString items
      if s == "" then "[seq]" else "[seq " ++ s ++ "]"
  | .int n => toString n
  | .bool b => if b then "true" else "false"
  | .func params _ _ => "<fn " ++ String.intercalate "," params ++ " => ...>"
  | .automaton m =>
      "<automaton states=" ++ toString m.states.length ++ " transitions=" ++
        toString m.transitions.length ++ ">"
  | .set items =>
      let s := listValueToString items
      if s == "" then "{}" else "{" ++ s ++ "}"

/-- The rendering of a list of values. -/
def listValueToString : List Value → String
  | [] => ""
  | [v] => valueToString v
  | v :: vs => valueToString v ++ "," ++ listValueToString vs

/-- The rendering of a transition, as the trace shows it. -/
def transitionToString (t : Transition) : String :=
  "(" ++ t.source ++ "," ++ t.label.render ++ ")->(" ++ t.target ++ "," ++
    valueToString t.value ++ ")"

/-- The rendering of a list of transitions. -/
def listTransitionToString : List Transition → String
  | [] => ""
  | [t] => transitionToString t
  | t :: ts => transitionToString t ++ "," ++ listTransitionToString ts

/--
The rendering of an automaton: its start state, its states, its accepting
states and its transitions.
-/
def automatonToString (m : Automaton) : String :=
  "automaton start=" ++ m.start ++ " states=[" ++ String.intercalate "," m.states ++
    "] accepting=[" ++ String.intercalate "," m.accepting ++ "] transitions=[" ++
    listTransitionToString m.transitions ++ "]"

end

/--
The rendering of a subject term as a transition, for the trace.

A subject that is not a transition is rendered as any other value.
-/
def subjectToString : Value → String
  | .pair (.pair (.symbol l1) (.symbol l2)) (.pair (.symbol l3) v) =>
      "(" ++ l1.text ++ "," ++ l2.render ++ ")->(" ++ l3.text ++ "," ++ valueToString v ++ ")"
  | v => valueToString v

/-! ## The lines of the trace -/

/-- The rendering of a list of labels, as the trace does: a single label is
written alone, and several labels are written as a set. -/
def labelsToString (labels : List Label) : String :=
  match labels with
  | [l] => l.render
  | _ => "{" ++ String.intercalate "," (labels.map Label.render) ++ "}"

/-- The trace line of a step that follows a transition. -/
def traceStep (state : String) (label : Label) (t : Transition) : String :=
  "trace step state=" ++ state ++ " symbol=" ++ label.render ++ " transition=" ++
    transitionToString t

/-- The trace line of a step that finds no transition. -/
def traceStepNull (state : String) (label : Label) : String :=
  "trace step state=" ++ state ++ " symbol=" ++ label.render ++
    " transition=NULL (no transition)"

/-- The trace line of a step in which no rule fired. -/
def traceNoRule : String := "trace   no rule fired"

/-- The trace line of a rule that fired. -/
def traceRuleFired (pattern : Expr) : String :=
  "trace   rule fired: " ++ exprToString pattern

/-- The trace line of a removal. -/
def traceRemove (source : String) (labels : List Label) : String :=
  "trace   remove transition (" ++ source ++ "," ++ labelsToString labels ++ ")->*"

/-- The trace line of an insertion. -/
def traceInsert (source : String) (label : Label) (target : String) (value : Value) : String :=
  "trace   insert transition (" ++ source ++ "," ++ label.render ++ ")->(" ++ target ++ "," ++
    valueToString value ++ ")"

/-- The trace line of a firing of a sweep. -/
def traceSweep (pattern : Expr) (subject : Value) : String :=
  "trace   sweep: " ++ exprToString pattern ++ " on " ++ subjectToString subject

/-- The line an `emit` prints. -/
def traceEmit (value : Value) : String := valueToString value

end

end Quiver
