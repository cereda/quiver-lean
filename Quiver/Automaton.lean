/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality

/-!
# The automaton of Quiver

This module gives the operations the interpreter performs on the automaton:
the lookup of Definition "the lookup", the subject of Definition "the subject",
and the two elementary actions of the clauses, the removal and the insertion.

The reference implementation mutates the automaton in place; the Lean model
returns a new automaton instead, which is the same thing under the immutable
representation of Lean.
-/

namespace Quiver

@[expose] public section

/-! ## Accessors -/

namespace Automaton

/-- The initial state of the automaton. -/
def start : Automaton → String
  | .mk s _ _ _ _ => s

/-- The states of the automaton. -/
def states : Automaton → List String
  | .mk _ st _ _ _ => st

/-- The accepting states of the automaton. -/
def accepting : Automaton → List String
  | .mk _ _ ac _ _ => ac

/-- The transitions of the automaton, in insertion order. -/
def transitions : Automaton → List Transition
  | .mk _ _ _ tr _ => tr

/-- The number of fresh states minted so far. -/
def freshCounter : Automaton → Nat
  | .mk _ _ _ _ c => c

end Automaton

/-! ## Building and growing the automaton -/

/-- Adds a state to the set of the states of the automaton. -/
def Automaton.addState (m : Automaton) (state : String) : Automaton :=
  if memString state m.states then m else
    match m with
    | .mk s st ac tr c => .mk s (st ++ [state]) ac tr c

/-- Adds a state to the accepting set of the automaton. -/
def Automaton.addAccepting (m : Automaton) (state : String) : Automaton :=
  if memString state m.accepting then m else
    match m with
    | .mk s st ac tr c => .mk s st (ac ++ [state]) tr c

/--
Appends a transition, registering both endpoints as states.

Several transitions may leave the same `(source, label)` pair, which makes the
automaton non-deterministic.
-/
def Automaton.addTransition (m : Automaton) (source : String) (label : Label)
    (target : String) (value : Value) : Automaton :=
  match m.addState source |>.addState target with
  | .mk s st ac tr c => .mk s st ac (tr ++ [.mk source label target value]) c

/--
The name of the fresh state minted at the counter `c`: `g0`, `g1`, and so on.

The name depends on the counter alone, and not on the states the automaton
knows: the generator does not consult them.
-/
def freshName (c : Nat) : String := "g" ++ toString c

/--
Mints a fresh state: a name the automaton mints while it runs.

The names are `g0`, `g1`, and so on, and the counter never goes back, so every
name is minted once.  The name is reserved as soon as it is minted: it joins
the set of the states of the automaton, and that set only grows.

The generator does *not* consult the states the program declared: a program
that declares a state named `g0` receives that very name from the first
minting, and the fresh state and the declared one are then the same state.
-/
def Automaton.freshState (m : Automaton) : String × Automaton :=
  match m with
  | .mk s st ac tr c => (freshName c, .mk s (st ++ [freshName c]) ac tr (c + 1))

/-- Deep-copies the automaton: new state sets and a new transition list. -/
def Automaton.clone (m : Automaton) : Automaton :=
  match m with
  | .mk s st ac tr c => .mk s st ac tr c

/-! ## The lookup and the subject -/

/--
The lookup of Definition "the lookup": the first transition with the key
`(source, label)`, if there is one.

The transitions are kept in insertion order and the lookup takes the first
match, which is what the reference implementation does.
-/
def lookup (m : Automaton) (source : String) (label : Label) : Option Transition :=
  m.transitions.find? fun t => match t with
    | .mk s l _ _ => s == source && l == label

/-- The transitions that leave a state on a label. -/
def transitionsFrom (m : Automaton) (source : String) (label : Label) : List Transition :=
  m.transitions.filter fun t => match t with
    | .mk s l _ _ => s == source && l == label

/--
The subject of Definition "the subject": the term `((source, label), (target, value))`.

The label of the transition is carried as it is, so that a pattern may single
out the internal marker.
-/
def subject (t : Transition) : Value :=
  match t with
  | .mk s l dst v =>
      .pair (.pair (.symbolOf s) (.symbol l)) (.pair (.symbolOf dst) v)

/-- The source state of a transition. -/
def Transition.source : Transition → String
  | .mk s _ _ _ => s

/-- The label of a transition. -/
def Transition.label : Transition → Label
  | .mk _ l _ _ => l

/-- The target state of a transition. -/
def Transition.target : Transition → String
  | .mk _ _ dst _ => dst

/-- The payload of a transition. -/
def Transition.value : Transition → Value
  | .mk _ _ _ v => v

@[simp] theorem Transition.source_mk (s : String) (l : Label) (dst : String) (v : Value) :
    (Transition.mk s l dst v).source = s := rfl

@[simp] theorem Transition.label_mk (s : String) (l : Label) (dst : String) (v : Value) :
    (Transition.mk s l dst v).label = l := rfl

@[simp] theorem Transition.target_mk (s : String) (l : Label) (dst : String) (v : Value) :
    (Transition.mk s l dst v).target = dst := rfl

@[simp] theorem Transition.value_mk (s : String) (l : Label) (dst : String) (v : Value) :
    (Transition.mk s l dst v).value = v := rfl

/--
The transitions that leave a state, as the primitive `transitions-from`
returns them: a sequence of `(symbol, target)` pairs.
-/
def transitionsFromValue (m : Automaton) (name : String) : List Value :=
  (m.transitions.filter fun t => t.source == name).map fun t =>
    Value.pair (Value.symbol t.label) (Value.symbolOf t.target)

/-- The distinct targets of the transitions that leave a state, as the
primitive `targets-from` returns them. -/
def targetsFromValue (m : Automaton) (name : String) : List Value :=
  ((m.transitions.filter fun t => t.source == name).map Transition.target).eraseDups.map fun s =>
    Value.symbolOf s

/-- The distinct symbols of the transitions that leave a state, as the
primitive `symbols-from` returns them. -/
def symbolsFromValue (m : Automaton) (name : String) : List Value :=
  ((m.transitions.filter fun t => t.source == name).map Transition.label).eraseDups.map fun l =>
    Value.symbol l

/-! ## The two elementary actions -/

/--
The key of the transitions a removal clause denotes: the source state and the
labels of the transitions, which are several when the clause denotes a set of
symbols.
-/
structure RemovalKey where
  /-- The source state. -/
  source : String
  /-- The labels of the transitions to remove. -/
  labels : List Label
  deriving DecidableEq, BEq, Repr

/--
An internal representation of a full transition produced by evaluating a
clause's right-hand side, ready to be inserted into the automaton.
-/
structure TransKey where
  /-- The source state. -/
  source : String
  /-- The label of the transition. -/
  label : Label
  /-- The target state. -/
  target : String
  /-- The payload of the transition. -/
  value : Value

/--
The labels a value denotes in a symbol position: the label of the symbol
itself, or the labels of the elements of a set.

The value denotes nothing when it is neither a symbol nor a set of symbols.
-/
def symbolLabels : Value → Option (List Label)
  | .symbol l => some [l]
  | .set items =>
      let rec go : List Value → Option (List Label)
        | [] => some []
        | v :: vs => match v with
          | .symbol l => match go vs with
            | some ls => some (l :: ls)
            | none => none
          | _ => none
      go items
  | _ => none

/--
The names a value denotes in a state position: the name of the symbol itself,
or the names of the elements of a set.
-/
def symbolNames : Value → Option (List String)
  | .symbol l => some [l.text]
  | .set items =>
      let rec go : List Value → Option (List String)
        | [] => some []
        | v :: vs => match v with
          | .symbol l => match go vs with
            | some ns => some (l.text :: ns)
            | none => none
          | _ => none
      go items
  | _ => none

/-- The key denoted by the source state and the labels of a transition. -/
def transitionKeyOfSrc (src : Value) (labels : Value) : Option RemovalKey :=
  match src with
  | .symbol l => (symbolLabels labels).map fun ls => ⟨l.text, ls⟩
  | _ => none

/-- The key denoted by the left half of the value of a removal clause. -/
def transitionKeyOfKey (key : Value) : Option RemovalKey :=
  match key with
  | .pair src labels => transitionKeyOfSrc src labels
  | _ => none

/--
Extracts the `(source, label)` key from a value that denotes a transition.

The value is the shape of the subject of a step, that is the arrow
`((source, label), (target, value))`: the left-hand side of a clause is
matched against that subject, so it evaluates to that shape when it applies.
The label may be a set, in which case the key denotes every transition whose
label belongs to the set: this is the bulk removal of a clause.
-/
def transitionKey (v : Value) : Option RemovalKey :=
  match v with
  | .pair key _ => transitionKeyOfKey key
  | _ => none

/-- The transitions denoted by a source state, a set of labels, a set of
targets and a payload: one per combination. -/
def bulkTransitions (src : String) (labels targets value : Value) : List TransKey :=
  match symbolLabels labels, symbolNames targets with
  | some ls, some ns => ls.flatMap fun lab => ns.map fun n => ⟨src, lab, n, value⟩
  | _, _ => []

/-- The transitions denoted by the two halves of the value of an insertion
clause. -/
def transitionsOfPair (key target : Value) : List TransKey :=
  match key, target with
  | .pair src labels, .pair targets value =>
      match src with
      | .symbol l => bulkTransitions l.text labels targets value
      | _ => []
  | _, _ => []

/--
Extracts the full transitions `(source, label) -> (target, value)` from a
value.

The label and the target state may be sets, in which case the value denotes
several transitions: one per element of the set, and one per combination of
the two sets when both of them are sets.  This is the bulk insertion of a
clause.
-/
def transitionsOf (v : Value) : List TransKey :=
  match v with
  | .pair key target => transitionsOfPair key target
  | _ => []

/-- Removes every transition with the given `(source, label)` key. -/
def removeTransition (m : Automaton) (key : RemovalKey) : Automaton :=
  match m with
  | .mk s st ac tr c =>
      .mk s st ac
        (tr.filter fun t =>
          !(t.source == key.source && key.labels.any fun x => x == t.label))
        c

/--
Inserts the transitions denoted by a clause.

The transitions that share a key with the ones being inserted are removed
first, so that a rule-driven insert leaves at most one transition under each
key it inserts, and the automaton stays functional at the states it inserts
at.  When the insertion denotes several transitions with the same key, the
bulk action of the clause keeps them all.
-/
def insertTransitions (m : Automaton) (ts : List TransKey) : Automaton :=
  match ts with
  | [] => m
  | _ =>
      let keys := ts.map fun t => (t.source, t.label)
      let cleared := match m with
        | .mk s st ac tr c =>
            .mk s st ac
              (tr.filter fun t => !keys.any (fun k => k.1 == t.source && k.2 == t.label))
              c
      ts.foldl (fun acc t => acc.addTransition t.source t.label t.target t.value) cleared

end

end Quiver
