/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality

/-!
# Matching, head types and type compatibility

This module gives the matching of Definition "matching", the head type of
Definition "head type", and the type compatibility of Definition "type
compatibility".

Two levels of typing are modelled, because the reference implementation uses
two of them and they are *not* the same:

* `patternType` and `valueType` are the runtime type tags of the reference
  implementation (`Value.Type`); they are what the interpreter checks before
  it matches a rule.
* `patternHeadType` and `valueHeadType` are the head types of the paper;
  they are the same tags, except that they name the automaton on its own.

The two agree on the patterns — no pattern has the head type `Automaton` — so
the check of the interpreter is redundant, which is what Theorem
`Quiver.TypeSafe.typeCompatible_eq` proves.

The *index* of the rules is coarser still: `subjectHeadKey` folds the
automaton into the functions, because the index buckets the subjects, and the
paper says so.  The index is therefore an optimization only.
-/

namespace Quiver

@[expose] public section

/-! ## Matching -/

/-- Matches a variable: it binds the subject on the first occurrence, and it
checks the subject against what it was bound to on the later ones. -/
def matchVariable (name : String) (subject : Value) (env : Env) : Option Env :=
  match env.lookup name with
  | none => some (env.insert name subject)
  | some bound => if valueEqFull bound subject then some env else none

/--
Matches a set variable against a subject.

A set variable that is not bound yet matches a **set** and binds it: the set
variables of a rule pattern name the set values a program manipulates.

A set variable that is already bound matches the **elements** of the set it
is bound to: the clause of a rule may then denote a set of transitions, and
the action it performs applies to every one of them.
-/
def matchSetVariable (name : String) (subject : Value) (env : Env) : Option Env :=
  match env.lookup name with
  | none => match subject with
    | .set _ => some (env.insert name subject)
    | _ => none
  | some bound => match bound with
    | .set items => if memValue subject items then some env else none
    | _ => none

/-- Matches the reserved word `epsilon`: it matches the internal marker and
nothing else. -/
def matchEpsilon (subject : Value) (env : Env) : Option Env :=
  match subject with
  | .symbol (.internal) => some env
  | _ => none

/-- Matches a literal symbol against a subject. -/
def matchLiteralSymbol (name : String) (subject : Value) (env : Env) : Option Env :=
  match subject with
  | .symbol (.symbol n) => if n == name then some env else none
  | _ => none

/--
Matches a symbol-name pattern against a subject.

`_` is the wildcard; `$`-prefixed names are variables (bound on first
occurrence, occurrence-checked afterwards); `%`-prefixed names are set
variables; any other name must match a literal symbol exactly.

The name is compared against the label of the subject, and not against its
text: the symbol named `epsilon` and the internal marker share a text, and
they are different symbols.
-/
def matchSym (name : String) (subject : Value) (env : Env) : Option Env :=
  if name == "_" then some env
  else if name.startsWith "$" then matchVariable name subject env
  else if name.startsWith "%" then matchSetVariable name subject env
  else matchLiteralSymbol name subject env

/-- Matches an integer literal against a subject. -/
def matchInt (n : Int) (subject : Value) (env : Env) : Option Env :=
  match subject with
  | .int m => if n == m then some env else none
  | _ => none

/-- Matches a boolean literal against a subject. -/
def matchBool (b : Bool) (subject : Value) (env : Env) : Option Env :=
  match subject with
  | .bool c => if b == c then some env else none
  | _ => none

mutual

/--
Matches a pattern against a subject, producing an environment of variable
bindings, or a failure.

Literal symbols match exactly; `$`-prefixed names are variables (bound on
first occurrence, occurrence-checked afterwards); `_` matches anything.  The
reserved word `epsilon` matches the internal marker and nothing else.  Pairs,
sequences and arrows match structurally; arithmetic and the other evaluated
forms never match.
-/
def matchTerm : Expr → Value → Env → Option Env
  | .sym name, subject, env => matchSym name subject env
  | .epsilon, subject, env => matchEpsilon subject env
  | .pair l r, subject, env =>
      match subject with
      | .pair left right =>
          match matchTerm l left env with
          | some env2 => matchTerm r right env2
          | none => none
      | _ => none
  | .seq items, subject, env =>
      match subject with
      | .seq vs => matchSeqList items vs env
      | _ => none
  | .arrow l r, subject, env =>
      match subject with
      | .pair left right =>
          match matchTerm l left env with
          | some env2 => matchTerm r right env2
          | none => none
      | _ => none
  | .plus _ _, _, _ => none
  | .minus _ _, _, _ => none
  | .bind name e, subject, env =>
      match matchTerm e subject env with
      | some env2 => some (env2.insert (Expr.bindingKey name) subject)
      | none => none
  | .int n, subject, env => matchInt n subject env
  | .bool b, subject, env => matchBool b subject env
  | .wildcard, _, env => some env
  | .lam _ _, _, _ => none
  | .app _ _, _, _ => none
  | .emit _, _, _ => none
  | .stateRef, _, _ => none
  | .transitionsFrom _, _, _ => none
  | .targetsFrom _, _, _ => none
  | .symbolsFrom _, _, _ => none
  | .isEmpty _, _, _ => none
  | .size _, _, _ => none
  | .setOf _, _, _ => none
  | .union _ _, _, _ => none
  | .intersection _ _, _, _ => none
  | .difference _ _, _, _ => none
  | .contains _ _, _, _ => none
  | .cloneAutomaton, _, _ => none
  | .freshState, _, _ => none

/-- Matches the items of a sequence pattern elementwise. -/
def matchSeqList : List Expr → List Value → Env → Option Env
  | [], [], env => some env
  | p :: ps, v :: vs, env =>
      match matchTerm p v env with
      | some env2 => matchSeqList ps vs env2
      | none => none
  | _, _, _ => none

end

/-! ## Head types and type compatibility -/

/--
The head type of a pattern or of a term.

`Any` is the head type of the patterns that match a term of any type, that is
of a variable, of the wildcard and of the primitive calls.
-/
inductive HeadType where
  | symbol
  | int
  | bool
  | pair
  | seq
  | func
  | automaton
  | set
  | any
  deriving DecidableEq, BEq, Repr

/--
The head type of a pattern: it is determined by the root form of the pattern.

A binding matches the term it binds, so its head type is the head type of
that term.
-/
def patternHeadType : Expr → HeadType
  | .sym name =>
      if name == "_" || name.startsWith "$" then .any
      else if name.startsWith "%" then .set
      else .symbol
  | .epsilon => .symbol
  | .pair _ _ => .pair
  | .seq _ => .seq
  | .arrow _ _ => .pair
  | .plus _ _ => .int
  | .minus _ _ => .int
  | .int _ => .int
  | .bind _ e => patternHeadType e
  | .wildcard => .any
  | .bool _ => .bool
  | .lam _ _ => .func
  | .app _ _ => .func
  | .emit _ => .any
  | .stateRef => .any
  | .transitionsFrom _ => .any
  | .targetsFrom _ => .any
  | .symbolsFrom _ => .any
  | .isEmpty _ => .any
  | .size _ => .any
  | .setOf _ => .any
  | .union _ _ => .any
  | .intersection _ _ => .any
  | .difference _ _ => .any
  | .contains _ _ => .any
  | .cloneAutomaton => .any
  | .freshState => .any

/--
The head type of a term.

The paper defines the head type of a term as the head type of the pattern
form that produced it, with two exceptions: the value of an application
`f(t)` is the value of the body of the function, so its head type is that of
the result, and the value of `clone-automaton()` is an automaton, which has a
head type of its own.  The automaton does not record the provenance of its
payloads, so the head type of a term is computed structurally here; the two
agree on every term the interpreter builds, except for the value of an
application, whose head type is the head type of the result of the body.
-/
def valueHeadType : Value → HeadType
  | .symbol _ => .symbol
  | .int _ => .int
  | .bool _ => .bool
  | .pair _ _ => .pair
  | .seq _ => .seq
  | .func _ _ _ => .func
  | .automaton _ => .automaton
  | .set _ => .set

/--
Type compatibility, Definition "type compatibility": a pattern is
type-compatible with a term when its head type is `Any` or when it is the
head type of the term.
-/
def typeCompatible (pattern : Expr) (subject : Value) : Bool :=
  decide (patternHeadType pattern = .any ∨ patternHeadType pattern = valueHeadType subject)

/-! ## The runtime type tags of the interpreter -/

/--
The runtime type tags of the reference implementation (`Value.Type`).

They are the head types without `Any`, and with the automaton on its own.
-/
inductive VType where
  | symbol
  | int
  | bool
  | pair
  | seq
  | func
  | automaton
  | set
  deriving DecidableEq, BEq, Repr

/-- The head type that corresponds to a runtime type tag. -/
def VType.toHeadType : VType → HeadType
  | .symbol => .symbol
  | .int => .int
  | .bool => .bool
  | .pair => .pair
  | .seq => .seq
  | .func => .func
  | .automaton => .automaton
  | .set => .set

/--
The top-level runtime type a pattern expects to match, or nothing when the
pattern matches a subject of any type.
-/
def patternType : Expr → Option VType
  | .sym name =>
      if name == "_" || name.startsWith "$" then none
      else if name.startsWith "%" then some .set
      else some .symbol
  | .epsilon => some .symbol
  | .pair _ _ => some .pair
  | .seq _ => some .seq
  | .arrow _ _ => some .pair
  | .plus _ _ => some .int
  | .minus _ _ => some .int
  | .int _ => some .int
  | .bind _ e => patternType e
  | .wildcard => none
  | .bool _ => some .bool
  | .lam _ _ => some .func
  | .app _ _ => some .func
  | _ => none

/-- The runtime type of a value. -/
def valueType : Value → VType
  | .symbol _ => .symbol
  | .int _ => .int
  | .bool _ => .bool
  | .pair _ _ => .pair
  | .seq _ => .seq
  | .func _ _ _ => .func
  | .automaton _ => .automaton
  | .set _ => .set

/--
The type check the interpreter performs before it matches a rule: the
pattern's runtime type must be the subject's runtime type, unless the pattern
matches a subject of any type.
-/
def typeCompatibleImpl (pattern : Expr) (subject : Value) : Bool :=
  match patternType pattern with
  | none => true
  | some t => decide (t = valueType subject)

/-! ## The head keys of the rule index -/

/--
The head keys of the rule index: the root type a pattern can match, or a
subject can present.

The index is coarser than the head types: the automaton is grouped with the
functions, because the index has one bucket per head key and the automaton
shares the bucket of the functions.
-/
inductive HeadKey where
  | symbol
  | pair
  | seq
  | int
  | bool
  | func
  | set
  | any
  deriving DecidableEq, BEq, Repr

/-- The head key of a pattern. -/
def patternHeadKey (pattern : Expr) : HeadKey :=
  match patternHeadType pattern with
  | .symbol => .symbol
  | .int => .int
  | .bool => .bool
  | .pair => .pair
  | .seq => .seq
  | .func => .func
  | .set => .set
  | .automaton => .func
  | .any => .any

/-- The head key of a subject. -/
def subjectHeadKey (subject : Value) : HeadKey :=
  match valueHeadType subject with
  | .symbol => .symbol
  | .int => .int
  | .bool => .bool
  | .pair => .pair
  | .seq => .seq
  | .func => .func
  | .set => .set
  | .automaton => .func
  | .any => .any

/-- The head keys a subject may carry: every one of them has a bucket in the
rule index. -/
def subjectKeys : List HeadKey :=
  [.symbol, .pair, .seq, .int, .bool, .func, .set]

/--
Builds the rule index: the rules that may fire on a subject of a given head
key, in the order they were declared.

A rule whose pattern matches a subject of any type — a wildcard, a variable,
or a binding over one — belongs to every bucket, so the index returns the
rules of the bucket together with those, in source order.  The source order
matters: the `first` strategy fires the first rule that matches, so the index
must not reorder the rules it returns.
-/
def buildRuleIndex (rules : List Rule) : List (HeadKey × List Rule) :=
  subjectKeys.map fun key =>
    (key, rules.filter fun r =>
      decide (patternHeadKey r.pattern = key ∨ patternHeadKey r.pattern = .any))

/-- The rules the index offers for a subject of a given head key. -/
def indexLookup (index : List (HeadKey × List Rule)) (key : HeadKey) : List Rule :=
  match index.find? fun p => p.1 == key with
  | some (_, rs) => rs
  | none => []

end

end Quiver
