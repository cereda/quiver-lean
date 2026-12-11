/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Loader

public meta import Quiver.Syntax
public meta import Quiver.Equality
public meta import Quiver.Loader

/-!
# The parser of the language

This module mechanises the parser of the reference implementation
(`QuiverParser.kt`): the lexer, which reads the text of a program and gives
its tokens, and the parser, which reads the tokens and gives the
declarations of the program.

The parser is the parser the loader of `Quiver.Loader` expects: it is a
function of the text of a program to the list of its declarations, and it is
the parameter `Parser` of the loader.  The module gives it as `parseSource`,
and the examples of `Quiver.ParserExamples` run it on the programs of the
reference implementation.

## The grammar

The grammar is the one of the language reference, and it is the one of the
reference implementation:

* a program is a list of declarations: a header (`@fsm`), a top-level rule, a
  named strategy or an `include` directive;
* a rule is `pattern [when guard] => { clauses }`;
* a clause is `left => right`, where the right is a term, the wildcard `_`, a
  nested block, or a sweep `each pattern => { clauses }`;
* a term is an arrow over pairs, over arithmetic expressions, over primaries;
  the arithmetic operators are left-associative and the pairs are
  right-associative.

## A note on the differences

The parser of the reference implementation recovers from a malformed term by
skipping the tokens it has read; this parser recovers by skipping one token.
The difference is observable on malformed programs only: on the programs that
parse, the two parsers agree.

The parser also checks the terms whose meaning is restricted, as the reference
implementation does after the parse: the reserved word `epsilon` denotes the
internal marker in the symbol slot of a transition and a state elsewhere, and
the generator `fresh-state()` is no pattern.  A program that uses them wrongly
does not parse.
-/

namespace Quiver

@[expose] public section

/-! ## The tokens of the language -/

/--
A token of the language.

The tokens are the output of the lexer; the parser reads them.  The
constructors follow the tokens of the reference implementation
(`QuiverParser.kt`) one for one.
-/
inductive Tok where
  /-- `(` -/
  | lparen
  /-- `)` -/
  | rparen
  /-- `{` -/
  | lcurly
  /-- `}` -/
  | rcurly
  /-- `[` -/
  | lbracket
  /-- `]` -/
  | rbracket
  /-- `,` -/
  | comma
  /-- `;` -/
  | semicolon
  /-- `|` -/
  | pipe
  /-- `+` -/
  | plus
  /-- `-` -/
  | minus
  /-- `_` -/
  | underscore
  /-- `->` -/
  | arrow
  /-- `=>` -/
  | doubleArrow
  /-- `<-` -/
  | assign
  /-- An identifier. -/
  | ident (name : String)
  /-- An integer literal. -/
  | intLit (n : Int)
  /-- A string literal, without its quotes. -/
  | strLit (text : String)
  /-- `$seq` -/
  | dollarSeq
  /-- `fn` -/
  | fnKw
  /-- `when` -/
  | whenKw
  /-- `true` -/
  | trueKw
  /-- `false` -/
  | falseKw
  /-- `emit` -/
  | emitKw
  /-- `include` -/
  | includeKw
  /-- `each` -/
  | eachKw
  /-- `size` -/
  | sizeKw
  /-- `set` -/
  | setKw
  /-- `union` -/
  | unionKw
  /-- `intersection` -/
  | intersectionKw
  /-- `difference` -/
  | differenceKw
  /-- `contains` -/
  | containsKw
  /-- `$state` -/
  | stateRef
  /-- `epsilon` -/
  | epsilonKw
  /-- `transitions-from` -/
  | transitionsFromKw
  /-- `targets-from` -/
  | targetsFromKw
  /-- `symbols-from` -/
  | symbolsFromKw
  /-- `is-empty` -/
  | isEmptyKw
  /-- `clone-automaton` -/
  | cloneAutomatonKw
  /-- `fresh-state` -/
  | freshStateKw
  deriving DecidableEq, BEq, Repr

/-! ## The lexer -/

/-- The characters an identifier may begin with. -/
def identStart (c : Char) : Bool :=
  c.isAlpha || c == '$' || c == '@' || c == '.' || c == '/' || c == '%'

/-- The characters an identifier may continue with. -/
def identCont (c : Char) : Bool :=
  c.isAlphanum || c == '$' || c == '.' || c == '_' || c == '/'

/-- The token of a keyword, when the word is one. -/
def keywordOf : String → Option Tok
  | "$seq" => some .dollarSeq
  | "fn" => some .fnKw
  | "when" => some .whenKw
  | "true" => some .trueKw
  | "false" => some .falseKw
  | "emit" => some .emitKw
  | "include" => some .includeKw
  | "each" => some .eachKw
  | "size" => some .sizeKw
  | "set" => some .setKw
  | "union" => some .unionKw
  | "intersection" => some .intersectionKw
  | "difference" => some .differenceKw
  | "contains" => some .containsKw
  | "$state" => some .stateRef
  | "epsilon" => some .epsilonKw
  | _ => none

/-- True when the list of characters begins with the given prefix. -/
def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => a == b && startsWithChars as bs

/--
The keywords that hold a hyphen, and the token each one introduces.

The hyphen is not a character an identifier may contain, so these words would
otherwise be read as two identifiers; they are matched before the identifier
is read, as the reference implementation does.
-/
def hyphenatedKeywords : List (List Char × Tok) :=
  [ (['t', 'r', 'a', 'n', 's', 'i', 't', 'i', 'o', 'n', 's', '-', 'f', 'r', 'o', 'm'],
      .transitionsFromKw)
  , (['t', 'a', 'r', 'g', 'e', 't', 's', '-', 'f', 'r', 'o', 'm'], .targetsFromKw)
  , (['s', 'y', 'm', 'b', 'o', 'l', 's', '-', 'f', 'r', 'o', 'm'], .symbolsFromKw)
  , (['i', 's', '-', 'e', 'm', 'p', 't', 'y'], .isEmptyKw)
  , (['c', 'l', 'o', 'n', 'e', '-', 'a', 'u', 't', 'o', 'm', 'a', 't', 'o', 'n'], .cloneAutomatonKw)
  , (['f', 'r', 'e', 's', 'h', '-', 's', 't', 'a', 't', 'e'], .freshStateKw) ]

/--
The token of a hyphenated keyword that begins the given characters, and the
characters that follow it.
-/
def hyphenatedPrefix : List Char → Option (Tok × List Char)
  | cs =>
      match hyphenatedKeywords.find? (fun p => startsWithChars cs p.1) with
      | some (chars, tok) => some (tok, cs.drop chars.length)
      | none => none

/-- The escape of a character of a string literal. -/
def escapedChar : Char → Char
  | 'n' => '\n'
  | 't' => '\t'
  | '"' => '"'
  | '\\' => '\\'
  | c => c

/--
Reads a string literal, the opening quote having been read.

The literal ends at the closing quote; the escapes `\n`, `\t`, `\"` and `\\`
are the ones of the language, and the backslash of any other escape is
dropped.  A literal that is never closed is an error.
-/
def lexString : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: cs, acc => some (String.ofList acc.reverse, cs)
  | '\\' :: c :: cs, acc => lexString cs (escapedChar c :: acc)
  | c :: cs, acc => lexString cs (c :: acc)

/-- The value of the digits of a number, the first one being the most
significant. -/
def digitsToNat : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => digitsToNat cs (acc * 10 + (c.toNat - '0'.toNat))

/--
The token of an identifier, and the characters that follow it.

The token is the keyword the word denotes, when it is one, and the identifier
itself otherwise.
-/
def lexIdentifier : List Char → Option (Tok × List Char)
  | cs =>
      match hyphenatedPrefix cs with
      | some r => some r
      | none =>
          let (more, rest) := cs.drop 1 |>.span identCont
          let text := String.ofList (cs.take 1 ++ more)
          match keywordOf text with
          | some tok => some (tok, rest)
          | none => some (.ident text, rest)

/-!
The lexer of the language: it reads the characters of a program and gives its
tokens.

The comments, which begin at `#` and end at the end of the line, are skipped;
the reference implementation reads them as tokens and skips them in the
parser, which is the same thing.

The lexer carries a fuel, one unit per character, because the scan of a
string or of an identifier reads several characters at once.
-/

mutual

/-- The lexer of the language: it reads the characters of a program and gives
its tokens. -/
def lexAux : Nat → List Char → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | fuel + 1, '#' :: cs, acc => lexComment fuel cs acc
  | fuel + 1, '"' :: cs, acc =>
      match lexString cs [] with
      | none => none
      | some (text, rest) => lexAux fuel rest (.strLit text :: acc)
  | fuel + 1, '<' :: '-' :: cs, acc => lexAux fuel cs (.assign :: acc)
  | _ + 1, '<' :: _, _ => none
  | fuel + 1, '-' :: '>' :: cs, acc => lexAux fuel cs (.arrow :: acc)
  | _ + 1, '-' :: '<' :: _, _ => none
  | fuel + 1, '-' :: cs, acc => lexAux fuel cs (.minus :: acc)
  | fuel + 1, '=' :: '>' :: cs, acc => lexAux fuel cs (.doubleArrow :: acc)
  | _ + 1, '=' :: _, _ => none
  | _ + 1, '>' :: _, _ => none
  | fuel + 1, '(' :: cs, acc => lexAux fuel cs (.lparen :: acc)
  | fuel + 1, ')' :: cs, acc => lexAux fuel cs (.rparen :: acc)
  | fuel + 1, '{' :: cs, acc => lexAux fuel cs (.lcurly :: acc)
  | fuel + 1, '}' :: cs, acc => lexAux fuel cs (.rcurly :: acc)
  | fuel + 1, '[' :: cs, acc => lexAux fuel cs (.lbracket :: acc)
  | fuel + 1, ']' :: cs, acc => lexAux fuel cs (.rbracket :: acc)
  | fuel + 1, ',' :: cs, acc => lexAux fuel cs (.comma :: acc)
  | fuel + 1, ';' :: cs, acc => lexAux fuel cs (.semicolon :: acc)
  | fuel + 1, '|' :: cs, acc => lexAux fuel cs (.pipe :: acc)
  | fuel + 1, '+' :: cs, acc => lexAux fuel cs (.plus :: acc)
  | fuel + 1, '_' :: cs, acc => lexAux fuel cs (.underscore :: acc)
  | fuel + 1, c :: cs, acc =>
      if c.isWhitespace then
        lexAux fuel cs acc
      else if c.isDigit then
        let (digits, rest) := cs.span Char.isDigit
        let n := digitsToNat (c :: digits) 0
        lexAux fuel rest (.intLit (Int.ofNat n) :: acc)
      else if identStart c then
        match lexIdentifier (c :: cs) with
        | none => none
        | some (tok, rest) => lexAux fuel rest (tok :: acc)
      else none

/-- The comment that begins at `#`, which ends at the end of the line. -/
def lexComment : Nat → List Char → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | fuel + 1, '\n' :: cs, acc => lexAux fuel cs acc
  | fuel + 1, _ :: cs, acc => lexComment fuel cs acc

end

/-- The tokens of the text of a program, in source order. -/
def lex (source : String) : Option (List Tok) :=
  let cs := source.toList
  lexAux (cs.length + 1) cs []

/-! ## The parser -/

/--
A parser over the tokens of a program.

A parser reads the tokens it needs and gives the value it parses together with
the tokens it has not read yet; it fails when the tokens do not have the shape
it expects.
-/
abbrev P (α : Type) := List Tok → Option (α × List Tok)

namespace P

/-- The parser that always succeeds with the given value. -/
def pure {α : Type} (x : α) : P α := fun _ => some (x, [])

/-- The parser that always fails. -/
def fail {α : Type} : P α := fun _ => none

/-- The parser that reads one token. -/
def next : P Tok := fun ts =>
  match ts with
  | [] => none
  | t :: rest => some (t, rest)

/-- The parser that reads one token and checks that it is the expected one. -/
def expect (t : Tok) : P Tok := fun ts =>
  match ts with
  | [] => none
  | x :: rest => if x == t then some (x, rest) else none

/-- The parser that reads one identifier. -/
def expectIdent : P String := fun ts =>
  match ts with
  | .ident name :: rest => some (name, rest)
  | _ => none

/-- The parser that reads one string literal. -/
def expectString : P String := fun ts =>
  match ts with
  | .strLit text :: rest => some (text, rest)
  | _ => none

/-- The parser that reads one token when it satisfies the predicate. -/
def satisfy (p : Tok → Bool) : P Tok := fun ts =>
  match ts with
  | [] => none
  | x :: rest => if p x then some (x, rest) else none

/-- The parser that succeeds when the next token satisfies the predicate,
without reading it. -/
def peek (p : Tok → Bool) : P Unit := fun ts =>
  match ts with
  | [] => none
  | x :: _ => if p x then some ((), ts) else none

/-- The composition of two parsers. -/
def bind {α β : Type} (p : P α) (k : α → P β) : P β := fun ts =>
  match p ts with
  | none => none
  | some r => k r.1 r.2

/-- The parser that runs the first parser and then the second one. -/
def andThen {α β : Type} (p : P α) (q : P β) : P β := p.bind fun _ => q

end P

/--
A loop of the parser.

The loop reads the tokens with the step, until the stop test holds; the fuel
bounds the number of steps, and the accumulator is the state the step threads.
The fuel is one unit more than the number of tokens, and every step reads at
least one token, so the loop never runs out of fuel.
-/
def loopAux {σ : Type} : Nat → (List Tok → Bool) → (σ → List Tok → Option (σ × List Tok)) → σ →
    List Tok → Option (σ × List Tok)
  | fuel, stop, step, σ, ts =>
      if stop ts then
        some (σ, ts)
      else
        match fuel with
        | 0 => none
        | fuel + 1 =>
            match step σ ts with
            | none => none
            | some r => loopAux fuel stop step r.1 r.2

/-- The loop of the parser, with the fuel the number of tokens gives. -/
def loop {σ : Type} (stop : List Tok → Bool) (step : σ → List Tok → Option (σ × List Tok))
    (init : σ) (ts : List Tok) : Option (σ × List Tok) :=
  loopAux (ts.length + 1) stop step init ts

/-! ## The check of the terms -/

/--
The role a term plays in a program.

The role decides what the reserved word `epsilon` may denote there, and the
roles follow the reference implementation.
-/
inductive Role where
  /-- The state name of a transition. -/
  | state
  /-- The symbol of a transition: the slot where the internal marker lives. -/
  | symbol
  /-- The value of a transition. -/
  | value
  /-- The key of a transition: the pair `(state, symbol)`. -/
  | key
  /-- The target of a transition: the pair `(state, value)`. -/
  | target
  /-- A pattern: the shape of a rule or of a clause. -/
  | pattern
  /-- Any other term. -/
  | term
  deriving DecidableEq, BEq, Repr

/-- The role the children of a term inherit from the role of the term. -/
def childRole : Role → Role
  | .value => .value
  | _ => .term

/-- True when the term is a pair. -/
def isPair : Expr → Bool
  | .pair _ _ => true
  | _ => false

/-!
The check of the terms of a program.

The functions are mutually recursive: the check of a term walks the terms it
holds, and the check of the clauses walks the clauses they hold.  In each
mutual block the term comes first, so that the recursion is structural.
-/

mutual

/-- Checks a pair of terms, with the roles their slots play. -/
def checkPair : Expr → Role → Role → Bool → Option Expr
  | .pair left right, rl, rr, inPattern =>
      match checkExpr left rl inPattern, checkExpr right rr inPattern with
      | some l, some r => some (.pair l r)
      | _, _ => none
  | _, _, _, _ => none

/-- Checks the terms of a sequence, with the role they inherit. -/
def checkSeq : List Expr → Role → Bool → Option (List Expr)
  | [], _role, _inPattern => some []
  | e :: es, role, inPattern =>
      match checkExpr e (childRole role) inPattern, checkSeq es role inPattern with
      | some e', some es' => some (e' :: es')
      | _, _ => none

/--
Checks a term of a program, and normalises the reserved word.

The reserved word `epsilon` denotes the internal marker in the symbol slot of
a transition, a state in the state slot, and it is an error everywhere else.
The generator `fresh-state()` mints a state, and it is an error in a pattern.
The check fails when a term uses one of them wrongly.
-/
def checkExpr : Expr → Role → Bool → Option Expr
  | .epsilon, role, _inPattern =>
      match role with
      | .state => some (.sym Label.internalName)
      | .symbol => some .epsilon
      | _ => none
  | .freshState, role, inPattern =>
      if role == .pattern || inPattern then none else some .freshState
  | .pair left right, role, inPattern =>
      match role with
      | .key => checkPair (.pair left right) .state .symbol inPattern
      | .target => checkPair (.pair left right) .state .value inPattern
      | .value => checkPair (.pair left right) .value .value false
      | .pattern =>
          if isPair left && isPair right then
            checkPair (.pair left right) .key .target true
          else
            checkPair (.pair left right) .state .symbol true
      | _ =>
          if isPair left && isPair right then
            checkPair (.pair left right) .key .target inPattern
          else
            checkPair (.pair left right) (childRole role) (childRole role) inPattern
  | .arrow left right, _role, inPattern =>
      match checkExpr left .key inPattern, checkExpr right .target inPattern with
      | some l, some r => some (.arrow l r)
      | _, _ => none
  | .bind name e, role, inPattern =>
      match checkExpr e role inPattern with
      | some e' => some (.bind name e')
      | none => none
  | .seq items, role, inPattern =>
      match checkSeq items role inPattern with
      | some items' => some (.seq items')
      | none => none
  | .plus left right, role, _inPattern =>
      match checkExpr left (childRole role) false, checkExpr right (childRole role) false with
      | some l, some r => some (.plus l r)
      | _, _ => none
  | .minus left right, role, _inPattern =>
      match checkExpr left (childRole role) false, checkExpr right (childRole role) false with
      | some l, some r => some (.minus l r)
      | _, _ => none
  | .app f a, role, _inPattern =>
      match checkExpr f (childRole role) false, checkExpr a (childRole role) false with
      | some f', some a' => some (.app f' a')
      | _, _ => none
  | .emit e, role, _inPattern =>
      match checkExpr e (childRole role) false with
      | some e' => some (.emit e')
      | none => none
  | .lam params body, _role, _inPattern =>
      match checkExpr body .value false with
      | some body' => some (.lam params body')
      | none => none
  | e, _role, _inPattern => some e

end

mutual

/-- Checks the right-hand side of a clause. -/
def checkClauseRight : ClauseRight → Option ClauseRight
  | .rhs e =>
      match checkExpr e .term false with
      | some e' => some (.rhs e')
      | none => none
  | .wildcard => some .wildcard
  | .block cs =>
      match checkClauses cs with
      | some cs' => some (.block cs')
      | none => none
  | .sweep cs =>
      match checkClauses cs with
      | some cs' => some (.sweep cs')
      | none => none

/-- Checks the clauses of a rule. -/
def checkClauses : List Clause → Option (List Clause)
  | [] => some []
  | c :: cs =>
      match c with
      | .mk left right =>
          match checkExpr left .pattern true, checkClauseRight right with
          | some left', some right' =>
              match checkClauses cs with
              | some cs' => some (.mk left' right' :: cs')
              | none => none
          | _, _ => none

end

/-- Checks the guard of a rule. -/
def checkGuard : Option Expr → Option (Option Expr)
  | none => some none
  | some e =>
      match checkExpr e .term false with
      | some e' => some (some e')
      | none => none

/-- Checks the terms of a rule. -/
def checkRule : Rule → Option Rule
  | r =>
      match checkExpr r.pattern .pattern true with
      | none => none
      | some pattern =>
          match checkGuard r.guard with
          | none => none
          | some guard =>
              match checkClauses r.clauses with
              | none => none
              | some clauses => some (Rule.mk pattern guard clauses)

/-- Checks the rules of a strategy. -/
def checkRules : List Rule → Option (List Rule)
  | [] => some []
  | r :: rs =>
      match checkRule r, checkRules rs with
      | some r', some rs' => some (r' :: rs')
      | _, _ => none

/-! ## The terms -/

/-
The parser of the terms is mutually recursive: the term of a group is a term,
and the term of a call is a term.  The mutual block carries a fuel, one unit
per level of the grammar, so that the recursion is structural; the fuel the
parser gives to a term is ten units per token, which is more than the
nesting of the terms of any program needs.
-/

/-- The parameters of a function abstraction, up to the `=>`. -/
def parseFnParams : List Tok → List String → Option (List String × List Tok)
  | [], _acc => none
  | .doubleArrow :: ts, acc => some (acc.reverse, .doubleArrow :: ts)
  | .ident name :: .comma :: ts, acc => parseFnParams ts (name :: acc)
  | .ident name :: ts, acc => parseFnParams ts (name :: acc)
  | _, _ => none

/-- The fuel the parser gives to the terms of a program. -/
def exprFuel (ts : List Tok) : Nat := 10 * (ts.length + 1)

mutual

/-- A term of the language: an arrow over pairs, over arithmetic expressions,
over primaries. -/
def parseExpr : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts => parseArrow fuel ts

/-- An arrow of the language: `left -> right`, where both sides are pairs. -/
def parseArrow : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match parsePair fuel ts with
      | none => none
      | some r =>
          match r.2 with
          | .arrow :: rest =>
              match parsePair fuel rest with
              | none => none
              | some r2 => some (.arrow r.1 r2.1, r2.2)
          | _ => some (r.1, r.2)

/-- A pair of the language: `left, right`, where the right is a pair as well. -/
def parsePair : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match parseArith fuel ts with
      | none => none
      | some r =>
          match r.2 with
          | .comma :: rest =>
              match parsePair fuel rest with
              | none => none
              | some r2 => some (.pair r.1 r2.1, r2.2)
          | _ => some (r.1, r.2)

/-- An arithmetic expression: an operand and the operators over it,
left-associatively. -/
def parseArith : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match parseOperand fuel ts with
      | none => none
      | some r => parseArithStep fuel r.1 r.2

/-- The rest of an arithmetic expression. -/
def parseArithStep : Nat → Expr → List Tok → Option (Expr × List Tok)
  | 0, _, _ => none
  | fuel + 1, term, ts =>
      match ts with
      | .plus :: rest =>
          match parseOperand fuel rest with
          | none => none
          | some r => parseArithStep fuel (.plus term r.1) r.2
      | .minus :: rest =>
          match parseOperand fuel rest with
          | none => none
          | some r => parseArithStep fuel (.minus term r.1) r.2
      | _ => some (term, ts)

/-- An operand of an arithmetic expression: a primary, or the application of a
named function to an argument. -/
def parseOperand : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match parsePrimary fuel ts with
      | none => none
      | some r =>
          match r.1, r.2 with
          | .sym name, .lparen :: rest =>
              match parseExpr fuel rest with
              | none => none
              | some r2 =>
                  match P.expect .rparen r2.2 with
                  | none => none
                  | some r3 => some (.app (.sym name) r2.1, r3.2)
          | _, _ => some (r.1, r.2)

/-- A primitive with one argument: `kw ( argument )`. -/
def parseCall1 (mk : Expr → Expr) : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match P.expect .lparen ts with
      | none => none
      | some r1 =>
          match parseExpr fuel r1.2 with
          | none => none
          | some r2 =>
              match P.expect .rparen r2.2 with
              | none => none
              | some r3 => some (mk r2.1, r3.2)

/-- A primitive with two arguments: `kw ( left , right )`, where the arguments
are arithmetic expressions. -/
def parseCall2 (mk : Expr → Expr → Expr) : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match P.expect .lparen ts with
      | none => none
      | some r1 =>
          match parseArith fuel r1.2 with
          | none => none
          | some r2 =>
              match P.expect .comma r2.2 with
              | none => none
              | some r3 =>
                  match parseArith fuel r3.2 with
                  | none => none
                  | some r4 =>
                      match P.expect .rparen r4.2 with
                      | none => none
                      | some r5 => some (mk r2.1 r4.1, r5.2)

/-- A primitive without arguments: `kw ( )`. -/
def parseCall0 (e : Expr) : Nat → P Expr
  | 0, _ => none
  | _ + 1, ts =>
      match P.expect .lparen ts with
      | none => none
      | some r1 =>
          match P.expect .rparen r1.2 with
          | none => none
          | some r2 => some (e, r2.2)

/-- A function abstraction: `fn p1, p2 => body`. -/
def parseFn : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match parseFnParams ts [] with
      | none => none
      | some r1 =>
          match P.expect .doubleArrow r1.2 with
          | none => none
          | some r2 =>
              match parseExpr fuel r2.2 with
              | none => none
              | some r3 => some (.lam r1.1 r3.1, r3.2)

/-- The items of a sequence literal, up to the closing bracket. -/
def parseSeqItems : Nat → P (List Expr)
  | 0, _ => none
  | fuel + 1, ts =>
      loop (fun ts => match ts with | .rbracket :: _ => true | _ => false)
        (fun acc ts => match parseSeqItem fuel ts with
          | none => none
          | some r => some (acc ++ [r.1], r.2)) [] ts

/-- One item of a sequence literal, and the separator that follows it. -/
def parseSeqItem : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match parsePrimary fuel ts with
      | none => none
      | some r =>
          match r.2 with
          | .comma :: rest => some (r.1, rest)
          | .rbracket :: _ => some (r.1, r.2)
          | _ => none

/-- The sequence literal `$seq [ ... ]`, with its special form `|$seq|`. -/
def parseDollarSeq : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match P.expect .lbracket ts with
      | none => none
      | some r1 =>
          match r1.2 with
          | .pipe :: rest =>
              match P.expect .dollarSeq rest with
              | none => none
              | some r2 =>
                  match P.expect .pipe r2.2 with
                  | none => none
                  | some r3 =>
                      match P.expect .rbracket r3.2 with
                      | none => none
                      | some r4 => some (.sym "|$seq|", r4.2)
          | _ =>
              match parseSeqItems fuel r1.2 with
              | none => none
              | some r2 =>
                  match P.expect .rbracket r2.2 with
                  | none => none
                  | some r3 => some (.seq r2.1, r3.2)

/-- A primary of the language: a literal, a call, a group, a binding, or a
keyword. -/
def parsePrimary : Nat → P Expr
  | 0, _ => none
  | fuel + 1, ts =>
      match ts with
      | [] => none
      | t :: rest =>
          match t with
          | .fnKw => parseFn fuel rest
          | .stateRef => some (.stateRef, rest)
          | .transitionsFromKw => parseCall1 .transitionsFrom fuel rest
          | .targetsFromKw => parseCall1 .targetsFrom fuel rest
          | .symbolsFromKw => parseCall1 .symbolsFrom fuel rest
          | .isEmptyKw => parseCall1 .isEmpty fuel rest
          | .sizeKw => parseCall1 .size fuel rest
          | .setKw => parseCall1 .setOf fuel rest
          | .unionKw => parseCall2 .union fuel rest
          | .intersectionKw => parseCall2 .intersection fuel rest
          | .differenceKw => parseCall2 .difference fuel rest
          | .containsKw => parseCall2 .contains fuel rest
          | .cloneAutomatonKw => parseCall0 .cloneAutomaton fuel rest
          | .freshStateKw => parseCall0 .freshState fuel rest
          | .epsilonKw => some (.epsilon, rest)
          | .strLit text => some (.sym text, rest)
          | .emitKw => parseCall1 .emit fuel rest
          | .lparen =>
              match parseExpr fuel rest with
              | none => none
              | some r =>
                  match P.expect .rparen r.2 with
                  | none => none
                  | some r2 => some (r.1, r2.2)
          | .lbracket =>
              match parseSeqItems fuel rest with
              | none => none
              | some r =>
                  match P.expect .rbracket r.2 with
                  | none => none
                  | some r2 => some (.seq r.1, r2.2)
          | .underscore => some (.wildcard, rest)
          | .dollarSeq => parseDollarSeq fuel rest
          | .plus =>
              match parseOperand fuel rest with
              | none => none
              | some r => some (.plus (.int 0) r.1, r.2)
          | .minus =>
              match parseOperand fuel rest with
              | none => none
              | some r => some (.minus (.int 0) r.1, r.2)
          | .intLit n => some (.int n, rest)
          | .trueKw => some (.bool true, rest)
          | .falseKw => some (.bool false, rest)
          | .ident name => parseIdent fuel name rest
          | _ => none

/-- An identifier: a symbol, or a binding `name <- term`. -/
def parseIdent : Nat → String → P Expr
  | 0, _, _ => none
  | fuel + 1, name, ts =>
      match ts with
      | .assign :: rest =>
          match parseExpr fuel rest with
          | none => none
          | some r => some (.bind name r.1, r.2)
      | _ => some (.sym name, ts)

end

/-! ## The clauses and the rules -/

/-- The separator that may follow a clause, a rule or a key of the header. -/
def skipSeparator : List Tok → Option (List Tok)
  | .semicolon :: rest => some rest
  | .comma :: rest => some rest
  | rest => some rest

/-
The parser of the clauses is mutually recursive: the right-hand side of a
clause may be a block of clauses, and the block of a sweep holds clauses as
well.  The mutual block carries a fuel, as the parser of the terms does.
-/

mutual

/-- The right-hand side of a clause: a term, the wildcard, or a nested block. -/
def parseClauseRight : Nat → P ClauseRight
  | 0, _ => none
  | fuel + 1, ts =>
      match ts with
      | .underscore :: rest => some (.wildcard, rest)
      | .lcurly :: rest =>
          match parseClauses fuel rest with
          | none => none
          | some r => some (.block r.1, r.2)
      | _ =>
          match parseExpr (exprFuel ts) ts with
          | none => none
          | some r => some (.rhs r.1, r.2)

/-- One clause of a rule, and the separator that follows it. -/
def parseClauseStep : Nat → P (Option Clause)
  | 0, _ => none
  | fuel + 1, ts =>
      match ts with
      | .eachKw :: rest =>
          match parseExpr (exprFuel rest) rest with
          | none => none
          | some r1 =>
              match P.expect .doubleArrow r1.2 with
              | none => none
              | some r2 =>
                  match P.expect .lcurly r2.2 with
                  | none => none
                  | some r3 =>
                      match parseClauses fuel r3.2 with
                      | none => none
                      | some r4 =>
                          match skipSeparator r4.2 with
                          | none => none
                          | some rest => some (some (.mk r1.1 (.sweep r4.1)), rest)
      | [] => none
      | _ =>
          match parseExpr (exprFuel ts) ts with
          | none =>
              -- The term does not parse: the parser skips one token and goes on.
              match ts with
              | [] => none
              | _ :: rest => some (none, rest)
          | some r1 =>
              match r1.2 with
              | .doubleArrow :: rest =>
                  match parseClauseRight fuel rest with
                  | none => none
                  | some r2 =>
                      match skipSeparator r2.2 with
                      | none => none
                      | some rest => some (some (.mk r1.1 r2.1), rest)
              | _ =>
                  match skipSeparator r1.2 with
                  | none => none
                  | some rest => some (none, rest)

/-- The clauses of a rule, up to and including the closing brace. -/
def parseClauses : Nat → P (List Clause)
  | 0, _ => none
  | fuel + 1, ts =>
      match loop (fun ts => match ts with | .rcurly :: _ => true | _ => false)
          (fun acc ts => match parseClauseStep fuel ts with
            | none => none
            | some r =>
                match r.1 with
                | none => some (acc, r.2)
                | some c => some (acc ++ [c], r.2)) [] ts with
      | none => none
      | some r =>
          match P.expect .rcurly r.2 with
          | none => none
          | some r2 => some (r.1, r2.2)

end

/-- A rule of a program: `pattern [when guard] => { clauses }`. -/
def parseRule : P Rule := fun ts =>
  match parseExpr (exprFuel ts) ts with
  | none => none
  | some r1 =>
      let guard :=
        match r1.2 with
        | .whenKw :: rest =>
            match parseExpr (exprFuel rest) rest with
            | none => none
            | some g => some (some g.1, g.2)
        | _ => some (none, r1.2)
      match guard with
      | none => none
      | some (g, rest) =>
          match P.expect .doubleArrow rest with
          | none => none
          | some r2 =>
              match P.expect .lcurly r2.2 with
              | none => none
              | some r3 =>
                  match parseClauses (exprFuel r3.2) r3.2 with
                  | none => none
                  | some r4 =>
                      match checkRule (Rule.mk r1.1 g r4.1) with
                      | none => none
                      | some rule => some (rule, r4.2)

/-! ## The header of a program -/

/-- The fields of a header, as the parser reads them. -/
structure FsmFields where
  /-- The initial state. -/
  start : Option String
  /-- The accepting states. -/
  accepting : List String
  /-- The label of the strategy the run consults. -/
  strategyLabel : Option String
  /-- The input the program declares. -/
  input : Option (List String)
  /-- The entries of the mapping, as the arrows they are written. -/
  mapping : List Expr

/-- The fields of a header, before any key is read. -/
def emptyFsmFields : FsmFields :=
  FsmFields.mk none [] none none []

/-- The name of a state or of a strategy: an identifier, or the reserved word
`epsilon`, which names a state. -/
def parseAtomName : P String := fun ts =>
  match ts with
  | .ident name :: rest => some (name, rest)
  | .epsilonKw :: rest => some (Label.internalName, rest)
  | _ => none

/-- One accepting state, and the separator that follows it. -/
def parseAcceptingItem : P String := fun ts =>
  match parseAtomName ts with
  | none => none
  | some r =>
      match r.2 with
      | .comma :: rest => some (r.1, rest)
      | .rbracket :: _ => some (r.1, r.2)
      | _ => none

/-- The accepting states of the header, in the `$seq [ ... ]` form. -/
def parseAcceptingSeq : P (List String) := fun ts =>
  match P.expect .lbracket ts with
  | none => none
  | some r1 =>
      match loop (fun ts => match ts with | .rbracket :: _ => true | _ => false)
          (fun acc ts => match parseAcceptingItem ts with
            | none => none
            | some r => some (acc ++ [r.1], r.2)) [] r1.2 with
      | none => none
      | some r2 =>
          match P.expect .rbracket r2.2 with
          | none => none
          | some r3 => some (r2.1, r3.2)

/-- The accepting states of the header, in the `( ... )` form. -/
def parseAcceptingParen : P (List String) := fun ts =>
  match P.expect .lparen ts with
  | none => none
  | some r1 =>
      match loop (fun ts => match ts with | .rparen :: _ => true | _ => false)
          (fun acc ts => match parseAcceptingItem ts with
            | none => none
            | some r => some (acc ++ [r.1], r.2)) [] r1.2 with
      | none => none
      | some r2 =>
          match P.expect .rparen r2.2 with
          | none => none
          | some r3 => some (r2.1, r3.2)

/-- The accepting states of the header, in either form. -/
def parseAccepting : P (List String) := fun ts =>
  match ts with
  | .dollarSeq :: rest => parseAcceptingSeq rest
  | _ => parseAcceptingParen ts

/-- One symbol of the declared input, and the separator that follows it. -/
def parseInputItem : P String := fun ts =>
  match ts with
  | .ident name :: rest =>
      match rest with
      | .comma :: rest' => some (name, rest')
      | _ => some (name, rest)
  | .strLit text :: rest =>
      match rest with
      | .comma :: rest' => some (text, rest')
      | _ => some (text, rest)
  | _ => none

/-- The input the header declares, in the `$seq [ ... ]` form. -/
def parseInput : P (List String) := fun ts =>
  let rest :=
    match ts with
    | .dollarSeq :: rest => rest
    | _ => ts
  match P.expect .lbracket rest with
  | none => none
  | some r1 =>
      match loop (fun ts => match ts with | .rbracket :: _ => true | _ => false)
          (fun acc ts => match parseInputItem ts with
            | none => none
            | some r => some (acc ++ [r.1], r.2)) [] r1.2 with
      | none => none
      | some r2 =>
          match P.expect .rbracket r2.2 with
          | none => none
          | some r3 => some (r2.1, r3.2)

/-- The entries of the mapping of the header, as the arrows they are written. -/
def parseMapping : P (List Expr) := fun ts =>
  match P.expect .lcurly ts with
  | none => none
  | some r1 =>
      match loop (fun ts => match ts with | .rcurly :: _ => true | _ => false)
          (fun acc ts => match parseArrow (exprFuel ts) ts with
            | none => none
            | some r => some (acc ++ [r.1], r.2)) [] r1.2 with
      | none => none
      | some r2 =>
          match P.expect .rcurly r2.2 with
          | none => none
          | some r3 => some (r2.1, r3.2)

/--
The entry of a mapping that an arrow denotes, when the arrow has the shape
`(state, symbol) -> (state, value)`.
-/
def mappingEntryOf : Expr → Option MappingEntry
  | .arrow (.pair (.sym source) label) (.pair (.sym target) value) =>
      match label with
      | .epsilon => some (MappingEntry.mk source .internal target value)
      | .sym name => some (MappingEntry.mk source (.symbol name) target value)
      | _ => none
  | _ => none

/-- One key of the header of a program. -/
def parseFsmKey (fields : FsmFields) : P FsmFields := fun ts =>
  match ts with
  | .ident key :: rest =>
      match key with
      | "start" =>
          match P.expect .doubleArrow rest with
          | none => none
          | some r =>
              match parseAtomName r.2 with
              | none => none
              | some r2 =>
                  some (FsmFields.mk (some r2.1) fields.accepting fields.strategyLabel fields.input
                    fields.mapping, r2.2)
      | "accepting" =>
          match P.expect .doubleArrow rest with
          | none => none
          | some r =>
              match parseAccepting r.2 with
              | none => none
              | some r2 =>
                  some (FsmFields.mk fields.start r2.1 fields.strategyLabel fields.input fields.mapping,
                    r2.2)
      | "mapping" =>
          match P.expect .doubleArrow rest with
          | none => none
          | some r =>
              match parseMapping r.2 with
              | none => none
              | some r2 =>
                  some (FsmFields.mk fields.start fields.accepting fields.strategyLabel fields.input
                    (fields.mapping ++ r2.1), r2.2)
      | "strategy" =>
          match P.expect .doubleArrow rest with
          | none => none
          | some r =>
              match parseAtomName r.2 with
              | none => none
              | some r2 =>
                  some (FsmFields.mk fields.start fields.accepting (some r2.1) fields.input
                    fields.mapping, r2.2)
      | "input" =>
          match P.expect .doubleArrow rest with
          | none => none
          | some r =>
              match parseInput r.2 with
              | none => none
              | some r2 =>
                  some (FsmFields.mk fields.start fields.accepting fields.strategyLabel (some r2.1)
                    fields.mapping, r2.2)
      | _ => none
  | _ => none

/-- The entries of the mapping of the header, checked and read. -/
def mappingEntries : List Expr → Option (List MappingEntry)
  | [] => some []
  | e :: es =>
      match checkExpr e .term false with
      | none => none
      | some e' =>
          match mappingEntryOf e' with
          | none => none
          | some entry =>
              match mappingEntries es with
              | none => none
              | some entries => some (entry :: entries)

/-- The keys of the header of a program, up to the closing brace. -/
def parseFsmKeys : P FsmFields := fun ts =>
  loop (fun ts => match ts with | .rcurly :: _ => true | _ => false)
    (fun fields ts => parseFsmKey fields ts) emptyFsmFields ts

/-- The header of a program: the tokens that follow `@fsm`. -/
def parseFsm : P FsmHeader := fun ts =>
  match P.expect .doubleArrow ts with
  | none => none
  | some r1 =>
      match P.expect .lcurly r1.2 with
      | none => none
      | some r2 =>
          match parseFsmKeys r2.2 with
          | none => none
          | some r3 =>
              match P.expect .rcurly r3.2 with
              | none => none
              | some r4 =>
                  match r3.1.start with
                  | none => none
                  | some start =>
                      match mappingEntries r3.1.mapping with
                      | none => none
                      | some entries =>
                          some (FsmHeader.mk start r3.1.accepting r3.1.strategyLabel r3.1.input
                            entries, r4.2)

/-! ## The declarations of a program -/

/-- The kind of a strategy, when the word denotes one. -/
def strategyKindOf : String → Option StrategyKind
  | "first" => some .first
  | "all" => some .all
  | "repeat" => some .repeat
  | _ => none

/-- The iteration cap of a strategy: the `max` clause, when it is there. -/
def parseMaxIterations : P Nat := fun ts =>
  match ts with
  | .ident "max" :: rest =>
      match rest with
      | .intLit n :: rest' =>
          if n < 0 then none else some (n.toNat, rest')
      | _ => none
  | _ => some (defaultMaxIterations, ts)

/-- A rule of a strategy, and the separator that follows it. -/
def parseRuleStep : P Rule := fun ts =>
  match parseRule ts with
  | none => none
  | some r =>
      match skipSeparator r.2 with
      | none => none
      | some rest => some (r.1, rest)

/-- The rules of a strategy, up to the closing brace. -/
def parseRules : P (List Rule) := fun ts =>
  match loop (fun ts => match ts with | .rcurly :: _ => true | _ => false)
      (fun acc ts => match parseRuleStep ts with
        | none => none
        | some r => some (acc ++ [r.1], r.2)) [] ts with
  | none => none
  | some r =>
      match P.expect .rcurly r.2 with
      | none => none
      | some r2 => some (r.1, r2.2)

/-- A named strategy of a program: `strategy label kind [max n] => { rules }`. -/
def parseStrategy : P Decl := fun ts =>
  match ts with
  | .ident label :: rest =>
      match rest with
      | .ident kindName :: rest2 =>
          match strategyKindOf kindName with
          | none => none
          | some kind =>
              match parseMaxIterations rest2 with
              | none => none
              | some r1 =>
                  match P.expect .doubleArrow r1.2 with
                  | none => none
                  | some r2 =>
                      match P.expect .lcurly r2.2 with
                      | none => none
                      | some r3 =>
                          match parseRules r3.2 with
                          | none => none
                          | some r4 =>
                              match checkRules r4.1 with
                              | none => none
                              | some rules =>
                                  some (.strategy
                                      (Strategy.mk label kind r1.1 rules), r4.2)
      | _ => none
  | _ => none

/-- One declaration of a program. -/
def parseDecl : P Decl := fun ts =>
  match ts with
  | [] => none
  | t :: rest =>
      match t with
      | .ident "@fsm" =>
          match parseFsm rest with
          | none => none
          | some r => some (.fsm r.1, r.2)
      | .includeKw =>
          match P.expectString rest with
          | none => none
          | some r => some (.include r.1, r.2)
      | .ident "strategy" => parseStrategy rest
      | _ =>
          match parseRule ts with
          | none => none
          | some r => some (.rule r.1, r.2)

/-- The declarations of a program, in source order. -/
def parseDecls : P (List Decl) := fun ts =>
  loop (fun ts => match ts with | [] => true | _ => false)
    (fun acc ts => match parseDecl ts with
      | none => none
      | some r => some (acc ++ [r.1], r.2)) [] ts

/--
The parser of the language.

It is the parser the loader of `Quiver.Loader` expects: it reads the text of a
program and gives its declarations.
-/
def parseSource (source : String) : Option (List Decl) :=
  match lex source with
  | none => none
  | some ts =>
      match parseDecls ts with
      | none => none
      | some r => if r.2.isEmpty then some r.1 else none

/-- The parser of the language is the parser the loader expects. -/
theorem parseSource_isParser : (parseSource : Parser) = parseSource := rfl

/-- The header of the declarations of a program, when the program has one. -/
def headerOf (decls : Option (List Decl)) : Option FsmHeader :=
  match decls with
  | none => none
  | some ds => firstHeader ds

/-- The rules of the declarations of a program. -/
def rulesOf (decls : Option (List Decl)) : List Rule :=
  match decls with
  | none => []
  | some ds => ds.filterMap Decl.rule?

/-- The strategies of the declarations of a program. -/
def strategiesOf (decls : Option (List Decl)) : List Strategy :=
  match decls with
  | none => []
  | some ds => ds.filterMap Decl.strategy?

/-- The automaton the program builds; the default one when the program has no
header. -/
def automatonOf (decls : Option (List Decl)) : Automaton :=
  match buildAutomaton (headerOf decls) with
  | none => Automaton.mk "q0" ["q0"] [] [] 0
  | some m => m

end

end Quiver
