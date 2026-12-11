/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax

/-!
# The commands of the interactive loop, and the completion of its lines

This module mechanises the registry of the commands of the interactive loop and
the completion of the line the user is typing, and it proves the two lemmas
the paper states about them: the soundness of the completion and the prefix
property.

The completion works in four lanes, and every position of the cursor in a line
belongs to exactly one of them:

* the **command lane** offers the names of the commands;
* the **argument lane** offers the words a command accepts;
* the **file lane** offers the names of the files;
* the **input lane** offers the symbols of the loaded automaton.

A line that does not start with a colon is an input, and every position of it
belongs to the input lane.  A line that starts with a colon is a command line:
the position is in the command lane when it is still in the name of the
command, and otherwise it belongs to the lane of the argument of that command,
which is the argument lane, the file lane or the input lane.  The text before
the cursor is what decides, so a cursor at the very beginning of a line
belongs to the input lane.

The module follows the reference implementation (`QuiverCompletion.kt` and
`QuiverRepl.kt` of the Quiver distribution) closely, and every definition
carries a docstring that names the part of the paper it comes from.
-/

namespace Quiver

@[expose] public section

/-! ## Strings

The completion works on the text of a line, and the helpers below are the
string operations it needs.  The prefix of a string is the relation the
standard library defines on the characters of the strings, and the completion
uses the Boolean counterpart of it.
-/

/-- The characters of a string. -/
def charsOf (s : String) : List Char := s.toList

/-- The string of a list of characters. -/
def strOf (cs : List Char) : String := String.ofList cs

/-- The concatenation of two strings. -/
def strCat (a b : String) : String := strOf (charsOf a ++ charsOf b)

@[simp] theorem charsOf_strOf (cs : List Char) : charsOf (strOf cs) = cs :=
  String.toList_ofList

@[simp] theorem strOf_charsOf (s : String) : strOf (charsOf s) = s :=
  String.ofList_toList

@[simp] theorem charsOf_strCat (a b : String) :
    charsOf (strCat a b) = charsOf a ++ charsOf b := by
  simp only [strCat, strOf, charsOf, String.toList_ofList]

/-- Two strings with the same characters are the same string. -/
theorem charsOf_injective (a b : String) (h : charsOf a = charsOf b) : a = b := by
  rw [← strOf_charsOf a, ← strOf_charsOf b, h]

/-- The string of a list of characters, concatenated with another one. -/
theorem strOf_append (cs cs' : List Char) :
    strOf (cs ++ cs') = strCat (strOf cs) (strOf cs') := by
  apply charsOf_injective
  simp only [charsOf, strOf, strCat, String.toList_ofList]

/-- The concatenation of the empty string with a string is the string. -/
theorem strCat_nil (s : String) : strCat "" s = s := by
  have h1 : strCat "" s = strOf (charsOf "" ++ charsOf s) := rfl
  have h2 : charsOf "" = ([] : List Char) := rfl
  rw [h1, h2, List.nil_append, strOf_charsOf]

/-- True when the string `pre` is a prefix of the string `s`. -/
def stringIsPrefix (pre s : String) : Bool :=
  List.isPrefixOf (charsOf pre) (charsOf s)

/-- The relation of a prefix between two strings. -/
def IsPrefixOf (pre s : String) : Prop := charsOf pre <+: charsOf s

/-- The Boolean counterpart of the relation of a prefix. -/
theorem stringIsPrefix_iff (pre s : String) :
    stringIsPrefix pre s = true ↔ IsPrefixOf pre s := by
  simp only [stringIsPrefix, IsPrefixOf]
  exact List.isPrefixOf_iff_prefix

/--
A prefix of a string is a prefix of the string it is a prefix of, once the
same text is put in front of both.
-/
theorem isPrefixOf_prepend {pre s fixed : String} (h : IsPrefixOf pre s) :
    IsPrefixOf (strCat fixed pre) (strCat fixed s) := by
  simp only [IsPrefixOf, charsOf_strCat]
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  simp only [List.append_assoc, ht]

/-- True when the string begins with a colon. -/
def startsWithColon (s : String) : Bool :=
  match charsOf s with
  | ':' :: _ => true
  | _ => false

/-- The string without its leading colon. -/
def removeColon (s : String) : String :=
  match charsOf s with
  | ':' :: cs => strOf cs
  | _ => s

/-- The string without its leading blanks. -/
def trimLeft (s : String) : String := strOf ((charsOf s).dropWhile Char.isWhitespace)

/-- The string without its trailing blanks. -/
def trimRight (s : String) : String :=
  strOf ((charsOf s).reverse.dropWhile Char.isWhitespace).reverse

/-- The string without its leading and trailing blanks. -/
def trim (s : String) : String := trimRight (trimLeft s)

/-- The name of a command line: the text that precedes the first blank. -/
def commandNameOf (line : String) : String :=
  strOf ((charsOf line).takeWhile fun c => !c.isWhitespace)

/-- The argument of a command line: the text after the name, without blanks. -/
def commandArgumentOf (line : String) : String :=
  trim (strOf ((charsOf line).drop (charsOf (commandNameOf line)).length))

/--
The number of non-blank characters that end a reversed list of characters.
-/
def scanBackRev : List Char → Nat
  | [] => 0
  | c :: cs => if c.isWhitespace then 0 else scanBackRev cs + 1

/--
The number of non-blank characters that end a list of characters.
-/
def scanBack (cs : List Char) : Nat := scanBackRev cs.reverse

/-- The word at the cursor: the run of non-blank characters that ends at the cursor. -/
def wordAt (buffer : String) (cursor : Nat) : String :=
  let cs := charsOf buffer
  let e := min cursor cs.length
  let start := e - scanBack (cs.take e)
  strOf ((cs.drop start).take (e - start))

/-- The text before the cursor, without its leading blanks. -/
def headBefore (buffer : String) (cursor : Nat) : String :=
  trimLeft (strOf ((charsOf buffer).take (min cursor (charsOf buffer).length)))

/-! ## The commands of the interactive loop -/

/--
The completion the argument of a command accepts.

* `none` — the command takes no argument.
* `words` — the command takes one of a fixed set of words.
* `file` — the command takes the name of a file.
* `input` — the command takes an input, whose symbols are the ones of the
  automaton of the loaded program.
-/
inductive ReplArgument where
  /-- The command takes no argument. -/
  | none
  /-- The command takes one of a fixed set of words. -/
  | words (words : List String)
  /-- The command takes the name of a file. -/
  | file
  /-- The command takes an input. -/
  | input
  deriving DecidableEq, Repr

/-- The words an argument accepts. -/
def ReplArgument.acceptedWords : ReplArgument → List String
  | .none => []
  | .words ws => ws
  | .file => []
  | .input => []

/--
A command of the interactive loop.

The registry of the commands declares, for each command, the set of words its
argument accepts, and the dispatcher of the commands consults the very same
registry; the completion of the argument lane draws its candidates from the
declared set.
-/
structure ReplCommand where
  /-- The name of the command, without the leading colon. -/
  name : String
  /-- The one-line help of the command. -/
  description : String
  /-- The completion the argument of the command accepts. -/
  argument : ReplArgument
  /-- The other names the command answers to. -/
  aliases : List String := []
  deriving Repr

namespace ReplCommand

/-- The names the command answers to: its own name and its aliases. -/
def names (c : ReplCommand) : List String := c.name :: c.aliases

/-- The words the argument of the command accepts. -/
def acceptedWords (c : ReplCommand) : List String := c.argument.acceptedWords

end ReplCommand

/-- The commands of the interactive loop, in the order the help shows them. -/
def replCommands : List ReplCommand := [
  { name := "load", description := "load a Quiver source file (rules + FSM header)",
    argument := .file },
  { name := "rules", description := "list the currently loaded rules",
    argument := .none },
  { name := "strategy", description := "set rewriting strategy (first / all / repeat [max N])",
    argument := .words ["first", "all", "repeat"] },
  { name := "trace", description := "enable/disable step tracing",
    argument := .words ["on", "off"] },
  { name := "nondet", description := "enable/disable non-deterministic recognition",
    argument := .words ["on", "off"] },
  { name := "step", description := "recognize input and print trace to stderr",
    argument := .input },
  { name := "recognize", description := "recognize input (print true/false)",
    argument := .input },
  { name := "debug", description := "enter interactive step-by-step debug mode for input",
    argument := .input },
  { name := "reset", description := "clear all rules and the automaton",
    argument := .none },
  { name := "quit", description := "exit the REPL", aliases := ["exit"],
    argument := .none },
  { name := "help", description := "show this help", argument := .none }
]

/-- The command a name denotes: the first command that answers to it. -/
def findReplCommand (name : String) : Option ReplCommand :=
  replCommands.find? fun c => c.names.any fun n => n == name

/-! ## The completion -/

/-- The lane a candidate belongs to. -/
inductive CompletionLane where
  /-- The lane completes the name of a command. -/
  | command
  /-- The lane completes the argument of a command. -/
  | argument
  /-- The lane completes the name of a file. -/
  | file
  /-- The lane completes the symbols of an input. -/
  | input
  deriving DecidableEq, Repr

/-- A candidate of the completion: the text it puts in the line, and its help. -/
structure CompletionCandidate where
  /-- The text the candidate puts in the line. -/
  value : String
  /-- The one-line help of the candidate. -/
  description : Option String := none
  deriving Repr

/-- The completion of a position of a line. -/
structure Completion where
  /-- The lane the position belongs to. -/
  lane : CompletionLane
  /-- The word at the cursor, which the candidates replace. -/
  word : String
  /-- The candidates of the lane. -/
  candidates : List CompletionCandidate
  /-- The command the completion belongs to, when the line is a command line. -/
  command : Option ReplCommand := none
  deriving Repr

namespace Completion

/-- The words the command of the completion accepts. -/
def acceptedWords (c : Completion) : List String :=
  match c.command with
  | none => []
  | some cmd => cmd.acceptedWords

end Completion

/--
The candidates of the command lane: the names of the commands that begin with
the word at the cursor, written with the colon the word carries.
-/
def commandCandidates (word : String) : List CompletionCandidate :=
  replCommands.flatMap fun c =>
    ((c.names.map fun n => strCat ":" n).filter fun cn =>
      stringIsPrefix word cn && cn != word).map fun cn =>
        { value := cn, description := some c.description }

/--
The text of the argument of a command that precedes the word at the cursor.

The argument of a command is a single word, so the completion stays silent
once the word is given.
-/
def textBeforeWord (text word : String) : List Char :=
  (charsOf text).take ((charsOf text).length - (charsOf word).length)

/--
The candidates of the argument lane: the words the command accepts that begin
with the word at the cursor.
-/
def wordsCandidates (text word : String) (words : List String) : List CompletionCandidate :=
  match List.all (textBeforeWord text word) Char.isWhitespace with
  | true => (words.filter fun w => stringIsPrefix word w && w != word).map fun w => { value := w }
  | false => []

/--
The text of a line up to and including its last comma, and the text after it.

The commas separate the symbols of an input, so the text up to the last comma
is fixed, and the symbol after it is the one being completed.
-/
def splitLastComma : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
      match splitLastComma cs with
      | some r => some (c :: r.1, r.2)
      | none => if c == ',' then some ([c], cs) else none

/-- The two parts of a line split at its last comma are the line itself. -/
theorem splitLastComma_spec : ∀ (cs : List Char) (r : List Char × List Char),
    splitLastComma cs = some r → r.1 ++ r.2 = cs := by
  intro cs
  induction cs with
  | nil =>
      intro r h
      simp [splitLastComma] at h
  | cons c cs ih =>
      intro r h
      cases hsplit : splitLastComma cs with
      | some r' =>
          have hh : some (c :: r'.1, r'.2) = some r := by
            simpa [splitLastComma, hsplit] using h
          have hh' : (c :: r'.1, r'.2) = r := Option.some.inj hh
          cases hh'
          have hih := ih r' hsplit
          simp only [List.cons_append]
          rw [hih]
      | none =>
          cases hdec : (c == ',') with
          | false => simp [splitLastComma, hsplit, hdec] at h
          | true =>
              have hh : some ([c], cs) = some r := by
                simpa [splitLastComma, hsplit, hdec] using h
              have hh' : ([c], cs) = r := Option.some.inj hh
              cases hh'
              simp only [List.cons_append, List.nil_append]

/--
The candidates of the input lane: the symbols of the automaton of the loaded
program that begin with the prefix of the word, written after the fixed text
of the line.
-/
def inputCandidatesOf (fixed pre : String) (symbols : List String) : List CompletionCandidate :=
  (symbols.filter fun s => stringIsPrefix pre s && s != pre).map fun s =>
    { value := strCat fixed s }

/-- The candidates of the input lane. -/
def inputCandidates (word : String) (symbols : List String) : List CompletionCandidate :=
  match splitLastComma (charsOf word) with
  | some r => inputCandidatesOf (strOf r.1) (strOf r.2) symbols
  | none => inputCandidatesOf "" word symbols

/-- The completion of a word in the command lane. -/
def commandCompletion (word : String) : Completion :=
  { lane := .command, word := word, candidates := commandCandidates word }

/-- The completion of a word in the argument lane of a command. -/
def wordsCompletion (text word : String) (words : List String) : Completion :=
  { lane := .argument, word := word, candidates := wordsCandidates text word words }

/-- The completion of a word in the file lane. -/
def fileCompletion (word : String) : Completion :=
  { lane := .file, word := word, candidates := [] }

/-- The completion of a word in the input lane. -/
def inputCompletion (word : String) (symbols : List String) : Completion :=
  { lane := .input, word := word, candidates := inputCandidates word symbols }

/--
The completion of the argument of a command: the lane of the argument is the
one the registry declares.
-/
def argumentCompletionFor (cmd : ReplCommand) (head word : String) (symbols : List String) :
    Completion :=
  match cmd.argument with
  | .none => wordsCompletion "" word []
  | .file => fileCompletion word
  | .words ws => { wordsCompletion (commandArgumentOf head) word ws with command := some cmd }
  | .input => { inputCompletion word symbols with command := some cmd }

/--
The completion of a command line: the name of the command, when the cursor is
still in it, and the argument of the command otherwise.
-/
def commandCompletionFor (head word : String) (symbols : List String) : Completion :=
  match Nat.beq (charsOf (commandNameOf head)).length (charsOf head).length with
  | true => commandCompletion word
  | false =>
      match findReplCommand (removeColon (commandNameOf head)) with
      | none => wordsCompletion "" word []
      | some cmd => argumentCompletionFor cmd head word symbols

/--
The completion of the line the user is typing, at the cursor.

The text before the cursor decides the lane: a line that does not start with a
colon is an input, and a line that starts with a colon is a command line.
-/
def completionAt (buffer : String) (cursor : Nat) (symbols : List String) : Completion :=
  match startsWithColon (headBefore buffer cursor) with
  | true => commandCompletionFor (headBefore buffer cursor) (wordAt buffer cursor) symbols
  | false => inputCompletion (wordAt buffer cursor) symbols

/-! ## The lemmas of the paper -/

/-- Every candidate of the command lane begins with the word at the cursor. -/
theorem commandCandidates_prefix (word : String) (cand : CompletionCandidate)
    (h : cand ∈ commandCandidates word) :
    IsPrefixOf word cand.value := by
  simp only [commandCandidates, List.mem_flatMap] at h
  obtain ⟨cmd, _, hmem⟩ := h
  obtain ⟨cn, hcn, hcand⟩ := List.mem_map.mp hmem
  obtain ⟨_, hfilter⟩ := List.mem_filter.mp hcn
  have hpre' : stringIsPrefix word cn = true :=
    ((Bool.and_eq_true (stringIsPrefix word cn) (cn != word)).mp hfilter).1
  have hval : cand.value = cn := (congrArg CompletionCandidate.value hcand).symm
  rw [hval]
  exact (stringIsPrefix_iff _ _).mp hpre'

/-- Every candidate of the argument lane begins with the word at the cursor. -/
theorem wordsCandidates_prefix (text word : String) (words : List String)
    (cand : CompletionCandidate) (h : cand ∈ wordsCandidates text word words) :
    IsPrefixOf word cand.value := by
  cases hcond : List.all (textBeforeWord text word) Char.isWhitespace with
  | true =>
      simp only [wordsCandidates, hcond] at h
      obtain ⟨w, hw, hcand⟩ := List.mem_map.mp h
      obtain ⟨_, hfilter⟩ := List.mem_filter.mp hw
      have hpre : stringIsPrefix word w = true :=
        ((Bool.and_eq_true (stringIsPrefix word w) (w != word)).mp hfilter).1
      have hval : cand.value = w := (congrArg CompletionCandidate.value hcand).symm
      rw [hval]
      exact (stringIsPrefix_iff _ _).mp hpre
  | false =>
      simp only [wordsCandidates, hcond] at h
      simp at h

/-- Every candidate of the argument lane is a word the command accepts. -/
theorem wordsCandidates_sound (text word : String) (words : List String)
    (cand : CompletionCandidate) (h : cand ∈ wordsCandidates text word words) :
    cand.value ∈ words := by
  cases hcond : List.all (textBeforeWord text word) Char.isWhitespace with
  | true =>
      simp only [wordsCandidates, hcond] at h
      obtain ⟨w, hw, hcand⟩ := List.mem_map.mp h
      obtain ⟨hwords, _⟩ := List.mem_filter.mp hw
      have hval : cand.value = w := (congrArg CompletionCandidate.value hcand).symm
      rw [hval]
      exact hwords
  | false =>
      simp only [wordsCandidates, hcond] at h
      simp at h

/--
The argument lane of a command that accepts no word has no candidate.

The command is unknown, or it takes no argument at all, and the completion
stays silent in both cases.
-/
theorem wordsCandidates_empty (text word : String) (cand : CompletionCandidate)
    (h : cand ∈ wordsCandidates text word []) : False := by
  cases hcond : List.all (textBeforeWord text word) Char.isWhitespace with
  | true =>
      simp only [wordsCandidates, hcond] at h
      simp at h
  | false =>
      simp only [wordsCandidates, hcond] at h
      simp at h

/-- Every candidate of the input lane begins with the word at the cursor. -/
theorem inputCandidatesOf_prefix (word fixed pre : String) (symbols : List String)
    (hfixed : word = strCat fixed pre) (cand : CompletionCandidate)
    (h : cand ∈ inputCandidatesOf fixed pre symbols) :
    IsPrefixOf word cand.value := by
  simp only [inputCandidatesOf] at h
  obtain ⟨s, hs, hcand⟩ := List.mem_map.mp h
  obtain ⟨_, hfilter⟩ := List.mem_filter.mp hs
  have hpre : stringIsPrefix pre s = true :=
    ((Bool.and_eq_true (stringIsPrefix pre s) (s != pre)).mp hfilter).1
  have hpre' : IsPrefixOf pre s := (stringIsPrefix_iff _ _).mp hpre
  have happend : IsPrefixOf (strCat fixed pre) (strCat fixed s) :=
    isPrefixOf_prepend (fixed := fixed) hpre'
  have hval : cand.value = strCat fixed s := (congrArg CompletionCandidate.value hcand).symm
  rw [hfixed, hval]
  exact happend

/-- Every candidate of the input lane begins with the word at the cursor. -/
theorem inputCandidates_prefix (word : String) (symbols : List String)
    (cand : CompletionCandidate) (h : cand ∈ inputCandidates word symbols) :
    IsPrefixOf word cand.value := by
  simp only [inputCandidates] at h
  cases hsplit : splitLastComma (charsOf word) with
  | some r =>
      simp only [hsplit] at h
      have happend : r.1 ++ r.2 = charsOf word := splitLastComma_spec _ r hsplit
      have hword : word = strCat (strOf r.1) (strOf r.2) := by
        rw [← strOf_charsOf word, ← happend, strOf_append]
      exact inputCandidatesOf_prefix word (strOf r.1) (strOf r.2) symbols hword cand h
  | none =>
      simp only [hsplit] at h
      have hword : word = strCat "" word := by
        rw [← strOf_charsOf word, strCat_nil]
      exact inputCandidatesOf_prefix word "" word symbols hword cand h

/--
The soundness of the completion (Lemma "the soundness of the completion").

Every candidate the argument lane offers is a word the command accepts.
-/
theorem completion_sound (buffer : String) (cursor : Nat) (symbols : List String) :
    ∀ cand ∈ (completionAt buffer cursor symbols).candidates,
      (completionAt buffer cursor symbols).lane = .argument →
        cand.value ∈ (completionAt buffer cursor symbols).acceptedWords := by
  intro cand hcand hlane
  cases hcolon : startsWithColon (headBefore buffer cursor) with
  | false =>
      simp only [completionAt, hcolon] at hcand hlane ⊢
      simp only [inputCompletion] at hlane
      simp at hlane
  | true =>
      simp only [completionAt, hcolon] at hcand hlane ⊢
      cases hdec : Nat.beq (charsOf (commandNameOf (headBefore buffer cursor))).length
          (charsOf (headBefore buffer cursor)).length with
      | true =>
          simp only [commandCompletionFor, hdec] at hcand hlane ⊢
          simp only [commandCompletion] at hlane
          simp at hlane
      | false =>
          simp only [commandCompletionFor, hdec] at hcand hlane ⊢
          cases hcmd : findReplCommand (removeColon (commandNameOf (headBefore buffer cursor))) with
          | none =>
              simp only [hcmd] at hcand hlane ⊢
              simp only [wordsCompletion] at hcand
              exact (wordsCandidates_empty _ _ _ hcand).elim
          | some cmd =>
              simp only [hcmd] at hcand hlane ⊢
              cases harg : cmd.argument with
              | none =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [wordsCompletion] at hcand
                  exact (wordsCandidates_empty _ _ _ hcand).elim
              | file =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [fileCompletion] at hlane
                  simp at hlane
              | words ws =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [wordsCompletion] at hcand
                  simp only [Completion.acceptedWords, ReplCommand.acceptedWords,
                    ReplArgument.acceptedWords, harg] at ⊢
                  exact wordsCandidates_sound _ _ _ _ hcand
              | input =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [inputCompletion] at hlane
                  simp at hlane

/--
The prefix property (Lemma "the prefix property").

Every candidate the completion offers for a word `w` begins with `w`, in every
lane but the file lane.
-/
theorem completion_prefix (buffer : String) (cursor : Nat) (symbols : List String) :
    ∀ cand ∈ (completionAt buffer cursor symbols).candidates,
      (completionAt buffer cursor symbols).lane ≠ .file →
        IsPrefixOf (completionAt buffer cursor symbols).word cand.value := by
  intro cand hcand hlane
  cases hcolon : startsWithColon (headBefore buffer cursor) with
  | false =>
      simp only [completionAt, hcolon] at hcand hlane ⊢
      simp only [inputCompletion] at hcand ⊢
      exact inputCandidates_prefix _ _ _ hcand
  | true =>
      simp only [completionAt, hcolon] at hcand hlane ⊢
      cases hdec : Nat.beq (charsOf (commandNameOf (headBefore buffer cursor))).length
          (charsOf (headBefore buffer cursor)).length with
      | true =>
          simp only [commandCompletionFor, hdec] at hcand hlane ⊢
          simp only [commandCompletion] at hcand ⊢
          exact commandCandidates_prefix _ _ hcand
      | false =>
          simp only [commandCompletionFor, hdec] at hcand hlane ⊢
          cases hcmd : findReplCommand (removeColon (commandNameOf (headBefore buffer cursor))) with
          | none =>
              simp only [hcmd] at hcand hlane ⊢
              simp only [wordsCompletion] at hcand
              exact (wordsCandidates_empty _ _ _ hcand).elim
          | some cmd =>
              simp only [hcmd] at hcand hlane ⊢
              cases harg : cmd.argument with
              | none =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [wordsCompletion] at hcand
                  exact (wordsCandidates_empty _ _ _ hcand).elim
              | file =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [fileCompletion] at hlane
                  simp at hlane
              | words ws =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [wordsCompletion] at hcand ⊢
                  exact wordsCandidates_prefix _ _ _ _ hcand
              | input =>
                  simp only [argumentCompletionFor, harg] at hcand hlane ⊢
                  simp only [inputCompletion] at hcand ⊢
                  exact inputCandidates_prefix _ _ _ hcand

/-! ## The completion of the reference implementation -/

/-- The completion of a name of a command belongs to the command lane. -/
example : (completionAt ":lo" 3 []).lane = .command := by native_decide

/-- The completion of a name of a command offers the names that begin with it. -/
example : (completionAt ":lo" 3 []).candidates.map CompletionCandidate.value = [":load"] := by
  native_decide

/-- The completion of the argument of a command belongs to the argument lane. -/
example : (completionAt ":strategy " 10 []).lane = .argument := by native_decide

/-- The completion of the argument of a command offers the words it accepts. -/
example :
    (completionAt ":strategy " 10 []).candidates.map CompletionCandidate.value =
      ["first", "all", "repeat"] := by
  native_decide

/-- The completion of an input offers the symbols that begin with the word. -/
example :
    (completionAt "ab" 2 ["abc", "abd", "x"]).candidates.map CompletionCandidate.value =
      ["abc", "abd"] := by
  native_decide

/-- The completion of an input keeps the text that precedes the last comma. -/
example :
    (completionAt "a,ab" 4 ["abc", "abd"]).candidates.map CompletionCandidate.value =
      ["a,abc", "a,abd"] := by
  native_decide

end

end Quiver
