/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Equality
public import Quiver.Automaton
public import Quiver.Eval
public import Quiver.Render
public import Quiver.Guard

/-!
# The loader of a program, and the state of a session

This module mechanises the loader of the reference implementation: the
summary of a program, the builder of the automaton, the selector of the
strategy, the resolver of the `include` directives, and the loader itself.

The loader is the composition of four functions, as the reference
implementation does:

* the parser, which maps the text of a program to its declarations;
* the resolver of the `include` directives, which maps the declarations of a
  file to the declarations of the program;
* the builder of the automaton, which maps the header to the automaton;
* the selector of the strategy, which maps the header and the strategies to
  the active one.

The parser, the file system and the canonicalisation of the paths are
parameters of the loader, so that the mechanisation does not depend on a
particular syntax nor on a particular file system; the loader is a function of
the path and the text of a program, of the directory its includes are resolved
against, and of the state of the file system.

The module also gives the state of a session and the proposition of the
agreement of the surfaces: the run of a program, the report of the session and
the inspection of the program describe the same program, because they all read
it through the one loader.

## A note on the fuel of the resolver

The resolver follows the chain of the `include` directives, and the chain is
not a list, so the recursion is not structural.  The resolver therefore
carries a fuel, which the loader fills with one unit per file of the file
system: a file is merged once, so the chain of the includes is never longer
than the file system, and the fuel never runs out.  The outcome `tooDeep`
records the case in which it does.
-/

namespace Quiver

@[expose] public section

/-! ## The declarations of a program -/

/--
An entry of the mapping of a header: `(q0, a) -> (q1, 0)`.

The four parts are the ones the reference implementation reads out of the
arrow of the entry.
-/
structure MappingEntry where
  /-- The state the transition leaves. -/
  source : String
  /-- The label of the transition: a symbol of the alphabet, or the internal
  marker. -/
  label : Label
  /-- The state the transition reaches. -/
  target : String
  /-- The value the transition carries, as the term that denotes it. -/
  value : Expr

/--
The header of a program: the `@fsm` block.

The header names the initial state, the accepting states, the strategy the run
consults, the input the program declares, and the mapping that builds the
automaton.
-/
structure FsmHeader where
  /-- The initial state of the automaton. -/
  start : String
  /-- The accepting states of the automaton. -/
  accepting : List String
  /-- The label of the strategy the run consults. -/
  strategyLabel : Option String
  /-- The input the program declares. -/
  input : Option (List String)
  /-- The entries of the mapping, in source order. -/
  mapping : List MappingEntry

/--
A declaration of a program.

The declarations are what the parser reads: the header, the top-level rules,
the named strategies and the `include` directives.
-/
inductive Decl where
  /-- The header of the program. -/
  | fsm (header : FsmHeader)
  /-- A top-level rule of the program. -/
  | rule (rule : Rule)
  /-- A named strategy of the program. -/
  | strategy (strategy : Strategy)
  /-- An `include` directive, with the path it names. -/
  | include (path : String)

namespace Decl

/-- The header a declaration carries, when it carries one. -/
def header? : Decl → Option FsmHeader
  | .fsm h => some h
  | _ => none

/-- The rule a declaration carries, when it carries one. -/
def rule? : Decl → Option Rule
  | .rule r => some r
  | _ => none

/-- The strategy a declaration carries, when it carries one. -/
def strategy? : Decl → Option Strategy
  | .strategy s => some s
  | _ => none

/-- The path an include directive names, when the declaration is one. -/
def include? : Decl → Option String
  | .include p => some p
  | _ => none

end Decl

/-- The first header of the declarations, when they carry one. -/
def firstHeader (decls : List Decl) : Option FsmHeader :=
  match decls.filterMap Decl.header? with
  | h :: _ => some h
  | [] => none

/-- The label of the strategy a header names, when it names one. -/
def headerStrategyLabel (h : Option FsmHeader) : Option String :=
  match h with
  | none => none
  | some header => header.strategyLabel

/-! ## The builder of the automaton -/

/--
Adds the transitions of the entries of a mapping to an automaton.

The value of an entry is evaluated as the entry is added, so an entry whose
value consults the automaton (`transitions-from`, `clone-automaton`) sees the
entries declared before it.  A value that fails to evaluate is a malformed
entry, and the loader fails on it.
-/
def addMappingEntries (m : Automaton) (start : String) (entries : List MappingEntry) :
    Option Automaton :=
  match entries with
  | [] => some m
  | entry :: rest =>
      match evalExpr defaultEvalFuel entry.value Env.nil start m with
      | none => none
      | some (v, m', _) =>
          addMappingEntries (m'.addTransition entry.source entry.label entry.target v) start rest

/--
The automaton a header builds.

The accepting states are registered both as accepting states and as states of
the automaton, so that the state set names every state the program mentions.
A program that declares no header gets the default automaton of the language,
the one with the single state `q0` and no transition.
-/
def buildAutomaton : Option FsmHeader → Option Automaton
  | none => some (Automaton.mk "q0" ["q0"] [] [] 0)
  | some header =>
      let start := header.start
      let base := Automaton.mk start [start] [] [] 0
      let withAccepting := header.accepting.foldl
        (fun m s => m.addState s |>.addAccepting s) base
      addMappingEntries withAccepting start header.mapping

/-- The symbols an automaton reacts to, in alphabetical order. -/
def symbolsOf (m : Automaton) : List String :=
  (m.transitions.filterMap fun t => match t.label with
    | .symbol n => some (Label.render (.symbol n))
    | .internal => none).eraseDups.mergeSort

/-! ## The selector of the strategy -/

/-- The strategy the run consults when the program names no strategy. -/
def defaultStrategy (rules : List Rule) : Strategy :=
  Strategy.mk "default" .first defaultMaxIterations rules

/--
The last of the strategies that carry a label, if any.

The strategies are scanned from the left, and every strategy that carries the
label replaces the one found before, so the scan ends on the last of the
strategies that carry the label: a label names the last of the strategies
that carry it, and the tie is broken in exactly one way.  This is what the
reference implementation does, which looks for the last strategy with the
label.
-/
def strategyOfLabel (label : String) (strategies : List Strategy) : Option Strategy :=
  strategies.foldl (fun acc s => if (s.label == label) = true then some s else acc) none

/--
The scan of the strategies does not go past the last of the strategies that
carry the label: the strategies that follow it are irrelevant.
-/
theorem strategyOfLabel_last (label : String) (pre : List Strategy) (s : Strategy)
    (post : List Strategy) (hl : (s.label == label) = true)
    (hpost : ∀ t ∈ post, t.label != label) :
    strategyOfLabel label (pre ++ s :: post) = some s := by
  have hnone : post.foldl (fun acc t => if (t.label == label) = true then some t else acc)
      (some s) = some s := by
    induction post with
    | nil => rfl
    | cons t ts ih =>
        have ht : (t.label != label) = true := hpost t (by simp)
        have hts : ∀ u ∈ ts, u.label != label := fun u hu => hpost u (by simp [hu])
        have hnot : ¬ ((t.label == label) = true) := by
          intro hh
          exact (bne_iff_ne.mp ht) (beq_iff_eq.mp hh)
        simp only [List.foldl_cons]
        rw [ite_eq_right hnot]
        exact ih hts
  simp only [strategyOfLabel, List.foldl_append, List.foldl_cons]
  rw [ite_eq_left hl]
  exact hnone

/--
The strategy the run consults: the one the header names, or the default one.

A label that no strategy carries names the default strategy, as the reference
implementation does.
-/
def activeStrategyOf (label : Option String) (strategies : List Strategy) (rules : List Rule) :
    Strategy :=
  match label with
  | none => defaultStrategy rules
  | some l =>
      match strategyOfLabel l strategies with
      | some s => s
      | none => defaultStrategy rules

/-- A program that names no strategy consults the default strategy. -/
theorem activeStrategyOf_none (strategies : List Strategy) (rules : List Rule) :
    activeStrategyOf none strategies rules = defaultStrategy rules := by
  simp [activeStrategyOf]

/-- A label that no strategy carries names the default strategy. -/
theorem activeStrategyOf_unknown (label : String) (strategies : List Strategy) (rules : List Rule)
    (h : ∀ t ∈ strategies, t.label != label) :
    activeStrategyOf (some label) strategies rules = defaultStrategy rules := by
  have hnone : strategyOfLabel label strategies = none := by
    induction strategies with
    | nil => rfl
    | cons t ts ih =>
        have ht : (t.label != label) = true := h t (by simp)
        have hts : ∀ u ∈ ts, u.label != label := fun u hu => h u (by simp [hu])
        have hnot : ¬ ((t.label == label) = true) := by
          intro hh
          exact (bne_iff_ne.mp ht) (beq_iff_eq.mp hh)
        simp only [strategyOfLabel, List.foldl_cons]
        rw [ite_eq_right hnot]
        exact ih hts
  simp [activeStrategyOf, hnone]

/-- The strategy a label names carries the label. -/
theorem strategyOfLabel_carries (label : String) (strategies : List Strategy) (s : Strategy)
    (h : strategyOfLabel label strategies = some s) : (s.label == label) = true := by
  have hacc : ∀ (strategies : List Strategy) (acc : Option Strategy),
      (∀ t, acc = some t → (t.label == label) = true) →
      ∀ (s : Strategy),
        strategies.foldl (fun a t => if (t.label == label) = true then some t else a) acc =
            some s → (s.label == label) = true := by
    intro strategies
    induction strategies with
    | nil =>
        intro acc hacc s hs
        exact hacc s hs
    | cons t ts ih =>
        intro acc hacc s hs
        simp only [List.foldl_cons] at hs
        have hinv : ∀ u, (if (t.label == label) = true then some t else acc) = some u →
            (u.label == label) = true := by
          intro u hu
          split at hu
          · rename_i htrue
            have htu : t = u := Option.some.inj hu
            subst htu
            exact htrue
          · rename_i hfalse
            exact hacc u hu
        exact ih (if (t.label == label) = true then some t else acc) hinv s hs
  have hnone : ∀ t, (none : Option Strategy) = some t → (t.label == label) = true := by
    intro t ht
    cases ht
  exact hacc strategies none hnone s (by simpa [strategyOfLabel] using h)

/--
A label names the last of the strategies that carry it.

The statement is the one the reference implementation makes: when two
strategies carry the same label, the later one is the active one, and the
loader breaks the tie in exactly one way.
-/
theorem activeStrategyOf_last (label : String) (pre : List Strategy) (s : Strategy)
    (post : List Strategy) (rules : List Rule) (hl : (s.label == label) = true)
    (hpost : ∀ t ∈ post, t.label != label) :
    activeStrategyOf (some label) (pre ++ s :: post) rules = s := by
  have hlast : strategyOfLabel label (pre ++ s :: post) = some s :=
    strategyOfLabel_last label pre s post hl hpost
  simp [activeStrategyOf, hlast]

/-! ## The resolver of the includes -/

/--
The parser of the language, as a function of the text of a program.

The parser is a parameter of the loader: the mechanisation of the loader does
not depend on a particular syntax, and the determinism of the loader holds for
every parser.
-/
abbrev Parser := String → Option (List Decl)

/--
The file system the resolver reads: the text of every file, by canonical path.

The file system is a finite list of files, which is what the loader reads: a
program and the files it includes.  The paths are the canonical ones, because
the resolver reads a file through its canonical path.
-/
abbrev FileSystem := List (String × String)

/--
The canonicalisation of the paths: two spellings of the same file have the
same canonical path.

The reference implementation canonicalises the paths of the includes, so that a
file is merged once even when it is reached through two spellings of its path.
-/
abbrev Canonicaliser := String → String

/-- The text of a file, when the file system has it. -/
def readFile (fs : FileSystem) (path : String) : Option String :=
  (fs.find? fun p => p.1 == path).map fun p => p.2

/-- True when a path is absolute, that is, when it begins with a slash. -/
def isAbsolutePath (path : String) : Bool :=
  path.startsWith "/"

/-- The path of an include, resolved against the directory of the file that declares it. -/
def resolvePath (baseDir path : String) : String :=
  if isAbsolutePath path then path else baseDir ++ "/" ++ path

/--
The directory a path names.

The directory of a path that names no directory at all is `.`, the directory
the reference implementation falls back to; the directory of a path in the root
is `/`.
-/
def dirOf (path : String) : String :=
  let dirs := (path.splitOn "/").dropLast
  match dirs with
  | [] => "."
  | _ =>
      match String.intercalate "/" dirs with
      | "" => "/"
      | d => d

/-- The outcome of resolving the includes of a program. -/
inductive ResolveOutcome where
  /-- The includes are resolved, the declarations are these, and the files
  merged so far are these. -/
  | ok (decls : List Decl) (included : List String)
  /-- An included file is missing. -/
  | missing (path : String)
  /-- An include is circular. -/
  | cycle (path : String)
  /-- The chain of the includes is deeper than the fuel of the resolver. -/
  | tooDeep (path : String)

/--
Resolves the include directives of a program.

A file is merged once: the second time it is reached — through a diamond of
includes, or through another spelling of its path — its declarations are
skipped, so that the rules of the file are not declared twice.  A file that
includes itself, directly or indirectly, is a cycle, and the resolver reports
it.

The `included` list holds the canonical paths of the files merged so far, and
the `chain` list holds the canonical paths of the files being merged right
now.  The files merged by an include are reported back to the caller, so that
the file system of the resolver is the one the reference implementation keeps:
a file merged deep in the chain is not merged again further up.
-/
def resolveIncludes (parse : Parser) (fs : FileSystem) (canonical : Canonicaliser)
    (baseDir : String) (decls : List Decl) (included chain : List String) (fuel : Nat) :
    ResolveOutcome :=
  match decls with
  | [] => .ok [] included
  | decl :: rest =>
      match decl.include? with
      | none =>
          match resolveIncludes parse fs canonical baseDir rest included chain fuel with
          | .ok more merged => .ok (decl :: more) merged
          | other => other
      | some path =>
          let resolved := canonical (resolvePath baseDir path)
          if resolved ∈ chain then
            .cycle resolved
          else if resolved ∈ included then
            resolveIncludes parse fs canonical baseDir rest included chain fuel
          else
            match readFile fs resolved with
            | none => .missing resolved
            | some text =>
                if fuel = 0 then
                  .tooDeep resolved
                else
                  match parse text with
                  | none => .missing resolved
                  | some subDecls =>
                      match resolveIncludes parse fs canonical (dirOf resolved) subDecls
                          (resolved :: included) (resolved :: chain) (fuel - 1) with
                      | .ok sub merged =>
                          match resolveIncludes parse fs canonical baseDir rest merged chain fuel with
                          | .ok more merged' => .ok (sub ++ more) merged'
                          | other => other
                      | other => other
termination_by (fuel, decls.length)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- An include that names a file of the chain is a cycle. -/
theorem resolveIncludes_cycle (parse : Parser) (fs : FileSystem) (canonical : Canonicaliser)
    (baseDir : String) (path : String) (rest : List Decl) (chain : List String) (fuel : Nat)
    (h : canonical (resolvePath baseDir path) ∈ chain) :
    resolveIncludes parse fs canonical baseDir (.include path :: rest) [] chain fuel =
      .cycle (canonical (resolvePath baseDir path)) := by
  simp only [resolveIncludes, Decl.include?]
  rw [ite_eq_left h]

/-- An include that names a file that is not there fails the resolution. -/
theorem resolveIncludes_missing (parse : Parser) (fs : FileSystem) (canonical : Canonicaliser)
    (baseDir : String) (path : String) (rest : List Decl) (chain : List String) (fuel : Nat)
    (hchain : canonical (resolvePath baseDir path) ∉ chain)
    (hfs : readFile fs (canonical (resolvePath baseDir path)) = none) :
    resolveIncludes parse fs canonical baseDir (.include path :: rest) [] chain fuel =
      .missing (canonical (resolvePath baseDir path)) := by
  simp only [resolveIncludes, Decl.include?]
  rw [ite_eq_right hchain]
  rw [ite_eq_right (List.not_mem_nil)]
  rw [hfs]

/-- A program that declares no include resolves to its own declarations. -/
theorem resolveIncludes_noInclude (parse : Parser) (fs : FileSystem) (canonical : Canonicaliser)
    (baseDir : String) (decls : List Decl) (included chain : List String) (fuel : Nat)
    (h : ∀ d ∈ decls, d.include? = none) :
    resolveIncludes parse fs canonical baseDir decls included chain fuel = .ok decls included := by
  induction decls with
  | nil => exact resolveIncludes.eq_1 parse fs canonical baseDir included chain fuel
  | cons d ds ih =>
      have hd : d.include? = none := h d (by simp)
      have hds : ∀ u ∈ ds, u.include? = none := fun u hu => h u (by simp [hu])
      simp only [resolveIncludes, hd]
      rw [ih hds]

/-! ## The summary of a program, and the loader -/

/--
The facts of the header of a program.

The facts are what the surfaces of the tool report: the loop reports them when
a program is loaded, and the inspection reports them as well.
-/
structure HeaderFacts where
  /-- Whether the program declares a header. -/
  present : Bool
  /-- The initial state of the automaton. -/
  start : String
  /-- The accepting states of the automaton. -/
  accepting : List String
  /-- The states of the automaton, in alphabetical order. -/
  states : List String
  /-- The symbols the automaton reacts to, in alphabetical order. -/
  alphabet : List String
  /-- The number of transitions of the automaton. -/
  transitions : Nat
  /-- The input the program declares. -/
  input : Option (List String)
  deriving DecidableEq, BEq, Repr

/-- The facts of the header of a program, given the automaton it builds. -/
def headerFacts (header : Option FsmHeader) (m : Automaton) : HeaderFacts :=
  match header with
  | none =>
      { present := false, start := "", accepting := [], states := [], alphabet := [],
        transitions := 0, input := none }
  | some h =>
      { present := true, start := h.start, accepting := h.accepting,
        states := m.states.mergeSort, alphabet := symbolsOf m,
        transitions := m.transitions.length, input := h.input }

/--
The summary of a loaded program.

The summary is what the surfaces of the tool render: the loop reports it when
a program is loaded, and the inspection reports it as well.  The summary knows
nothing of the terminal, so the two surfaces agree on the facts.
-/
structure ProgramSummary where
  /-- The path of the file the program was loaded from. -/
  path : String
  /-- The top-level rules of the program. -/
  rules : List Rule
  /-- The named strategies of the program, in source order. -/
  strategies : List Strategy
  /-- The strategy the run consults. -/
  activeStrategy : Strategy
  /-- The automaton of the program: the one the header builds. -/
  automaton : Automaton
  /-- The facts of the header of the program. -/
  header : HeaderFacts

/--
The summary the declarations of a program give.

The automaton is the one the header builds, and the active strategy is the one
the header names, or the default one.  The summary is nothing when a mapping
entry of the header is malformed.
-/
def summaryOf (path : String) (resolved : List Decl) : Option ProgramSummary :=
  match buildAutomaton (firstHeader resolved) with
  | none => none
  | some automaton =>
      some
        { path := path
          rules := resolved.filterMap Decl.rule?
          strategies := resolved.filterMap Decl.strategy?
          activeStrategy := activeStrategyOf (headerStrategyLabel (firstHeader resolved))
            (resolved.filterMap Decl.strategy?) (resolved.filterMap Decl.rule?)
          automaton := automaton
          header := headerFacts (firstHeader resolved) automaton }

/--
The loader.

The loader holds the parser of the language, the file system it reads and the
canonicalisation of the paths, and it maps the path and the text of a program
and the directory its includes are resolved against to the summary of the
program.  It fails when the text is not the text of a program, when an
included file is missing or circular, and when a mapping entry of the header
is malformed.
-/
structure Loader where
  /-- The parser of the language. -/
  parse : Parser
  /-- The file system the loader reads. -/
  fs : FileSystem
  /-- The canonicalisation of the paths. -/
  canonical : Canonicaliser := id

namespace Loader

/--
The fuel the loader gives to the resolver: one unit per file of the file
system.

A file is merged once, so the chain of the includes is never longer than the
file system, and the fuel never runs out.
-/
def resolveFuel (l : Loader) : Nat := l.fs.length + 1

/--
The loader maps a program to its summary.

The source file is part of the chain of the includes and part of the files
merged so far, so a file that includes the source it came from is a cycle, and
the source itself is never merged a second time.

The loader also applies the cycle guard: a program whose internal transitions
contain a cycle that the rules of the active strategy cannot break never
finishes, and the loader refuses it.
-/
def load (l : Loader) (path text baseDir : String) : Option ProgramSummary :=
  match l.parse text with
  | none => none
  | some decls =>
      match resolveIncludes l.parse l.fs l.canonical baseDir decls
          [l.canonical path] [l.canonical path] (l.resolveFuel) with
      | .ok resolved _ =>
          match summaryOf path resolved with
          | none => none
          | some summary =>
              match checkEpsilonCycles summary.automaton summary.activeStrategy.rules with
              | none => some summary
              | some _ => none
      | _ => none

end Loader

/--
The determinism of the loader (Lemma "the determinism of the loader").

Two programs with the same path, the same text and the same directory of
resolution, read at the same state of the file system, have the same summary.
-/
theorem load_deterministic (l : Loader) (path text baseDir path' text' baseDir' : String)
    (hpath : path = path') (htext : text = text') (hdir : baseDir = baseDir') :
    l.load path text baseDir = l.load path' text' baseDir' := by
  subst hpath
  subst htext
  subst hdir
  rfl

/--
The loader fails on one program if and only if it fails on the other.
-/
theorem load_fail_iff (l : Loader) (path text baseDir path' text' baseDir' : String)
    (hpath : path = path') (htext : text = text') (hdir : baseDir = baseDir') :
    (l.load path text baseDir = none) ↔ (l.load path' text' baseDir' = none) := by
  subst hpath
  subst htext
  subst hdir
  rfl

/-- The automaton of the summary is the one the header builds. -/
theorem summaryOf_automaton (path : String) (resolved : List Decl) (summary : ProgramSummary)
    (h : summaryOf path resolved = some summary) :
    ∃ automaton, buildAutomaton (firstHeader resolved) = some automaton ∧
      summary.automaton = automaton := by
  unfold summaryOf at h
  cases hb : buildAutomaton (firstHeader resolved) with
  | none =>
      rw [hb] at h
      contradiction
  | some automaton =>
      rw [hb] at h
      injection h with h1
      subst h1
      exact ⟨automaton, rfl, rfl⟩

/-- The active strategy of the summary is the one the header names. -/
theorem summaryOf_activeStrategy (path : String) (resolved : List Decl) (summary : ProgramSummary)
    (h : summaryOf path resolved = some summary) :
    summary.activeStrategy =
      activeStrategyOf (headerStrategyLabel (firstHeader resolved))
        (resolved.filterMap Decl.strategy?) (resolved.filterMap Decl.rule?) := by
  unfold summaryOf at h
  cases hb : buildAutomaton (firstHeader resolved) with
  | none =>
      rw [hb] at h
      contradiction
  | some automaton =>
      rw [hb] at h
      injection h with h1
      subst h1
      rfl

/-! ## The state of a session -/

/--
The state of a session.

The session holds the summary of the program it holds, the strategy the user
chose with the command `:strategy`, and the flags the commands of the loop
set.  The strategy the run consults is the one the user chose, or the active
strategy of the summary when the user chose none.
-/
structure Session where
  /-- The summary of the program the session holds. -/
  summary : ProgramSummary
  /-- The label of the strategy the user chose, when the user chose one. -/
  chosen : Option String := none
  /-- Whether the session traces the run. -/
  trace : Bool := false
  /-- Whether the session runs in the non-deterministic mode. -/
  nondet : Bool := false

namespace Session

/-- The strategy the run of a session consults. -/
def strategy (s : Session) : Strategy :=
  match s.chosen with
  | none => s.summary.activeStrategy
  | some label =>
      match strategyOfLabel label s.summary.strategies with
      | some st => st
      | none => s.summary.activeStrategy

/-- The automaton the run of a session consults. -/
def runAutomaton (s : Session) : Automaton := s.summary.automaton

/-- The rules the run of a session consults. -/
def runRules (s : Session) : List Rule := s.strategy.rules

/-- The automaton the report of a session consults. -/
def reportAutomaton (s : Session) : Automaton := s.summary.automaton

/-- The rules the report of a session consults. -/
def reportRules (s : Session) : List Rule := s.strategy.rules

/-- The strategy the inspection of a session consults. -/
def inspectStrategy (s : Session) : Strategy := s.summary.activeStrategy

end Session

/--
The agreement of the surfaces (Proposition "the agreement of the surfaces").

The run of a program in a session and the report the session prints for the
program describe the same program: they consult the same automaton, and the
rules they consult are the rules of the strategy of the session.
-/
theorem session_agreement (s : Session) :
    s.runAutomaton = s.reportAutomaton ∧ s.runRules = s.reportRules := by
  exact ⟨rfl, rfl⟩

/--
The inspection of a program describes the same program as well, and consults
the rules of the strategy of the session, when the user has chosen no strategy.
-/
theorem session_inspection_agreement (s : Session) (h : s.chosen = none) :
    s.inspectStrategy = s.strategy ∧ s.inspectStrategy.rules = s.runRules := by
  simp [Session.inspectStrategy, Session.strategy, Session.runRules, h]

end

end Quiver
