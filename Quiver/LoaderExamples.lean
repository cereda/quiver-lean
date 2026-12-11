/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Loader

public meta import Quiver.Loader

/-!
# The examples of the loader

This module exercises the loader of `Quiver.Loader` on concrete programs.

The loader is parameterised by the parser, so the examples use a *fixture*:
a parser of a toy syntax, in which every line is one declaration.  The
fixture is not a parser of the language (the parser of the language is a
separate piece of work) but it lets the examples check that the loader
behaves as the reference implementation does on the points it states: the
determinism of the loader, the merging of an included file once, the report of
a circular or of a missing include, and the choice of the active strategy.
-/

namespace Quiver

@[expose] public section

/-- The spaces and the tabs a text begins or ends with, removed. -/
def trimSpace (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace |>.reverse.dropWhile Char.isWhitespace |>.reverse
  String.ofList cs

/-- The text that follows a prefix, when the text begins with it. -/
def afterPrefix (s pre : String) : Option String :=
  match s.splitOn pre with
  | "" :: rest => some (String.intercalate pre rest)
  | _ => none

/--
The fixture parser: a parser of a toy syntax.

Every line of the text is one declaration:

* `fsm <state>` declares a header whose only key is the initial state;
* `strategy <label> <kind>` declares a named strategy with no rule;
* `rule <tag>` declares a rule whose pattern is the symbol `<tag>`;
* `include <path>` declares an include of the file `<path>`.

A line the fixture does not know is a parse error.
-/
def fixtureParser (text : String) : Option (List Decl) :=
  let rec go : List String → Option (List Decl)
    | [] => some []
    | line :: rest =>
        match afterPrefix line "include " with
        | some path =>
            match go rest with
            | none => none
            | some ds => some (.include (trimSpace path) :: ds)
        | none =>
          match afterPrefix line "fsm " with
          | some state =>
              match go rest with
              | none => none
              | some ds => some (.fsm (FsmHeader.mk (trimSpace state) [] none none []) :: ds)
          | none =>
            match afterPrefix line "strategy " with
            | some spec =>
                match (trimSpace spec).splitOn " " with
                | [label, kind] =>
                    match go rest with
                    | none => none
                    | some ds =>
                        match kind with
                        | "first" =>
                            some (.strategy (Strategy.mk label .first defaultMaxIterations []) :: ds)
                        | "all" =>
                            some (.strategy (Strategy.mk label .all defaultMaxIterations []) :: ds)
                        | "repeat" =>
                            some (.strategy (Strategy.mk label .repeat defaultMaxIterations []) :: ds)
                        | _ => none
                | _ => none
            | none =>
              match afterPrefix line "rule " with
              | some tag =>
                  match go rest with
                  | none => none
                  | some ds => some (.rule (Rule.mk (.sym (trimSpace tag)) none []) :: ds)
              | none => none
  go (text.splitOn "\n" |>.map trimSpace)

/-- The fixture loader: the fixture parser, a file system and the identity
canonicalisation. -/
def fixtureLoader (fs : FileSystem) : Loader :=
  { parse := fixtureParser, fs := fs, canonical := id }

/-- The facts of the header of a program the loader loads. -/
def loadHeader (l : Loader) (path text baseDir : String) : Option HeaderFacts :=
  (Loader.load l path text baseDir).map ProgramSummary.header

/-- The number of rules of a program the loader loads. -/
def loadRuleCount (l : Loader) (path text baseDir : String) : Option Nat :=
  (Loader.load l path text baseDir).map (fun s => s.rules.length)

/-- The number of strategies of a program the loader loads. -/
def loadStrategyCount (l : Loader) (path text baseDir : String) : Option Nat :=
  (Loader.load l path text baseDir).map (fun s => s.strategies.length)

/-- The label of the active strategy of a program the loader loads. -/
def loadActiveLabel (l : Loader) (path text baseDir : String) : Option String :=
  (Loader.load l path text baseDir).map (fun s => s.activeStrategy.label)

/-! ## The determinism of the loader -/

/-- The loader is deterministic: the same program loaded twice gives the same
summary. -/
example :
    Loader.load (fixtureLoader []) "p.quiver" "fsm q0" "." =
      Loader.load (fixtureLoader []) "p.quiver" "fsm q0" "." := by
  rfl

/-- The loader fails on a text the parser rejects. -/
example : Loader.load (fixtureLoader []) "p.quiver" "nonsense" "." = none := by
  native_decide

/-- The loader of a program with no header gives the default automaton. -/
example : (loadHeader (fixtureLoader []) "p.quiver" "rule a" ".").map HeaderFacts.present =
    some false := by
  native_decide

/-! ## The summary of a program -/

/-- The summary of a program with a header reports the facts of the header. -/
example : (loadHeader (fixtureLoader []) "p.quiver" "fsm q0" ".").map HeaderFacts.start =
    some "q0" := by
  native_decide

/-- The summary of a program with a header reports that it has one. -/
example : (loadHeader (fixtureLoader []) "p.quiver" "fsm q0" ".").map HeaderFacts.present =
    some true := by
  native_decide

/-- The summary of a program counts its rules. -/
example : loadRuleCount (fixtureLoader []) "p.quiver" "rule a\nrule b" "." = some 2 := by
  native_decide

/-- The summary of a program counts its strategies. -/
example : loadStrategyCount (fixtureLoader []) "p.quiver" "strategy s first" "." = some 1 := by
  native_decide

/-! ## The selector of the strategy -/

/-- A program that names no strategy consults the default strategy. -/
example : loadActiveLabel (fixtureLoader []) "p.quiver" "rule a" "." = some "default" := by
  native_decide

/-- The default strategy is the `first` one, with the default bound. -/
theorem defaultStrategy_kind (rules : List Rule) :
    (defaultStrategy rules).kind = .first ∧
      (defaultStrategy rules).maxIterations = defaultMaxIterations := by
  exact ⟨rfl, rfl⟩

/-- A label names the last of the strategies that carry it. -/
theorem strategyOfLabel_lastWins (s₁ s₂ : Strategy) (label : String)
    (h₂ : s₂.label == label) :
    strategyOfLabel label [s₁, s₂] = some s₂ := by
  exact strategyOfLabel_last label [s₁] s₂ [] h₂ (by simp)

/-- The active strategy of a program is the last of the strategies that carry
the label the header names. -/
theorem activeStrategyOf_lastNamed (s₁ s₂ : Strategy) (label : String) (rules : List Rule)
    (h₂ : s₂.label == label) :
    activeStrategyOf (some label) [s₁, s₂] rules = s₂ := by
  have h := activeStrategyOf_last label [s₁] s₂ [] rules h₂ (by simp)
  simpa using h

/-! ## The resolver of the includes -/

/-- An included file is merged into the program. -/
example :
    loadRuleCount (fixtureLoader [("dir/b.quiver", "rule b")])
      "dir/main.quiver" "include b.quiver" "dir" = some 1 := by
  native_decide

/-- A file is merged once, even when two files include it. -/
example :
    loadRuleCount
        (fixtureLoader [("dir/b.quiver", "include d.quiver"), ("dir/c.quiver", "include d.quiver"),
          ("dir/d.quiver", "rule d")])
      "dir/main.quiver" "include b.quiver\ninclude c.quiver" "dir" = some 1 := by
  native_decide

/-- A missing include makes the loader fail. -/
example :
    Loader.load (fixtureLoader [("dir/b.quiver", "rule b")]) "dir/main.quiver"
      "include nope.quiver" "dir" = none := by
  native_decide

/-- A circular include makes the loader fail. -/
example :
    Loader.load (fixtureLoader [("dir/b.quiver", "include main.quiver")]) "dir/main.quiver"
      "include b.quiver" "dir" = none := by
  native_decide

/-- A file that includes itself is a cycle. -/
example :
    Loader.load (fixtureLoader [("dir/main.quiver", "include main.quiver")]) "dir/main.quiver"
      "include main.quiver" "dir" = none := by
  native_decide

/-! ## The session -/

/-- The run of a session and its report consult the same automaton and the
same rules. -/
example (s : Session) : s.runAutomaton = s.reportAutomaton ∧ s.runRules = s.reportRules := by
  exact ⟨rfl, rfl⟩

end

end Quiver
