/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Automaton
public import Quiver.Eval

import Std.Data.String.ToNat

/-!
# The generator of fresh states

This module formalises the properties of the generator `fresh-state()` that
the section "The generator of fresh states" of the language reference
describes:

* the names are `g0`, `g1`, and so on, and the counter never goes back, so
  every name is minted once;
* the name is reserved as soon as it is minted: it joins the set of the
  states of the automaton, and that set only grows;
* the generator does not consult the states the program declared, so a
  program that declares a state named `g0` receives that very name from the
  first minting, and the fresh state and the declared one are then the same
  state;
* every evaluation of the generator mints a name of its own.
-/

namespace Quiver

@[expose] public section

/-- The name of a fresh state is the name of its counter: `g0`, `g1`, ... -/
theorem freshName_eq (c : Nat) : freshName c = "g" ++ toString c := rfl

/-- The name of the fresh state the automaton mints is the name of the counter. -/
theorem freshState_name (m : Automaton) :
    (Automaton.freshState m).1 = freshName m.freshCounter := by
  cases m with
  | mk s st ac tr c => rfl

/-- Minting a fresh state increases the counter. -/
theorem freshState_counter (m : Automaton) :
    ((Automaton.freshState m).2).freshCounter = m.freshCounter + 1 := by
  cases m with
  | mk s st ac tr c => rfl

/-- The counter of the automaton never goes back. -/
theorem freshState_counter_strict (m : Automaton) :
    m.freshCounter < ((Automaton.freshState m).2).freshCounter := by
  rw [freshState_counter]
  omega

/-- Minting a fresh state adds the name of the fresh state to the states. -/
theorem freshState_states (m : Automaton) :
    ((Automaton.freshState m).2).states = m.states ++ [freshName m.freshCounter] := by
  cases m with
  | mk s st ac tr c => rfl

/-- Minting a fresh state leaves the transitions of the automaton alone. -/
theorem freshState_transitions (m : Automaton) :
    ((Automaton.freshState m).2).transitions = m.transitions := by
  cases m with
  | mk s st ac tr c => rfl

/-- Minting a fresh state leaves the start state of the automaton alone. -/
theorem freshState_start (m : Automaton) :
    ((Automaton.freshState m).2).start = m.start := by
  cases m with
  | mk s st ac tr c => rfl

/-- Minting a fresh state leaves the accepting states of the automaton alone. -/
theorem freshState_accepting (m : Automaton) :
    ((Automaton.freshState m).2).accepting = m.accepting := by
  cases m with
  | mk s st ac tr c => rfl

/--
The set of the states after the minting is the set of the states before it,
with the name of the fresh state added to it.
-/
theorem freshState_states_mem (m : Automaton) (x : String) :
    x ∈ ((Automaton.freshState m).2).states ↔
      x ∈ m.states ∨ x = freshName m.freshCounter := by
  rw [freshState_states]
  simp [List.mem_append]

/-- The set of the states only grows. -/
theorem states_grow (m : Automaton) (x : String) (h : x ∈ m.states) :
    x ∈ ((Automaton.freshState m).2).states := by
  rw [freshState_states_mem]
  exact Or.inl h

/-- The name of the fresh state joins the set of the states at once. -/
theorem freshState_joins_states (m : Automaton) :
    freshName m.freshCounter ∈ ((Automaton.freshState m).2).states := by
  rw [freshState_states_mem]
  exact Or.inr rfl

/-- The number of the states grows by one. -/
theorem freshState_states_length (m : Automaton) :
    ((Automaton.freshState m).2).states.length = m.states.length + 1 := by
  rw [freshState_states]
  simp

/-- The names of the fresh states are distinct: two different counters mint
two different names. -/
theorem freshName_injective : Function.Injective freshName := by
  intro c₁ c₂ h
  have h1 : toString c₁ = toString c₂ := by
    apply String.toList_injective
    have h' := congrArg String.toList h
    simp only [freshName] at h'
    rw [String.toList_append, String.toList_append] at h'
    exact (List.append_inj h' (by simp)).2
  have h2 : Nat.repr c₁ = Nat.repr c₂ := by
    rw [← Nat.toString_eq_repr, ← Nat.toString_eq_repr]
    exact h1
  exact Nat.repr_injective h2

/-- Every name is minted once: the counter grows, and two different counters
mint two different names. -/
theorem freshState_names_differ (m : Automaton) :
    (Automaton.freshState m).1 ≠
      (Automaton.freshState (Automaton.freshState m).2).1 := by
  intro h
  rw [freshState_name m, freshState_name (Automaton.freshState m).2,
    freshState_counter m] at h
  have h' : m.freshCounter = m.freshCounter + 1 := freshName_injective h
  omega

/-- The generator does not consult the states the program declared: the name
it mints depends on the counter alone. -/
theorem freshState_ignores_states (m₁ m₂ : Automaton)
    (h : m₁.freshCounter = m₂.freshCounter) :
    (Automaton.freshState m₁).1 = (Automaton.freshState m₂).1 := by
  rw [freshState_name m₁, freshState_name m₂, h]

/-- A program that declares a state named `g0` receives that very name from
the first minting, and the fresh state and the declared one are then the same
state. -/
theorem freshState_collision (m : Automaton)
    (h : freshName m.freshCounter ∈ m.states) :
    (Automaton.freshState m).1 ∈ m.states ∧
      (Automaton.freshState m).1 = freshName m.freshCounter := by
  refine ⟨by rw [freshState_name m]; exact h, freshState_name m⟩

/-- When the name of the fresh state is a state the program declared, the set
of the states does not change at all. -/
theorem freshState_set_unchanged (m : Automaton)
    (h : freshName m.freshCounter ∈ m.states) (x : String) :
    x ∈ ((Automaton.freshState m).2).states ↔ x ∈ m.states := by
  rw [freshState_states_mem]
  constructor
  · intro hx
    rcases hx with hx | hx
    · exact hx
    · exact hx ▸ h
  · intro hx
    exact Or.inl hx

/-- Every evaluation of the generator mints a name of its own. -/
theorem freshState_eval (n : Nat) (env : Env) (st : String) (m : Automaton) (h : 0 < n) :
    evalExpr n .freshState env st m =
      some (.symbolOf (freshName m.freshCounter), (Automaton.freshState m).2, []) := by
  cases n with
  | zero => omega
  | succ k =>
    cases m with
    | mk s st' ac tr c => rfl

/-- The value of the generator is the name of the state it mints, and the
automaton it returns is the automaton with that state. -/
theorem freshState_eval_value (n : Nat) (env : Env) (st : String) (m : Automaton)
    (h : 0 < n) :
    (evalExpr n .freshState env st m).map (fun r => r.1) =
      some (.symbolOf (freshName m.freshCounter)) := by
  rw [freshState_eval n env st m h]
  rfl

/-- Two evaluations of the generator, one after the other, mint two different
names. -/
theorem freshState_eval_names_differ {n n' : Nat} {env env' : Env} {st st' : String}
    {m : Automaton} {v₁ v₂ : Value} {m₁ m₂ : Automaton} {tr₁ tr₂ : Trace}
    (h₁ : evalExpr n .freshState env st m = some (v₁, m₁, tr₁))
    (h₂ : evalExpr n' .freshState env' st' m₁ = some (v₂, m₂, tr₂)) :
    v₁ ≠ v₂ := by
  have hn : n ≠ 0 := by
    intro hz
    have hz' : evalExpr 0 .freshState env st m = none := rfl
    rw [hz, hz'] at h₁
    cases h₁
  have hn' : n' ≠ 0 := by
    intro hz
    have hz' : evalExpr 0 .freshState env' st' m₁ = none := rfl
    rw [hz, hz'] at h₂
    cases h₂
  have e₁ := freshState_eval n env st m (by omega)
  rw [e₁] at h₁
  simp only [Option.some.injEq] at h₁
  injection h₁ with h1v h1m
  have e₂ := freshState_eval n' env' st' m₁ (by omega)
  rw [e₂] at h₂
  simp only [Option.some.injEq] at h₂
  injection h₂ with h2v h2m
  rw [h1v.symm, h2v.symm]
  intro hne
  injection hne with hlabel
  have hname : freshName m.freshCounter = freshName m₁.freshCounter :=
    Label.symbol.inj hlabel
  have hne' : m.freshCounter = m₁.freshCounter := freshName_injective hname
  have h1m' : m₁ = (Automaton.freshState m).2 := by
    injection h1m with h1m₁ h1t
    exact h1m₁.symm
  rw [h1m', freshState_counter] at hne'
  omega

end

end Quiver
