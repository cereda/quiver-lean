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
public import Quiver.Programs
public import Quiver.RichCounter
public import Quiver.Literal
public import Quiver.Counter
public import Quiver.CounterSim

/-!
# The simulation of a counter machine by the literal scheme of the paper

The module `Quiver.Literal` gives the program that the scheme of Section "The
counter machine" produces: the states of the automaton are the instructions of
the machine, and the counters travel in the value of the internal transition
of the instruction the machine is at.  This module proves that the program
simulates the machine: the run of the program on the word of the machine
accepts exactly when the machine accepts.

The proof is organised in layers:

* the names of the variables of the counters, and their distinctness;
* the matching of the patterns of the scheme, which is the test of a case of
  an instruction;
* the evaluation of the terms of the scheme, which is the update of the
  counters;
* the firing of the rules of the scheme, which is the step of the machine;
* the run of the program, which is the computation of the machine.

The conditions the scheme needs from the machine are gathered in the
predicate `QMachine.LiteralWellFormed`.
-/

namespace Quiver

@[expose] public section

/-! ## The decimal representation of a natural number -/

/--
The decimal representation of a natural number: one digit when the number is
smaller than ten, and the representation of the quotient followed by the last
digit otherwise.
-/
theorem toDigits_ten_eq (n : Nat) :
    Nat.toDigits 10 n = if n < 10 then [n.digitChar]
      else Nat.toDigits 10 (n / 10) ++ [(n % 10).digitChar] :=
  Nat.toDigits_eq_ite (b := 10) (by omega)

/--
The number of digits of the decimal representation of a natural number is one
exactly when the number is smaller than ten.
-/
theorem toDigits_ten_length (n : Nat) : (Nat.toDigits 10 n).length = 1 ↔ n < 10 := by
  constructor
  · intro h
    by_cases hn : n < 10
    · exact hn
    · have hne : (Nat.toDigits 10 n).length ≠ 1 := by
        have hrewrite : Nat.toDigits 10 n = Nat.toDigits 10 (n / 10) ++ [(n % 10).digitChar] := by
          rw [toDigits_ten_eq]
          simp only [hn, ↓reduceIte]
        rw [hrewrite]
        simp only [List.length_append, List.length_cons, List.length_nil]
        have hpos : 0 < (Nat.toDigits 10 (n / 10)).length := Nat.length_toDigits_pos
        omega
      exact absurd h hne
  · intro hn
    have hrewrite : Nat.toDigits 10 n = [n.digitChar] := by
      rw [toDigits_ten_eq]
      simp only [hn, ↓reduceIte]
    rw [hrewrite]
    simp

/--
The decimal representation of a natural number determines it.
-/
theorem toDigits_ten_injective : ∀ (a b : Nat),
    Nat.toDigits 10 a = Nat.toDigits 10 b → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      intro b h
      by_cases ha : a < 10
      · by_cases hb : b < 10
        · have hsingle : Nat.toDigits 10 a = [a.digitChar] := by
            rw [toDigits_ten_eq]
            simp only [ha, ↓reduceIte]
          have hsingle' : Nat.toDigits 10 b = [b.digitChar] := by
            rw [toDigits_ten_eq]
            simp only [hb, ↓reduceIte]
          have hdc : a.digitChar = b.digitChar := by
            have hh := congrArg List.head? h
            rw [hsingle, hsingle'] at hh
            simpa using hh
          have hna : a.digitChar.toNat = 48 + a := Nat.toNat_digitChar_of_lt_ten ha
          have hnb : b.digitChar.toNat = 48 + b := Nat.toNat_digitChar_of_lt_ten hb
          have hsum : 48 + a = 48 + b := by rw [← hna, ← hnb, hdc]
          omega
        · exfalso
          have hlen : (Nat.toDigits 10 a).length = (Nat.toDigits 10 b).length := by
            rw [h]
          have hla : (Nat.toDigits 10 a).length = 1 := (toDigits_ten_length a).mpr ha
          have hlb : (Nat.toDigits 10 b).length ≠ 1 := by
            intro hc
            have : b < 10 := (toDigits_ten_length b).mp hc
            omega
          omega
      · by_cases hb : b < 10
        · exfalso
          have hlen : (Nat.toDigits 10 a).length = (Nat.toDigits 10 b).length := by
            rw [h]
          have hla : (Nat.toDigits 10 a).length ≠ 1 := by
            intro hc
            have : a < 10 := (toDigits_ten_length a).mp hc
            omega
          have hlb : (Nat.toDigits 10 b).length = 1 := (toDigits_ten_length b).mpr hb
          omega
        · rw [toDigits_ten_eq a, toDigits_ten_eq b] at h
          simp only [ha, hb, ↓reduceIte] at h
          have hlen : (Nat.toDigits 10 (a / 10)).length = (Nat.toDigits 10 (b / 10)).length := by
            have hh := congrArg List.length h
            simp only [List.length_append, List.length_cons, List.length_nil] at hh
            omega
          have happ := List.append_inj h hlen
          have hrest : Nat.toDigits 10 (a / 10) = Nat.toDigits 10 (b / 10) := happ.1
          have hdig : (a % 10).digitChar = (b % 10).digitChar := by
            have hh := congrArg List.head? happ.2
            simpa using hh
          have hquot : a / 10 = b / 10 :=
            ih (a / 10) (Nat.div_lt_self (by omega) (by omega : 1 < 10)) (b / 10) hrest
          have hmod : a % 10 = b % 10 := by
            have hna : (a % 10).digitChar.toNat = 48 + a % 10 :=
              Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by omega))
            have hnb : (b % 10).digitChar.toNat = 48 + b % 10 :=
              Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by omega))
            have hsum : 48 + a % 10 = 48 + b % 10 := by rw [← hna, ← hnb, hdig]
            omega
          have hdecomp : a = 10 * (a / 10) + a % 10 := (Nat.div_add_mod a 10).symm
          have hdecomp' : b = 10 * (b / 10) + b % 10 := (Nat.div_add_mod b 10).symm
          rw [hdecomp, hdecomp', hquot, hmod]

/--
The decimal representation of a natural number determines it.
-/
theorem toString_injective (a b : Nat) (h : toString a = toString b) : a = b := by
  have h1 : String.ofList (Nat.toDigits 10 a) = String.ofList (Nat.toDigits 10 b) := by
    simpa only [Nat.toString_eq_ofList_toDigits] using h
  exact toDigits_ten_injective a b (String.ofList_inj.mp h1)

/-! ## The names of the variables of the counters -/

/-- The name of the variable of the counter at the given position is the name
of a variable. -/
theorem qcounterVarName_isVar (p : Nat) : (qcounterVarName p).startsWith "$" = true := by
  simp [qcounterVarName]

/-- The name of the variable of the counter at the given position is not the
wildcard. -/
theorem qcounterVarName_ne_underscore (p : Nat) : qcounterVarName p ≠ "_" := by
  intro h
  have h1 : (qcounterVarName p).startsWith "$" = true := qcounterVarName_isVar p
  rw [h] at h1
  have h2 : "_".startsWith "$" = false := by simp
  exact Bool.noConfusion (h1.symm.trans h2)

/--
The name of the variable of the target of the transition is not the name of the
variable of a counter: the names of the counters are the name of the counter
and the decimal representation of its position.
-/
theorem qcounterVarName_ne_next (p : Nat) : qcounterVarName p ≠ "$next" := by
  intro h
  have h1 : "$next".toList = "$c".toList ++ (toString (p + 1)).toList := by
    rw [show qcounterVarName p = "$c" ++ toString (p + 1) from rfl] at h
    rw [← h]
    exact String.toList_append
  have h2 : "$next".toList = ['$', 'n', 'e', 'x', 't'] := by rfl
  have h3 : "$c".toList = ['$', 'c'] := by rfl
  rw [h2, h3] at h1
  rw [List.cons_append] at h1
  have h4 := List.cons.inj h1
  have h5 : 'n' = 'c' := List.cons.inj h4.2 |>.1
  exact absurd h5 (by decide)

/-- The name of the variable of the target of the transition is not the name of
the variable of the counter at the given position. -/
theorem qnext_ne_qcounterVarName (j : Nat) : "$next" ≠ qcounterVarName j :=
  (qcounterVarName_ne_next j).symm

/-- Two counters never share the name of their variable. -/
theorem qcounterVarName_injective {p q : Nat} (h : qcounterVarName p = qcounterVarName q) :
    p = q := by
  have h1 : (qcounterVarName p).toList = (qcounterVarName q).toList := by rw [h]
  have h2 : (toString (p + 1)).toList = (toString (q + 1)).toList := by
    simp only [qcounterVarName, String.toList_append] at h1
    have h3 := List.append_cancel_left h1
    simpa using h3
  have h3 : Nat.toDigits 10 (p + 1) = Nat.toDigits 10 (q + 1) := by
    simpa only [Nat.toString_eq_repr, Nat.toList_repr] using h2
  have h4 : p + 1 = q + 1 := toDigits_ten_injective _ _ h3
  omega

/-- The name of the variable of the counter at the given position is not the
name of the variable of another counter. -/
theorem qcounterVarName_ne {p q : Nat} (h : p ≠ q) : qcounterVarName p ≠ qcounterVarName q := by
  intro he
  exact h (qcounterVarName_injective he)

/-- The names of the variables of the counters, starting at the given
position. -/
def qcounterVarNamesFrom : Nat → Nat → List String
  | _, 0 => []
  | off, n + 1 => qcounterVarName off :: qcounterVarNamesFrom (off + 1) n

/-- The names of the variables of the counters of a machine. -/
def qcounterVarNames (k : Nat) : List String := qcounterVarNamesFrom 0 k

/-- The number of names of the variables of the counters. -/
theorem qcounterVarNamesFrom_length : ∀ (n off : Nat),
    (qcounterVarNamesFrom off n).length = n := by
  intro n
  induction n with
  | zero =>
      intro off
      simp [qcounterVarNamesFrom]
  | succ n ih =>
      intro off
      simp [qcounterVarNamesFrom, ih]

/-- The number of names of the variables of the counters of a machine. -/
theorem qcounterVarNames_length (k : Nat) : (qcounterVarNames k).length = k :=
  qcounterVarNamesFrom_length k 0

/-- The name of the variable of the counter at the given position is in the
list of the names when the counter is one of them. -/
theorem mem_qcounterVarNamesFrom : ∀ (n off : Nat) (x : String),
    x ∈ qcounterVarNamesFrom off n ↔ ∃ j, j < n ∧ x = qcounterVarName (off + j) := by
  intro n
  induction n with
  | zero =>
      intro off x
      constructor
      · intro h
        simp [qcounterVarNamesFrom] at h
      · intro h
        obtain ⟨j, hj, heq⟩ := h
        omega
  | succ n ih =>
      intro off x
      simp only [qcounterVarNamesFrom, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨0, by omega, h⟩
        · obtain ⟨j, hj, rfl⟩ := (ih (off + 1) x).mp h
          refine ⟨j + 1, by omega, ?_⟩
          have hpos : off + 1 + j = off + (j + 1) := by omega
          rw [hpos]
      · rintro ⟨j, hj, rfl⟩
        by_cases h : j = 0
        · subst h
          exact Or.inl rfl
        · refine Or.inr ((ih (off + 1) (qcounterVarName (off + j))).mpr ⟨j - 1, by omega, ?_⟩)
          have hpos : off + 1 + (j - 1) = off + j := by omega
          rw [hpos]

/-- The names of the variables of the counters are all different. -/
theorem qcounterVarNamesFrom_nodup : ∀ (n off : Nat),
    (qcounterVarNamesFrom off n).Nodup := by
  intro n
  induction n with
  | zero =>
      intro off
      simp [qcounterVarNamesFrom]
  | succ n ih =>
      intro off
      simp only [qcounterVarNamesFrom, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨j, hj, heq⟩ :=
          (mem_qcounterVarNamesFrom n (off + 1) _).mp hmem
        have hij : off = off + 1 + j := qcounterVarName_injective heq
        omega
      · exact ih (off + 1)

/-- The names of the variables of the counters of a machine are all different. -/
theorem qcounterVarNames_nodup (k : Nat) : (qcounterVarNames k).Nodup :=
  qcounterVarNamesFrom_nodup k 0

/-- The name of the variable of the counter at the given position is in the
list of the names of the variables of the counters. -/
theorem mem_qcounterVarNames (k : Nat) (p : Nat) (hp : p < k) :
    qcounterVarName p ∈ qcounterVarNames k := by
  rw [qcounterVarNames, mem_qcounterVarNamesFrom]
  refine ⟨p, hp, ?_⟩
  rw [Nat.zero_add]

/-! ## The environment of the counters -/

/--
The environment the matching of the pattern of the counters produces: every
counter is bound to the variable of its position.

The bindings are made in the order the counters are matched, and the
environment keeps the last binding of a name at the front.
-/
def qcounterEnvOnFrom : List Int → Nat → Env → Env
  | [], _, env => env
  | c :: cs, off, env => qcounterEnvOnFrom cs (off + 1) (env.insert (qcounterVarName off) (.int c))

/--
The environment the matching of the pattern of a case produces: every counter
but the tested one is bound to the variable of its position.

The tested counter is not bound: the pattern of the test holds the literal it
is tested against in its place.
-/
def qcounterEnvOnFromExcept : List Int → Nat → Nat → Env → Env
  | [], _, _, env => env
  | c :: cs, off, skip, env =>
      if off = skip then qcounterEnvOnFromExcept cs (off + 1) skip env
      else qcounterEnvOnFromExcept cs (off + 1) skip (env.insert (qcounterVarName off) (.int c))

/-- The counter of a list at the given position. -/
theorem qcounterAt_cons_zero (c : Int) (cs : List Int) : qcounterAt (c :: cs) 0 = c := rfl

/-- The counter of a list at the given position. -/
theorem qcounterAt_cons_succ (c : Int) (cs : List Int) (j : Nat) :
    qcounterAt (c :: cs) (j + 1) = qcounterAt cs j := rfl

/--
The binding of the counters of the environment of the pattern does not change
the binding of a name that is not one of the counters.
-/
theorem qcounterEnvOnFrom_lookup_ne : ∀ (cs : List Int) (off : Nat) (env : Env) (x : String),
    (∀ j, j < cs.length → x ≠ qcounterVarName (off + j)) →
    (qcounterEnvOnFrom cs off env).lookup x = env.lookup x := by
  intro cs
  induction cs with
  | nil =>
      intro off env x hx
      simp [qcounterEnvOnFrom]
  | cons c cs ih =>
      intro off env x hx
      have hne : qcounterVarName off ≠ x := by
        intro heq
        have h1 : x = qcounterVarName (off + 0) := by simpa using heq.symm
        exact hx 0 (by simp) h1
      have hne' : ∀ j, j < cs.length → x ≠ qcounterVarName (off + 1 + j) := by
        intro j hj he
        have hpos : off + 1 + j = off + (j + 1) := by omega
        have h1 : x = qcounterVarName (off + (j + 1)) := by
          rw [← hpos]
          exact he
        exact hx (j + 1) (by simp [hj]) h1
      have h := ih (off + 1) (env.insert (qcounterVarName off) (.int c)) x hne'
      simp only [qcounterEnvOnFrom]
      rw [h]
      rw [Env.lookup_insert_ne_prop env (qcounterVarName off) x (.int c) hne]

/--
The environment of the counters binds the counter at the given position to
its own value.
-/
theorem qcounterEnvOnFrom_lookup : ∀ (cs : List Int) (off : Nat) (env : Env) (j : Nat),
    j < cs.length →
    (qcounterEnvOnFrom cs off env).lookup (qcounterVarName (off + j))
      = some (.int (qcounterAt cs j)) := by
  intro cs
  induction cs with
  | nil =>
      intro off env j hj
      simp at hj
  | cons c cs ih =>
      intro off env j hj
      cases j with
      | zero =>
          have hne : ∀ j', j' < cs.length → qcounterVarName off ≠ qcounterVarName (off + 1 + j') := by
            intro j' hj' he
            have := qcounterVarName_injective he
            omega
          have h := qcounterEnvOnFrom_lookup_ne cs (off + 1)
            (env.insert (qcounterVarName off) (.int c)) (qcounterVarName off) hne
          simp only [qcounterEnvOnFrom]
          have hpos : off + 0 = off := by omega
          rw [hpos]
          rw [h]
          rw [Env.lookup_insert_same]
          simp only [qcounterAt_cons_zero]
      | succ j =>
          have hj' : j < cs.length := by simp at hj; omega
          have hpos : off + 1 + j = off + (j + 1) := by omega
          have h := ih (off + 1) (env.insert (qcounterVarName off) (.int c)) j hj'
          simp only [qcounterEnvOnFrom]
          rw [hpos] at h
          rw [h]
          simp only [qcounterAt_cons_succ]

/--
The binding of the counters of the environment of the pattern of a case does
not change the binding of a name that is not one of the counters.
-/
theorem qcounterEnvOnFromExcept_lookup_ne : ∀ (cs : List Int) (off skip : Nat) (env : Env)
    (x : String),
    (∀ j, j < cs.length → off + j ≠ skip → x ≠ qcounterVarName (off + j)) →
    (qcounterEnvOnFromExcept cs off skip env).lookup x = env.lookup x := by
  intro cs
  induction cs with
  | nil =>
      intro off skip env x hx
      simp [qcounterEnvOnFromExcept]
  | cons c cs ih =>
      intro off skip env x hx
      by_cases hskip : off = skip
      · have hne' : ∀ j, j < cs.length → off + 1 + j ≠ skip → x ≠ qcounterVarName (off + 1 + j) := by
          intro j hj hjskip he
          have hpos : off + 1 + j = off + (j + 1) := by omega
          have h1 : x = qcounterVarName (off + (j + 1)) := by
            rw [← hpos]
            exact he
          exact hx (j + 1) (by simp [hj]) (by omega) h1
        have h := ih (off + 1) skip env x hne'
        simp only [qcounterEnvOnFromExcept]
        rw [ite_eq_left hskip]
        exact h
      · have hne : qcounterVarName off ≠ x := by
          intro heq
          have h1 : x = qcounterVarName (off + 0) := by simpa using heq.symm
          exact hx 0 (by simp) (by omega) h1
        have hne' : ∀ j, j < cs.length → off + 1 + j ≠ skip → x ≠ qcounterVarName (off + 1 + j) := by
          intro j hj hjskip he
          have hpos : off + 1 + j = off + (j + 1) := by omega
          have h1 : x = qcounterVarName (off + (j + 1)) := by
            rw [← hpos]
            exact he
          exact hx (j + 1) (by simp [hj]) (by omega) h1
        have h := ih (off + 1) skip (env.insert (qcounterVarName off) (.int c)) x hne'
        simp only [qcounterEnvOnFromExcept]
        rw [ite_eq_right hskip]
        rw [h]
        rw [Env.lookup_insert_ne_prop env (qcounterVarName off) x (.int c) hne]

/--
The environment of the pattern of a case binds every counter but the tested
one to the variable of its position.
-/
theorem qcounterEnvOnFromExcept_lookup : ∀ (cs : List Int) (off skip : Nat) (env : Env) (j : Nat),
    j < cs.length → off + j ≠ skip →
    (qcounterEnvOnFromExcept cs off skip env).lookup (qcounterVarName (off + j))
      = some (.int (qcounterAt cs j)) := by
  intro cs
  induction cs with
  | nil =>
      intro off skip env j hj
      simp at hj
  | cons c cs ih =>
      intro off skip env j hj hjskip
      by_cases hskip : off = skip
      · cases j with
        | zero =>
            exact absurd hskip (by simpa using hjskip)
        | succ j =>
            have hj' : j < cs.length := by simp at hj; omega
            have hskip' : off + 1 + j ≠ skip := by omega
            have h := ih (off + 1) skip env j hj' hskip'
            simp only [qcounterEnvOnFromExcept]
            rw [ite_eq_left hskip]
            have hpos : off + 1 + j = off + (j + 1) := by omega
            rw [hpos] at h
            rw [h]
            simp only [qcounterAt_cons_succ]
      · cases j with
        | zero =>
            have hne : ∀ j', j' < cs.length → qcounterVarName off ≠ qcounterVarName (off + 1 + j') := by
              intro j' hj' he
              have := qcounterVarName_injective he
              omega
            have hne2 : ∀ j', j' < cs.length → off + 1 + j' ≠ skip →
                qcounterVarName off ≠ qcounterVarName (off + 1 + j') := by
              intro j' hj' hjskip he
              have := qcounterVarName_injective he
              omega
            have h := qcounterEnvOnFromExcept_lookup_ne cs (off + 1) skip
              (env.insert (qcounterVarName off) (.int c)) (qcounterVarName off) hne2
            simp only [qcounterEnvOnFromExcept]
            rw [ite_eq_right hskip]
            have hpos : off + 0 = off := by omega
            rw [hpos]
            rw [h]
            rw [Env.lookup_insert_same]
            simp only [qcounterAt_cons_zero]
        | succ j =>
            have hj' : j < cs.length := by simp at hj; omega
            have hpos : off + 1 + j = off + (j + 1) := by omega
            have hskip' : off + 1 + j ≠ skip := by omega
            have h := ih (off + 1) skip (env.insert (qcounterVarName off) (.int c)) j hj' hskip'
            simp only [qcounterEnvOnFromExcept]
            rw [ite_eq_right hskip]
            rw [hpos] at h
            rw [h]
            simp only [qcounterAt_cons_succ]

/-! ## The matching of the patterns of the counters -/

/-- The length of a list of counters with one more counter at the front. -/
theorem qcounterLength_cons (c : Int) (cs : List Int) :
    (c :: cs).length = cs.length + 1 := by simp

/-- The counter of a list at the position that follows the first one. -/
theorem qcounterAt_cons_succ' (c : Int) (cs : List Int) (m : Nat) :
    qcounterAt (c :: cs) (Nat.succ m) = qcounterAt cs m := rfl

/--
The counter of a list at the position of the tested counter, when the tested
counter is not the first one: the first counter is dropped, and the position
of the tested counter moves one step to the left.
-/
theorem qcounterAt_tail (c : Int) (cs : List Int) (p off : Nat) (h : off + 1 ≤ p) :
    qcounterAt (c :: cs) (p - off) = qcounterAt cs (p - (off + 1)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  have h1 : p - off = Nat.succ m := by
    rw [hm, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.succ_eq_add_one]
  have h2 : p - (off + 1) = m := by
    rw [hm, Nat.add_sub_cancel_left]
  rw [h1, h2]
  rfl

/--
The environment of the pattern of a case, when the tested counter is not the
first one: the first counter is bound to the variable of its position, and the
recursion goes on.
-/
theorem qcounterEnvOnFromExcept_cons (c : Int) (cs : List Int) (off skip : Nat) (env : Env)
    (h : off ≠ skip) :
    qcounterEnvOnFromExcept (c :: cs) off skip env
      = qcounterEnvOnFromExcept cs (off + 1) skip (env.insert (qcounterVarName off) (.int c)) := by
  simp [qcounterEnvOnFromExcept, h]

/--
The environment of the pattern of a case is the environment of the pattern of
the counters when the tested counter is not one of them.
-/
theorem qcounterEnvOnFromExcept_eq : ∀ (cs : List Int) (off skip : Nat) (env : Env),
    (∀ j, j < cs.length → off + j ≠ skip) →
    qcounterEnvOnFromExcept cs off skip env = qcounterEnvOnFrom cs off env := by
  intro cs
  induction cs with
  | nil =>
      intro off skip env h
      rfl
  | cons c cs ih =>
      intro off skip env h
      have h0 : off ≠ skip := by
        intro he
        exact h 0 (by simp) (by omega)
      have h' : ∀ j, j < cs.length → (off + 1) + j ≠ skip := by
        intro j hj hjskip
        have hlen := qcounterLength_cons c cs
        have hj1 : j + 1 < (c :: cs).length := by omega
        exact h (j + 1) hj1 (by omega)
      simp only [qcounterEnvOnFromExcept, qcounterEnvOnFrom]
      rw [ite_eq_right h0]
      rw [ih (off + 1) skip (env.insert (qcounterVarName off) (.int c)) h']

/-- The pattern of no counters is the wildcard. -/
theorem qcounterVarsPatternFrom_zero (off : Nat) :
    qcounterVarsPatternFrom 0 off = .wildcard := rfl

/-- The pattern of one counter is the variable of its position. -/
theorem qcounterVarsPatternFrom_one (off : Nat) :
    qcounterVarsPatternFrom (Nat.succ 0) off = .sym (qcounterVarName off) := rfl

/-- The pattern of several counters is the pair of the variable of the first
counter and the pattern of the others. -/
theorem qcounterVarsPatternFrom_succ (k off : Nat) :
    qcounterVarsPatternFrom (Nat.succ (Nat.succ k)) off
      = .pair (.sym (qcounterVarName off))
        (qcounterVarsPatternFrom (Nat.succ k) (off + 1)) := rfl

/-- The pattern of no counters is the wildcard. -/
theorem qcounterPatternFrom_zero (off p : Nat) (e : Expr) :
    qcounterPatternFrom 0 off p e = .wildcard := rfl

/-- The pattern of one counter is the literal of the test when the counter is
the tested one, and the variable of its position otherwise. -/
theorem qcounterPatternFrom_one (off p : Nat) (e : Expr) :
    qcounterPatternFrom (Nat.succ 0) off p e
      = if p == off then e else .sym (qcounterVarName off) := rfl

/-- The pattern of several counters puts the literal of the test in the place
of the tested counter. -/
theorem qcounterPatternFrom_succ (k off p : Nat) (e : Expr) :
    qcounterPatternFrom (Nat.succ (Nat.succ k)) off p e
      = if p == off then .pair e (qcounterVarsPatternFrom (Nat.succ k) (off + 1))
        else .pair (.sym (qcounterVarName off))
          (qcounterPatternFrom (Nat.succ k) (off + 1) p e) := rfl

/-- The pattern of several counters, when the tested counter is the first
one: the literal of the test takes its place. -/
theorem qcounterPatternFrom_succ_eq (k off p : Nat) (e : Expr) (h : p = off) :
    qcounterPatternFrom (Nat.succ (Nat.succ k)) off p e
      = .pair e (qcounterVarsPatternFrom (Nat.succ k) (off + 1)) := by
  rw [qcounterPatternFrom_succ]
  simp [h]

/-- The pattern of several counters, when the tested counter is not the first
one: the literal of the test is not in the pattern. -/
theorem qcounterPatternFrom_succ_ne (k off p : Nat) (e : Expr) (h : p ≠ off) :
    qcounterPatternFrom (Nat.succ (Nat.succ k)) off p e
      = .pair (.sym (qcounterVarName off))
        (qcounterPatternFrom (Nat.succ k) (off + 1) p e) := by
  rw [qcounterPatternFrom_succ]
  simp [h]

/-- The pattern of one counter, when it is the tested one: the literal of the
test takes its place. -/
theorem qcounterPatternFrom_one_eq (off : Nat) (e : Expr) :
    qcounterPatternFrom (Nat.succ 0) off off e = e := by
  rw [qcounterPatternFrom_one]
  simp

/--
The matching of the pattern of the counters against the value of the counters:
every counter is bound to the variable of its position.

The environment must not bind the variables of the counters yet.
-/
theorem matchTerm_qcounterVarsPatternFrom : ∀ (n : Nat) (cs : List Int) (off : Nat) (env : Env),
    cs.length = n →
    (∀ j, j < cs.length → env.lookup (qcounterVarName (off + j)) = none) →
    matchTerm (qcounterVarsPatternFrom n off) (qcounterValue cs) env
      = some (qcounterEnvOnFrom cs off env) := by
  intro n
  induction n with
  | zero =>
      intro cs off env hlen hfree
      cases cs with
      | nil =>
          rw [qcounterVarsPatternFrom_zero]
          rw [show qcounterValue [] = .int 0 from rfl]
          rw [show matchTerm .wildcard (.int 0) env = some env from rfl]
          rfl
      | cons c cs =>
          have hlen1 := qcounterLength_cons c cs
          omega
  | succ n ih =>
      cases n with
      | zero =>
          intro cs off env hlen hfree
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hfree' : env.lookup (qcounterVarName (off + 0)) = none :=
                    hfree 0 (by simp)
                  have h1 : matchTerm (.sym (qcounterVarName off)) (.int c) env
                      = some (env.insert (qcounterVarName off) (.int c)) :=
                    matchTerm_sym_var_fresh (qcounterVarName off) (.int c) env
                      (qcounterVarName_ne_underscore off) (qcounterVarName_isVar off) hfree'
                  rw [qcounterVarsPatternFrom_one]
                  rw [show qcounterValue [c] = .int c from rfl]
                  rw [h1]
                  rfl
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  omega
      | succ m =>
          intro cs off env hlen hfree
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hlen1 := qcounterLength_cons c ([] : List Int)
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  have hlen' : (d :: cs').length = m + 1 := by omega
                  have hfree0 : env.lookup (qcounterVarName (off + 0)) = none := by
                    have h := hfree 0 (by omega)
                    rwa [Nat.add_zero] at h
                  have h1 : matchTerm (.sym (qcounterVarName off)) (.int c) env
                      = some (env.insert (qcounterVarName off) (.int c)) :=
                    matchTerm_sym_var_fresh (qcounterVarName off) (.int c) env
                      (qcounterVarName_ne_underscore off) (qcounterVarName_isVar off) hfree0
                  have hne : ∀ j, j < (d :: cs').length → qcounterVarName off
                      ≠ qcounterVarName (off + 1 + j) := by
                    intro j hj he
                    have := qcounterVarName_injective he
                    omega
                  have hfree' : ∀ j, j < (d :: cs').length →
                      (env.insert (qcounterVarName off) (.int c)).lookup
                        (qcounterVarName (off + 1 + j)) = none := by
                    intro j hj
                    rw [Env.lookup_insert_ne_prop env (qcounterVarName off)
                      (qcounterVarName (off + 1 + j)) (.int c) (hne j hj)]
                    have h := hfree (j + 1) (by omega)
                    have hpos : off + (j + 1) = off + 1 + j := by omega
                    rw [hpos] at h
                    exact h
                  have h2 := ih (d :: cs') (off + 1)
                    (env.insert (qcounterVarName off) (.int c)) hlen' hfree'
                  rw [qcounterVarsPatternFrom_succ]
                  rw [show qcounterValue (c :: d :: cs')
                    = .pair (.int c) (qcounterValue (d :: cs')) from rfl]
                  rw [matchTerm_pair _ _ _ _ _ _ h1]
                  rw [h2]
                  rfl

/--
The matching of the pattern of the counters of a case against the value of the
counters: the counter the test is made on is matched by the literal of the
test, and the others by the variables of their positions.

The environment must not bind the variables of the counters yet.
-/
theorem matchTerm_qcounterPatternFrom : ∀ (k off p : Nat) (cs : List Int) (n : Int) (env : Env),
    cs.length = k → off ≤ p → p < off + k → qcounterAt cs (p - off) = n →
    (∀ j, j < cs.length → off + j ≠ p → env.lookup (qcounterVarName (off + j)) = none) →
    matchTerm (qcounterPatternFrom k off p (.int n)) (qcounterValue cs) env
      = some (qcounterEnvOnFromExcept cs off p env) := by
  intro k
  induction k with
  | zero =>
      intro off p cs n env hlen hoff hp hval hfree
      omega
  | succ k ih =>
      cases k with
      | zero =>
          intro off p cs n env hlen hoff hp hval hfree
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hp' : p = off := by omega
                  rw [hp'] at hval
                  rw [hp']
                  have hval' : c = n := by
                    simpa [qcounterAt_cons_zero] using hval
                  have hlit : matchTerm (.int n) (.int c) env = some env := by
                    simp [matchTerm, matchInt, hval']
                  rw [qcounterPatternFrom_one_eq off (.int n)]
                  rw [show qcounterValue [c] = .int c from rfl]
                  rw [hlit]
                  rw [show qcounterEnvOnFromExcept [c] off off env
                    = qcounterEnvOnFromExcept [] (off + 1) off env by
                      simp [qcounterEnvOnFromExcept]]
                  rfl
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
      | succ m =>
          intro off p cs n env hlen hoff hp hval hfree
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hlen1 := qcounterLength_cons c ([] : List Int)
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  have hlen' : (d :: cs').length = m + 1 := by omega
                  by_cases hp' : p = off
                  · rw [hp'] at hval
                    rw [hp']
                    have hval' : c = n := by
                      simpa [qcounterAt_cons_zero] using hval
                    have hlit : matchTerm (.int n) (.int c) env = some env := by
                      simp [matchTerm, matchInt, hval']
                    have hfree' : ∀ j, j < (d :: cs').length →
                        env.lookup (qcounterVarName (off + 1 + j)) = none := by
                      intro j hj
                      have h := hfree (j + 1) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      exact h (by omega)
                    have hvars := matchTerm_qcounterVarsPatternFrom (m + 1) (d :: cs') (off + 1)
                      env (by omega) hfree'
                    rw [qcounterPatternFrom_succ_eq (m) off off (.int n) rfl]
                    rw [show qcounterValue (c :: d :: cs')
                      = .pair (.int c) (qcounterValue (d :: cs')) from rfl]
                    rw [matchTerm_pair _ _ _ _ _ _ hlit]
                    rw [hvars]
                    rw [show qcounterEnvOnFromExcept (c :: d :: cs') off off env
                      = qcounterEnvOnFromExcept (d :: cs') (off + 1) off env by
                        simp [qcounterEnvOnFromExcept]]
                    rw [qcounterEnvOnFromExcept_eq (d :: cs') (off + 1) off env (by
                      intro j hj heq
                      omega)]
                  · have hfree0 : env.lookup (qcounterVarName (off + 0)) = none := by
                      have h := hfree 0 (by omega)
                      have hne : off + 0 ≠ p := by omega
                      exact h (by omega)
                    have h1 : matchTerm (.sym (qcounterVarName off)) (.int c) env
                        = some (env.insert (qcounterVarName off) (.int c)) :=
                      matchTerm_sym_var_fresh (qcounterVarName off) (.int c) env
                        (qcounterVarName_ne_underscore off) (qcounterVarName_isVar off) hfree0
                    have hoff' : off + 1 ≤ p := by omega
                    have hp'' : p < (off + 1) + (m + 1) := by omega
                    have hval' : qcounterAt (d :: cs') (p - (off + 1)) = n := by
                      rw [← qcounterAt_tail c (d :: cs') p off hoff']
                      exact hval
                    have hne : ∀ j, j < (d :: cs').length → qcounterVarName off
                        ≠ qcounterVarName (off + 1 + j) := by
                      intro j hj he
                      have := qcounterVarName_injective he
                      omega
                    have hfree' : ∀ j, j < (d :: cs').length → (off + 1) + j ≠ p →
                        (env.insert (qcounterVarName off) (.int c)).lookup
                          (qcounterVarName (off + 1 + j)) = none := by
                      intro j hj hjskip
                      rw [Env.lookup_insert_ne_prop env (qcounterVarName off)
                        (qcounterVarName (off + 1 + j)) (.int c) (hne j hj)]
                      have h := hfree (j + 1) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      exact h (by omega)
                    have h2 := ih (off + 1) p (d :: cs') n
                      (env.insert (qcounterVarName off) (.int c))
                      (by omega) hoff' hp'' hval' hfree'
                    rw [qcounterPatternFrom_succ_ne (m) off p (.int n) hp']
                    rw [show qcounterValue (c :: d :: cs')
                      = .pair (.int c) (qcounterValue (d :: cs')) from rfl]
                    rw [matchTerm_pair _ _ _ _ _ _ h1]
                    rw [h2]
                    rw [qcounterEnvOnFromExcept_cons c (d :: cs') off p env (by omega)]

/-! ## The updates of the counters -/

/-- The change a list of updates makes on the counter at the given position. -/
def qupdatedAt (updates : List QUpdate) (p : Nat) (c : Int) : Int :=
  match qupdateOf updates p with
  | none => c
  | some d => c + d

/-- The counters, with the changes the updates make applied to them. -/
def qupdatedFrom (updates : List QUpdate) (off : Nat) : List Int → List Int
  | [] => []
  | c :: cs => qupdatedAt updates off c :: qupdatedFrom updates (off + 1) cs

/-- The change the updates make on the counter at the given position: the
change of the first update, plus the change of the others. -/
theorem qupdateOf_cons (u : QUpdate) (us : List QUpdate) (p : Nat) :
    (qupdateOf (u :: us) p).getD 0 = (if u.counter = p then u.delta else 0) + (qupdateOf us p).getD 0 := by
  rw [qupdateOf]
  by_cases h : u.counter = p
  · simp [h]
  · simp [h]

/-- The counter, with the change the updates make on it applied to it. -/
theorem qupdatedAt_eq (updates : List QUpdate) (p : Nat) (c : Int) :
    qupdatedAt updates p c = c + (qupdateOf updates p).getD 0 := by
  cases h : qupdateOf updates p with
  | none =>
      simp [qupdatedAt, h]
  | some d =>
      simp [qupdatedAt, h]

/-- The counter of a list, after a change of one of its counters. -/
theorem qcounterAt_qaddAt : ∀ (cs : List Int) (p : Nat) (d : Int) (j : Nat),
    j < cs.length →
    qcounterAt (qaddAt cs p d) j = qcounterAt cs j + (if j = p then d else 0) := by
  intro cs
  induction cs with
  | nil =>
      intro p d j hj
      simp at hj
  | cons c cs ih =>
      intro p d j hj
      cases j with
      | zero =>
          cases p with
          | zero =>
              simp [qaddAt, qcounterAt_cons_zero]
          | succ n =>
              rw [show qaddAt (c :: cs) (Nat.succ n) d = c :: qaddAt cs n d from rfl]
              rw [qcounterAt_cons_zero]
              rw [qcounterAt_cons_zero]
              simp
      | succ j =>
          have hj' : j < cs.length := by simp at hj; omega
          cases p with
          | zero =>
              rw [show qaddAt (c :: cs) 0 d = (c + d) :: cs from rfl]
              rw [qcounterAt_cons_succ']
              rw [qcounterAt_cons_succ']
              simp
          | succ n =>
              rw [show qaddAt (c :: cs) (Nat.succ n) d = c :: qaddAt cs n d from rfl]
              rw [qcounterAt_cons_succ']
              rw [ih n d j hj']
              rw [qcounterAt_cons_succ']
              by_cases h : j = n
              · simp [h]
              · simp [h]

/-- The counter of the counters the updates give, at the given position. -/
theorem qupdatedFrom_at : ∀ (updates : List QUpdate) (off : Nat) (cs : List Int) (j : Nat),
    j < cs.length →
    qcounterAt (qupdatedFrom updates off cs) j
      = qcounterAt cs j + (qupdateOf updates (off + j)).getD 0 := by
  intro updates off cs
  induction cs generalizing off with
  | nil =>
      intro j hj
      simp at hj
  | cons c cs ih =>
      intro j hj
      cases j with
      | zero =>
          rw [show qupdatedFrom updates off (c :: cs)
            = qupdatedAt updates off c :: qupdatedFrom updates (off + 1) cs from rfl]
          rw [qcounterAt_cons_zero]
          rw [qcounterAt_cons_zero]
          rw [qupdatedAt_eq]
          simp [Nat.add_zero]
      | succ j =>
          have hj' : j < cs.length := by simp at hj; omega
          rw [show qupdatedFrom updates off (c :: cs)
            = qupdatedAt updates off c :: qupdatedFrom updates (off + 1) cs from rfl]
          rw [qcounterAt_cons_succ']
          rw [ih (off + 1) j hj']
          rw [qcounterAt_cons_succ]
          have heq : (off + 1) + j = off + (j + 1) := by omega
          rw [heq]

/-- The number of counters the updates give is the number of counters there
were. -/
theorem qupdatedFrom_length : ∀ (updates : List QUpdate) (off : Nat) (cs : List Int),
    (qupdatedFrom updates off cs).length = cs.length := by
  intro updates off cs
  induction cs generalizing off with
  | nil => rfl
  | cons c cs ih => simp [qupdatedFrom, ih]

/-- The number of counters the updates give is the number of counters there
were. -/
theorem qaddAt_length : ∀ (cs : List Int) (p : Nat) (d : Int),
    (qaddAt cs p d).length = cs.length := by
  intro cs
  induction cs with
  | nil => intro p d; rfl
  | cons c cs ih => intro p d; cases p <;> simp [qaddAt, ih]

/-- The number of counters the updates give is the number of counters there
were. -/
theorem qapplyUpdates_length : ∀ (updates : List QUpdate) (cs : List Int),
    (qapplyUpdates updates cs).length = cs.length := by
  intro updates
  induction updates with
  | nil => intro cs; rfl
  | cons u us ih => intro cs; simp [qapplyUpdates, ih, qaddAt_length]

/-- The counter of the counters the updates give, at the given position. -/
theorem qapplyUpdates_at : ∀ (updates : List QUpdate) (cs : List Int) (j : Nat),
    j < cs.length →
    qcounterAt (qapplyUpdates updates cs) j
      = qcounterAt cs j + (qupdateOf updates j).getD 0 := by
  intro updates
  induction updates with
  | nil =>
      intro cs j hj
      simp [qapplyUpdates, qupdateOf]
  | cons u us ih =>
      intro cs j hj
      rw [qapplyUpdates]
      rw [ih (qaddAt cs u.counter u.delta) j (by rw [qaddAt_length]; exact hj)]
      rw [qcounterAt_qaddAt cs u.counter u.delta j hj]
      rw [qupdateOf_cons]
      by_cases h : u.counter = j
      · simp [h]
        omega
      · simp [h]
        omega

/-- Two lists of counters that agree at every position are the same list. -/
theorem list_eq_of_qcounterAt : ∀ (l₁ l₂ : List Int),
    l₁.length = l₂.length →
    (∀ j, j < l₁.length → j < l₂.length → qcounterAt l₁ j = qcounterAt l₂ j) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ hlen h
      cases l₂ with
      | nil => rfl
      | cons b l₂ => simp at hlen
  | cons a l₁ ih =>
      intro l₂ hlen h
      cases l₂ with
      | nil => simp at hlen
      | cons b l₂ =>
          have hlen' : l₁.length = l₂.length := by simp at hlen; omega
          have h0 : qcounterAt (a :: l₁) 0 = qcounterAt (b :: l₂) 0 := h 0 (by simp) (by simp)
          simp only [qcounterAt_cons_zero] at h0
          have htail : l₁ = l₂ := ih l₂ hlen' (fun j hj hj' =>
            h (j + 1) (by simp [hj]) (by simp [hj']))
          rw [h0, htail]

/-- The counters the updates give are the counters the machine goes to. -/
theorem qupdatedFrom_eq : ∀ (updates : List QUpdate) (cs : List Int),
    qupdatedFrom updates 0 cs = qapplyUpdates updates cs := by
  intro updates cs
  refine list_eq_of_qcounterAt _ _ ?_ ?_
  · exact (qupdatedFrom_length updates 0 cs).trans (qapplyUpdates_length updates cs).symm
  · intro j hj hj'
    have hlen1 := qupdatedFrom_length updates 0 cs
    have hlen2 := qapplyUpdates_length updates cs
    have hj1 : j < cs.length := by omega
    have hj2 : j < cs.length := by omega
    rw [qupdatedFrom_at updates 0 cs j hj1]
    rw [qapplyUpdates_at updates cs j hj2]
    congr 1
    rw [Nat.zero_add]

/-! ## The evaluation of the terms of the scheme -/

/-- The number a test is made against, when it is one against a number. -/
def qtestLiteral : QTest → Option Int
  | .is n => some n
  | .other => none

/-- The evaluation of a difference. -/
theorem evalExpr_minus (f : Nat) (l r : Expr) (env : Env) (st : String) (m : Automaton)
    (hf : 1 ≤ f) (n1 n2 : Int) (m1 m2 : Automaton) (tr1 tr2 : Trace)
    (hl : evalExpr (f - 1) l env st m = some (.int n1, m1, tr1))
    (hr : evalExpr (f - 1) r env st m1 = some (.int n2, m2, tr2)) :
    evalExpr f (.minus l r) env st m = some (.int (n1 - n2), m2, tr1 ++ tr2) := by
  cases f with
  | zero => omega
  | succ f =>
      simp only [Nat.succ_sub_one] at hl hr
      simp [evalExpr, hl, hr, Value.asInt]

/--
The evaluation of the expression of a counter, when the counter is bound in the
environment: the value of the counter, changed as the updates require.
-/
theorem eval_qcounterUpdateExprFrom_var : ∀ (f : Nat) (updates : List QUpdate) (p : Nat)
    (test : QTest) (c : Int) (env : Env) (st : String) (m : Automaton),
    2 ≤ f →
    env.lookup (qcounterVarName p) = some (.int c) →
    evalExpr f (qcounterUpdateExprFrom updates p none test) env st m
      = some (.int (c + (qupdateOf updates p).getD 0), m, []) := by
  intro f updates p test c env st m hf hlookup
  cases h : qupdateOf updates p with
  | none =>
      have he : qcounterUpdateExprFrom updates p none test = .sym (qcounterVarName p) := by
        cases test <;> simp [qcounterUpdateExprFrom, qcounterVar, h]
      rw [he]
      rw [evalExpr_sym_lookup f _ _ _ _ (by omega) _ hlookup]
      simp
  | some d =>
      by_cases hd : d < 0
      · have he : qcounterUpdateExprFrom updates p none test
          = .minus (.sym (qcounterVarName p)) (.int (-d)) := by
          cases test <;> simp [qcounterUpdateExprFrom, qcounterVar, h, hd]
        rw [he]
        have h1 : evalExpr (f - 1) (.sym (qcounterVarName p)) env st m
            = some (.int c, m, []) := evalExpr_sym_lookup (f - 1) _ _ _ _ (by omega) _ hlookup
        have h2 : evalExpr (f - 1) (.int (-d)) env st m
            = some (.int (-d), m, []) := evalExpr_int (f - 1) _ _ _ _ (by omega)
        have hp := evalExpr_minus f (.sym (qcounterVarName p)) (.int (-d)) env st m (by omega)
          c (-d) m m [] [] h1 h2
        rw [hp]
        simp
      · have he : qcounterUpdateExprFrom updates p none test
          = .plus (.sym (qcounterVarName p)) (.int d) := by
          cases test <;> simp [qcounterUpdateExprFrom, qcounterVar, h, hd]
        rw [he]
        have h1 : evalExpr (f - 1) (.sym (qcounterVarName p)) env st m
            = some (.int c, m, []) := evalExpr_sym_lookup (f - 1) _ _ _ _ (by omega) _ hlookup
        have h2 : evalExpr (f - 1) (.int d) env st m
            = some (.int d, m, []) := evalExpr_int (f - 1) _ _ _ _ (by omega)
        have hp := evalExpr_plus f (.sym (qcounterVarName p)) (.int d) env st m (by omega)
          c d m m [] [] h1 h2
        rw [hp]
        simp

/--
The evaluation of the expression of a counter, when the counter is the one the
test is made on: the number the test is made against, changed as the updates
require.
-/
theorem eval_qcounterUpdateExprFrom_lit : ∀ (f : Nat) (updates : List QUpdate) (p : Nat)
    (n : Int) (env : Env) (st : String) (m : Automaton),
    2 ≤ f →
    evalExpr f (qcounterUpdateExprFrom updates p (some p) (.is n)) env st m
      = some (.int (n + (qupdateOf updates p).getD 0), m, []) := by
  intro f updates p n env st m hf
  cases h : qupdateOf updates p with
  | none =>
      have he : qcounterUpdateExprFrom updates p (some p) (.is n) = .int n := by
        simp [qcounterUpdateExprFrom, h]
      rw [he]
      rw [evalExpr_int f n env st m (by omega)]
      simp
  | some d =>
      by_cases hd : d < 0
      · have he : qcounterUpdateExprFrom updates p (some p) (.is n)
          = .minus (.int n) (.int (-d)) := by
          simp [qcounterUpdateExprFrom, h, hd]
        rw [he]
        have h1 : evalExpr (f - 1) (.int n) env st m
            = some (.int n, m, []) := evalExpr_int (f - 1) _ _ _ _ (by omega)
        have h2 : evalExpr (f - 1) (.int (-d)) env st m
            = some (.int (-d), m, []) := evalExpr_int (f - 1) _ _ _ _ (by omega)
        have hp := evalExpr_minus f (.int n) (.int (-d)) env st m (by omega)
          n (-d) m m [] [] h1 h2
        rw [hp]
        simp
      · have he : qcounterUpdateExprFrom updates p (some p) (.is n)
          = .plus (.int n) (.int d) := by
          simp [qcounterUpdateExprFrom, h, hd]
        rw [he]
        have h1 : evalExpr (f - 1) (.int n) env st m
            = some (.int n, m, []) := evalExpr_int (f - 1) _ _ _ _ (by omega)
        have h2 : evalExpr (f - 1) (.int d) env st m
            = some (.int d, m, []) := evalExpr_int (f - 1) _ _ _ _ (by omega)
        have hp := evalExpr_plus f (.int n) (.int d) env st m (by omega)
          n d m m [] [] h1 h2
        rw [hp]
        simp

/--
The evaluation of the expression of the value of the counters, when no counter
is tested: the value of the counters, changed as the updates require.

The fuel of the evaluation is `f + k + 3`: the expression is a chain of pairs,
and every level of the chain consumes one unit of it.
-/
theorem eval_qcounterValueExprFrom_none : ∀ (k off : Nat) (f : Nat) (updates : List QUpdate)
    (test : QTest) (cs : List Int) (env : Env) (st : String) (m : Automaton),
    cs.length = k →
    (∀ j, j < k → env.lookup (qcounterVarName (off + j)) = some (.int (qcounterAt cs j))) →
    evalExpr (f + k + 4) (qcounterValueExprFrom k off updates none test) env st m
      = some (qcounterValue (qupdatedFrom updates off cs), m, []) := by
  intro k
  induction k with
  | zero =>
      intro off f updates test cs env st m hlen henv
      cases cs with
      | nil =>
          rw [show qcounterValueExprFrom 0 off updates none test = .int 0 from rfl]
          have h2 := evalExpr_int (f + 0 + 4) 0 env st m (by omega)
          rw [h2]
          rfl
      | cons c cs =>
          have := hlen
          simp at this
  | succ k ih =>
      intro off f updates test cs env st m hlen henv
      cases cs with
      | nil =>
          have := hlen
          simp at this
      | cons c cs' =>
          cases k with
          | zero =>
              cases cs' with
              | nil =>
                  rw [show qcounterValueExprFrom (Nat.succ 0) off updates none test
                      = qcounterUpdateExprFrom updates off none test from rfl]
                  have hlookup : env.lookup (qcounterVarName off) = some (.int c) := by
                    have h := henv 0 (by simp)
                    simpa [qcounterAt_cons_zero] using h
                  have heval := eval_qcounterUpdateExprFrom_var (f + 1 + 4) updates off test c
                    env st m (by omega) hlookup
                  have hq : qupdatedAt updates off c = c + (qupdateOf updates off).getD 0 :=
                    qupdatedAt_eq updates off c
                  have hval : qcounterValue (qupdatedFrom updates off [c])
                      = .int (c + (qupdateOf updates off).getD 0) := by
                    rw [show qupdatedFrom updates off [c] = qupdatedAt updates off c :: [] from rfl]
                    rw [hq]
                    rfl
                  rw [heval]
                  rw [hval]
              | cons d ds =>
                  have := hlen
                  simp at this
          | succ k' =>
              cases cs' with
              | nil =>
                  have := hlen
                  simp at this
              | cons d ds =>
                  have hlen' : (d :: ds).length = k' + 1 := by
                    have h1 := qcounterLength_cons c (d :: ds)
                    have h2 := qcounterLength_cons d ds
                    omega
                  have henv' : ∀ j, j < k' + 1 → env.lookup (qcounterVarName (off + 1 + j))
                    = some (.int (qcounterAt (d :: ds) j)) := by
                    intro j hj
                    have h := henv (j + 1) (by omega)
                    have hpos : off + (j + 1) = off + 1 + j := by omega
                    rw [hpos] at h
                    simpa [qcounterAt_cons_succ'] using h
                  have hrest := ih (off + 1) f updates test (d :: ds) env st m hlen' henv'
                  have hlookup : env.lookup (qcounterVarName off) = some (.int c) := by
                    have h := henv 0 (by simp)
                    simpa [qcounterAt_cons_zero] using h
                  have heval : evalExpr ((f + (Nat.succ (Nat.succ k')) + 4) - 1)
                      (qcounterUpdateExprFrom updates off none test) env st m
                      = some (.int (c + (qupdateOf updates off).getD 0), m, []) :=
                    eval_qcounterUpdateExprFrom_var _ updates off test c env st m (by omega) hlookup
                  have hrest' : evalExpr ((f + (Nat.succ (Nat.succ k')) + 4) - 1)
                      (qcounterValueExprFrom (Nat.succ k') (off + 1) updates none test) env st m
                      = some (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds)), m, []) := by
                    have hfuel : (f + (Nat.succ (Nat.succ k')) + 4) - 1 = f + (k' + 1) + 4 := by omega
                    rw [hfuel]
                    exact hrest
                  have hq : qupdatedAt updates off c = c + (qupdateOf updates off).getD 0 :=
                    qupdatedAt_eq updates off c
                  have hval : qcounterValue (qupdatedFrom updates off (c :: d :: ds))
                      = .pair (.int (c + (qupdateOf updates off).getD 0))
                        (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds))) := by
                    rw [show qupdatedFrom updates off (c :: d :: ds)
                      = qupdatedAt updates off c :: qupdatedFrom updates (off + 1) (d :: ds) from rfl]
                    rw [hq]
                    rfl
                  rw [show qcounterValueExprFrom (Nat.succ (Nat.succ k')) off updates none test
                    = .pair (qcounterUpdateExprFrom updates off none test)
                      (qcounterValueExprFrom (Nat.succ k') (off + 1) updates none test) from rfl]
                  have hpair := evalExpr_pair (f + (Nat.succ (Nat.succ k')) + 4)
                    (qcounterUpdateExprFrom updates off none test)
                    (qcounterValueExprFrom (Nat.succ k') (off + 1) updates none test)
                    env st m (by omega)
                    (.int (c + (qupdateOf updates off).getD 0))
                    (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds))) m m [] []
                    (by rw [heval]) (by rw [hrest'])
                  rw [hpair]
                  rw [hval]
                  simp

/-- The expression of a counter is the variable of the counter, when the counter
is not the one the test is made on. -/
theorem qcounterUpdateExprFrom_var_of_ne (updates : List QUpdate) (p t : Nat) (test : QTest)
    (h : p ≠ t) :
    qcounterUpdateExprFrom updates p (some t) test = qcounterUpdateExprFrom updates p none test := by
  cases test <;> simp [qcounterUpdateExprFrom, qcounterVar, h]

/-- The tested counter is gone when it is the head of the counters. -/
theorem qtailTested_eq (off : Nat) : qtailTested off (some off) = none := by
  simp [qtailTested]

/-- The tested counter is still there when it is not the head of the counters. -/
theorem qtailTested_ne (off t : Nat) (h : off ≠ t) : qtailTested off (some t) = some t := by
  have hne : t ≠ off := by omega
  simp [qtailTested, hne]

/--
The evaluation of the expression of the value of the counters, when one counter
is tested: the value of the counters, changed as the updates require.

The fuel of the evaluation is `f + k + 3`: the expression is a chain of pairs,
and every level of the chain consumes one unit of it.
-/
theorem eval_qcounterValueExprFrom_some : ∀ (k off : Nat) (f : Nat) (updates : List QUpdate)
    (t : Nat) (n : Int) (cs : List Int) (env : Env) (st : String) (m : Automaton),
    cs.length = k →
    off ≤ t → t < off + k →
    qcounterAt cs (t - off) = n →
    (∀ j, j < k → off + j ≠ t → env.lookup (qcounterVarName (off + j)) = some (.int (qcounterAt cs j))) →
    evalExpr (f + k + 4) (qcounterValueExprFrom k off updates (some t) (.is n)) env st m
      = some (qcounterValue (qupdatedFrom updates off cs), m, []) := by
  intro k
  induction k with
  | zero =>
      intro off f updates t n cs env st m hlen hoff ht hval henv
      cases cs with
      | nil =>
          omega
      | cons c cs =>
          have := hlen
          simp at this
  | succ k ih =>
      intro off f updates t n cs env st m hlen hoff ht hval henv
      cases cs with
      | nil =>
          have := hlen
          simp at this
      | cons c cs' =>
          cases k with
          | zero =>
              cases cs' with
              | nil =>
                  have ht' : t = off := by omega
                  rw [ht'] at hval
                  rw [ht']
                  rw [show qcounterValueExprFrom (Nat.succ 0) off updates (some off) (.is n)
                      = qcounterUpdateExprFrom updates off (some off) (.is n) from rfl]
                  have hcn : c = n := by
                    simpa [qcounterAt_cons_zero] using hval
                  have heval := eval_qcounterUpdateExprFrom_lit (f + (Nat.succ 0) + 4) updates off n
                    env st m (by omega)
                  have hq : qupdatedAt updates off c = c + (qupdateOf updates off).getD 0 :=
                    qupdatedAt_eq updates off c
                  have hval' : qcounterValue (qupdatedFrom updates off [c])
                      = .int (n + (qupdateOf updates off).getD 0) := by
                    rw [show qupdatedFrom updates off [c] = qupdatedAt updates off c :: [] from rfl]
                    rw [hq, hcn]
                    rfl
                  rw [heval]
                  rw [hval']
              | cons d ds =>
                  have := hlen
                  simp at this
          | succ k' =>
              cases cs' with
              | nil =>
                  have := hlen
                  simp at this
              | cons d ds =>
                  have hlen' : (d :: ds).length = k' + 1 := by
                    have h1 := qcounterLength_cons c (d :: ds)
                    have h2 := qcounterLength_cons d ds
                    omega
                  by_cases hoff' : off = t
                  · have ht' : t = off := hoff'.symm
                    rw [ht'] at hval
                    rw [ht']
                    rw [show qcounterValueExprFrom (Nat.succ (Nat.succ k')) off updates (some off) (.is n)
                      = .pair (qcounterUpdateExprFrom updates off (some off) (.is n))
                        (qcounterValueExprFrom (Nat.succ k') (off + 1) updates (qtailTested off (some off)) (.is n)) from rfl]
                    rw [show qtailTested off (some off) = none from qtailTested_eq off]
                    have heval : evalExpr ((f + (Nat.succ (Nat.succ k')) + 4) - 1)
                        (qcounterUpdateExprFrom updates off (some off) (.is n)) env st m
                        = some (.int (n + (qupdateOf updates off).getD 0), m, []) := by
                      have heval' := eval_qcounterUpdateExprFrom_lit
                        ((f + (Nat.succ (Nat.succ k')) + 4) - 1) updates off n env st m (by omega)
                      exact heval'
                    have henv'' : ∀ j, j < k' + 1 → env.lookup (qcounterVarName (off + 1 + j))
                        = some (.int (qcounterAt (d :: ds) j)) := by
                      intro j hj
                      have h := henv (j + 1) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      have hne : off + 1 + j ≠ off := by omega
                      simpa [qcounterAt_cons_succ'] using h (by omega)
                    have hrest := eval_qcounterValueExprFrom_none (k' + 1) (off + 1) f updates
                      (.is n) (d :: ds) env st m hlen' henv''
                    have hrest' : evalExpr ((f + (Nat.succ (Nat.succ k')) + 4) - 1)
                        (qcounterValueExprFrom (Nat.succ k') (off + 1) updates none (.is n)) env st m
                        = some (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds)), m, []) := by
                      have hfuel : (f + (Nat.succ (Nat.succ k')) + 4) - 1 = f + (k' + 1) + 4 := by omega
                      rw [hfuel]
                      exact hrest
                    have hn : c = n := by
                      simpa [qcounterAt_cons_zero] using hval
                    have hq : qupdatedAt updates off c = c + (qupdateOf updates off).getD 0 :=
                      qupdatedAt_eq updates off c
                    have hval' : qcounterValue (qupdatedFrom updates off (c :: d :: ds))
                        = .pair (.int (n + (qupdateOf updates off).getD 0))
                          (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds))) := by
                      rw [show qupdatedFrom updates off (c :: d :: ds)
                        = qupdatedAt updates off c :: qupdatedFrom updates (off + 1) (d :: ds) from rfl]
                      rw [hq, hn]
                      rfl
                    have hpair := evalExpr_pair (f + (Nat.succ (Nat.succ k')) + 4)
                      (qcounterUpdateExprFrom updates off (some off) (.is n))
                      (qcounterValueExprFrom (Nat.succ k') (off + 1) updates none (.is n))
                      env st m (by omega)
                      (.int (n + (qupdateOf updates off).getD 0))
                      (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds))) m m [] []
                      (by rw [heval]) (by rw [hrest'])
                    rw [hpair]
                    rw [hval']
                    simp
                  · rw [show qcounterValueExprFrom (Nat.succ (Nat.succ k')) off updates (some t) (.is n)
                      = .pair (qcounterUpdateExprFrom updates off (some t) (.is n))
                        (qcounterValueExprFrom (Nat.succ k') (off + 1) updates (qtailTested off (some t)) (.is n)) from rfl]
                    rw [show qtailTested off (some t) = some t from qtailTested_ne off t hoff']
                    have hvar : qcounterUpdateExprFrom updates off (some t) (.is n)
                        = qcounterUpdateExprFrom updates off none (.is n) :=
                      qcounterUpdateExprFrom_var_of_ne updates off t (.is n) (by omega)
                    have hlookup : env.lookup (qcounterVarName off) = some (.int c) := by
                      have h := henv 0 (by simp)
                      have hne : off + 0 ≠ t := by omega
                      simpa [qcounterAt_cons_zero] using h (by omega)
                    have heval : evalExpr ((f + (Nat.succ (Nat.succ k')) + 4) - 1)
                        (qcounterUpdateExprFrom updates off (some t) (.is n)) env st m
                        = some (.int (c + (qupdateOf updates off).getD 0), m, []) := by
                      rw [hvar]
                      exact eval_qcounterUpdateExprFrom_var
                        ((f + (Nat.succ (Nat.succ k')) + 4) - 1) updates off (.is n) c env st m
                        (by omega) hlookup
                    have henv'' : ∀ j, j < k' + 1 → off + 1 + j ≠ t →
                        env.lookup (qcounterVarName (off + 1 + j)) = some (.int (qcounterAt (d :: ds) j)) := by
                      intro j hj hne
                      have hne' : off + (j + 1) ≠ t := by omega
                      have h := henv (j + 1) (by omega) hne'
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      simpa [qcounterAt_cons_succ'] using h
                    have htailval : qcounterAt (d :: ds) (t - (off + 1)) = n := by
                      have h := qcounterAt_tail c (d :: ds) t off (by omega)
                      rw [← h]
                      exact hval
                    have hrest := ih (off + 1) f updates t n (d :: ds) env st m hlen'
                      (by omega) (by omega) htailval henv''
                    have hrest' : evalExpr ((f + (Nat.succ (Nat.succ k')) + 4) - 1)
                        (qcounterValueExprFrom (Nat.succ k') (off + 1) updates (some t) (.is n)) env st m
                        = some (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds)), m, []) := by
                      have hfuel : (f + (Nat.succ (Nat.succ k')) + 4) - 1 = f + (k' + 1) + 4 := by omega
                      rw [hfuel]
                      exact hrest
                    have hq : qupdatedAt updates off c = c + (qupdateOf updates off).getD 0 :=
                      qupdatedAt_eq updates off c
                    have hval' : qcounterValue (qupdatedFrom updates off (c :: d :: ds))
                        = .pair (.int (c + (qupdateOf updates off).getD 0))
                          (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds))) := by
                      rw [show qupdatedFrom updates off (c :: d :: ds)
                        = qupdatedAt updates off c :: qupdatedFrom updates (off + 1) (d :: ds) from rfl]
                      rw [hq]
                      rfl
                    have hpair := evalExpr_pair (f + (Nat.succ (Nat.succ k')) + 4)
                      (qcounterUpdateExprFrom updates off (some t) (.is n))
                      (qcounterValueExprFrom (Nat.succ k') (off + 1) updates (some t) (.is n))
                      env st m (by omega)
                      (.int (c + (qupdateOf updates off).getD 0))
                      (qcounterValue (qupdatedFrom updates (off + 1) (d :: ds))) m m [] []
                      (by rw [heval]) (by rw [hrest'])
                    rw [hpair]
                    rw [hval']
                    simp

/-- The matching of a pair fails when the matching of its second half fails. -/
theorem matchTerm_pair_none' (l r : Expr) (a b : Value) (env env2 : Env)
    (h1 : matchTerm l a env = some env2) (h2 : matchTerm r b env2 = none) :
    matchTerm (.pair l r) (.pair a b) env = none := by
  simp only [matchTerm]
  simp [h1, h2]

/--
The matching of the pattern of the counters of a case fails when the test of
the case does not hold: the counter the test is made on is matched by the
literal of the test, and the two are different.
-/
theorem matchTerm_qcounterPatternFrom_none : ∀ (k off p : Nat) (cs : List Int) (n : Int) (env : Env),
    cs.length = k → off ≤ p → p < off + k → qcounterAt cs (p - off) ≠ n →
    matchTerm (qcounterPatternFrom k off p (.int n)) (qcounterValue cs) env = none := by
  intro k
  induction k with
  | zero =>
      intro off p cs n env hlen hoff hp hne
      omega
  | succ k ih =>
      intro off p cs n env hlen hoff hp hne
      cases cs with
      | nil =>
          have := hlen
          simp at this
      | cons c cs' =>
          cases k with
          | zero =>
              cases cs' with
              | nil =>
                  have hp' : p = off := by omega
                  rw [hp'] at hne
                  rw [hp']
                  have hne' : c ≠ n := by simpa [qcounterAt_cons_zero] using hne
                  have hne'' : n ≠ c := by
                    intro heq
                    exact hne' heq.symm
                  rw [qcounterPatternFrom_one_eq off (.int n)]
                  rw [show qcounterValue [c] = .int c from rfl]
                  simp [matchTerm, matchInt, hne'']
              | cons d ds =>
                  have := hlen
                  simp at this
          | succ k' =>
              cases cs' with
              | nil =>
                  have := hlen
                  simp at this
              | cons d ds =>
                  have hlen' : (d :: ds).length = k' + 1 := by
                    have h1 := qcounterLength_cons c (d :: ds)
                    have h2 := qcounterLength_cons d ds
                    omega
                  by_cases hp' : p = off
                  · rw [hp'] at hne
                    rw [hp']
                    have hne' : c ≠ n := by simpa [qcounterAt_cons_zero] using hne
                    have hne'' : n ≠ c := by
                      intro heq
                      exact hne' heq.symm
                    rw [qcounterPatternFrom_succ_eq k' off off (.int n) rfl]
                    rw [show qcounterValue (c :: d :: ds)
                      = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                    have hlit : matchTerm (.int n) (.int c) env = none := by
                      simp [matchTerm, matchInt, hne'']
                    exact matchTerm_pair_none _ _ _ _ _ hlit
                  · rw [qcounterPatternFrom_succ_ne k' off p (.int n) hp']
                    rw [show qcounterValue (c :: d :: ds)
                      = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                    cases hmatch : matchTerm (.sym (qcounterVarName off)) (.int c) env with
                    | none =>
                        exact matchTerm_pair_none _ _ _ _ _ hmatch
                    | some env2 =>
                        have hoff' : off + 1 ≤ p := by omega
                        have hp'' : p < (off + 1) + (k' + 1) := by omega
                        have hne' : qcounterAt (d :: ds) (p - (off + 1)) ≠ n := by
                          intro heq
                          have h := qcounterAt_tail c (d :: ds) p off hoff'
                          rw [h] at hne
                          exact hne heq
                        have htail := ih (off + 1) p (d :: ds) n env2 hlen' hoff' hp'' hne'
                        exact matchTerm_pair_none' _ _ _ _ _ _ hmatch htail

/--
The evaluation of the expression of the value of the counters of a case, when
the case tests a counter against a number.
-/
theorem eval_qcaseValueExpr_is (k p : Nat) (n : Int) (updates : List QUpdate)
    (cs : List Int) (env : Env) (st : String) (m : Automaton) (b : Budget)
    (hlen : cs.length = k) (hp : p < k)
    (hval : qcounterAt cs p = n)
    (henv : ∀ j, j < k → j ≠ p → env.lookup (qcounterVarName j) = some (.int (qcounterAt cs j)))
    (hfuel : k + 4 ≤ b.evalFuel) :
    eval (qcaseValueExpr k p (.is n) updates) env st m b
      = some (qcounterValue (qupdatedFrom updates 0 cs), m, []) := by
  have h1 : qcaseValueExpr k p (.is n) updates
      = qcounterValueExprFrom k 0 updates (some p) (.is n) := rfl
  rw [h1]
  have henv' : ∀ j, j < k → 0 + j ≠ p →
      env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj hne
    simpa using henv j hj (by simpa using hne)
  have hval' : qcounterAt cs (p - 0) = n := by simpa using hval
  have h := eval_qcounterValueExprFrom_some k 0 (b.evalFuel - k - 4) updates p n cs env st m
    hlen (by omega) (by omega) hval' henv'
  rw [show (b.evalFuel - k - 4) + k + 4 = b.evalFuel by omega] at h
  simpa only [eval] using h

/--
The evaluation of the expression of the value of the counters of a case, when
the case is the fallback of its instruction.
-/
theorem eval_qcaseValueExpr_other (k p : Nat) (updates : List QUpdate)
    (cs : List Int) (env : Env) (st : String) (m : Automaton) (b : Budget)
    (hlen : cs.length = k)
    (henv : ∀ j, j < k → env.lookup (qcounterVarName j) = some (.int (qcounterAt cs j)))
    (hfuel : k + 4 ≤ b.evalFuel) :
    eval (qcaseValueExpr k p (.other) updates) env st m b
      = some (qcounterValue (qupdatedFrom updates 0 cs), m, []) := by
  have h1 : qcaseValueExpr k p (.other) updates
      = qcounterValueExprFrom k 0 updates none (.other) := rfl
  rw [h1]
  have henv' : ∀ j, j < k →
      env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj
    simpa using henv j hj
  have h := eval_qcounterValueExprFrom_none k 0 (b.evalFuel - k - 4) updates (.other) cs env st m
    hlen henv'
  rw [show (b.evalFuel - k - 4) + k + 4 = b.evalFuel by omega] at h
  simpa only [eval] using h

/-! ## The well-formedness of the machine for the literal scheme -/

/--
A name is a plain name when it is neither the wildcard, nor the name of a
variable, nor the name of a set variable.

The rules of the scheme use the name of an instruction as a literal symbol, so
the name of an instruction must be a plain one.
-/
def qplainNameB (name : String) : Bool :=
  !(name == "_") && !(name.startsWith "$") && !(name.startsWith "%")

/-- The names of a list are all different. -/
def qdistinctNamesB : List String → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && qdistinctNamesB xs

/--
The instructions of a machine are named after the scheme when their names are
plain, all different, and none of them is the name of the loading state or of
the halting states.

The name of the loading state is excluded because the rules of the loading
phase use it, and the names of the halting states are excluded because the run
comes to rest in them.
-/
def QMachine.NamesOkB (M : QMachine) : Bool :=
  qdistinctNamesB M.states &&
    M.instrs.all fun i => qplainNameB i.name &&
      decide (i.name != qloadName) && decide (i.name != acceptName) &&
      decide (i.name != rejectName)

/--
The conditions the scheme of the paper needs from the machine: the machine
is well formed, and its instructions are named after the scheme.
-/
def QMachine.LiteralWellFormedB (M : QMachine) : Bool :=
  QMachine.WellFormedB M && QMachine.NamesOkB M

/--
The conditions the scheme of the paper needs from the machine: the machine
is well formed, and its instructions are named after the scheme.
-/
def QMachine.LiteralWellFormed (M : QMachine) : Prop :=
  QMachine.LiteralWellFormedB M = true

/-- A machine that is well formed for the literal scheme is well formed. -/
theorem QMachine.literalWellFormed_wellFormed (M : QMachine) (h : M.LiteralWellFormed) :
    M.WellFormed := by
  have h1 : QMachine.WellFormedB M = true := by
    simp only [QMachine.LiteralWellFormed, QMachine.LiteralWellFormedB,
      Bool.and_eq_true] at h
    exact h.1
  exact h1

/-- A machine that is well formed for the literal scheme has named instructions. -/
theorem QMachine.literalWellFormed_namesOk (M : QMachine) (h : M.LiteralWellFormed) :
    QMachine.NamesOkB M = true := by
  simp only [QMachine.LiteralWellFormed, QMachine.LiteralWellFormedB,
    Bool.and_eq_true] at h
  exact h.2

/-- The names of a list that are all different are a list without repetitions. -/
theorem qdistinctNamesB_nodup : ∀ (xs : List String), qdistinctNamesB xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil =>
      intro h
      simp [qdistinctNamesB] at h
      exact List.nodup_nil
  | cons x xs ih =>
      intro h
      simp [qdistinctNamesB] at h
      have hx : x ∉ xs := h.1
      have hxs : xs.Nodup := ih h.2
      exact List.nodup_cons.mpr ⟨hx, hxs⟩

/-- The names of the instructions of a machine are all different. -/
theorem QMachine.literalWellFormed_states_nodup (M : QMachine) (h : M.LiteralWellFormed) :
    M.states.Nodup := by
  have hnames := QMachine.literalWellFormed_namesOk M h
  have h1 : qdistinctNamesB M.states = true := by
    simp only [QMachine.NamesOkB, Bool.and_eq_true] at hnames
    exact hnames.1
  exact qdistinctNamesB_nodup M.states h1

/-- The conditions the names of the instructions of a machine satisfy. -/
theorem QMachine.literalWellFormed_names (M : QMachine) (h : M.LiteralWellFormed) :
    qdistinctNamesB M.states = true ∧
      M.instrs.all (fun i => qplainNameB i.name &&
        decide (i.name != qloadName) && decide (i.name != acceptName) &&
        decide (i.name != rejectName)) = true := by
  have hnames := QMachine.literalWellFormed_namesOk M h
  simpa only [QMachine.NamesOkB, Bool.and_eq_true] using hnames

/-- The name of an instruction is a plain name. -/
theorem QMachine.literalWellFormed_name_plain (M : QMachine) (h : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : qplainNameB i.name = true := by
  have hnames := QMachine.literalWellFormed_names M h
  have hall := (List.all_eq_true.mp hnames.2) i hi
  simp only [Bool.and_eq_true] at hall
  exact hall.1.1.1

/-- The name of an instruction is not the name of the loading state. -/
theorem QMachine.literalWellFormed_name_ne_load (M : QMachine) (h : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : i.name ≠ qloadName := by
  have hnames := QMachine.literalWellFormed_names M h
  have hall := (List.all_eq_true.mp hnames.2) i hi
  simp only [Bool.and_eq_true] at hall
  exact of_decide_eq_true hall.1.1.2

/-- The name of an instruction is not the name of the accepting state. -/
theorem QMachine.literalWellFormed_name_ne_accept (M : QMachine) (h : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : i.name ≠ acceptName := by
  have hnames := QMachine.literalWellFormed_names M h
  have hall := (List.all_eq_true.mp hnames.2) i hi
  simp only [Bool.and_eq_true] at hall
  exact of_decide_eq_true hall.1.2

/-- The name of an instruction is not the name of the rejecting state. -/
theorem QMachine.literalWellFormed_name_ne_reject (M : QMachine) (h : M.LiteralWellFormed)
    (i : QInstr) (hi : i ∈ M.instrs) : i.name ≠ rejectName := by
  have hnames := QMachine.literalWellFormed_names M h
  have hall := (List.all_eq_true.mp hnames.2) i hi
  simp only [Bool.and_eq_true] at hall
  exact of_decide_eq_true hall.2

/-- The name of the accepting state is not the name of an instruction. -/
theorem QMachine.literalWellFormed_accept_not_mem_states (M : QMachine)
    (h : M.LiteralWellFormed) : acceptName ∉ M.states := by
  intro hmem
  obtain ⟨i, hi, hname⟩ := List.mem_map.mp hmem
  exact QMachine.literalWellFormed_name_ne_accept M h i hi hname

/-- The name of the rejecting state is not the name of an instruction. -/
theorem QMachine.literalWellFormed_reject_not_mem_states (M : QMachine)
    (h : M.LiteralWellFormed) : rejectName ∉ M.states := by
  intro hmem
  obtain ⟨i, hi, hname⟩ := List.mem_map.mp hmem
  exact QMachine.literalWellFormed_name_ne_reject M h i hi hname

/-- The name of the loading state is not the name of an instruction. -/
theorem QMachine.literalWellFormed_load_not_mem_states (M : QMachine)
    (h : M.LiteralWellFormed) : qloadName ∉ M.states := by
  intro hmem
  obtain ⟨i, hi, hname⟩ := List.mem_map.mp hmem
  exact QMachine.literalWellFormed_name_ne_load M h i hi hname

/-! ## The matching of the patterns of the scheme -/

/--
The matching of a variable against the value it is bound to succeeds.
-/
theorem matchVariable_int_bound (name : String) (c : Int) (env : Env)
    (h : env.lookup name = some (.int c)) :
    matchVariable name (.int c) env = some env := by
  simp [matchVariable, h, valueEqFull, valueEq]

/--
The matching of the variable of a counter against the value it is bound to
succeeds.
-/
theorem matchTerm_sym_var_bound (x : String) (c : Int) (env : Env)
    (hx1 : x ≠ "_") (hx2 : x.startsWith "$" = true)
    (h : env.lookup x = some (.int c)) :
    matchTerm (.sym x) (.int c) env = some env := by
  simp [matchTerm, matchSym, hx1, hx2, matchVariable, h, valueEqFull, valueEq]

/--
The matching of the pattern of the counters against the value of the counters,
when the environment already binds every counter to its own value: the match
succeeds and leaves the environment alone.
-/
theorem matchTerm_qcounterVarsPatternFrom_bound : ∀ (n : Nat) (cs : List Int) (off : Nat)
    (env : Env),
    cs.length = n →
    (∀ j, j < cs.length → env.lookup (qcounterVarName (off + j)) = some (.int (qcounterAt cs j))) →
    matchTerm (qcounterVarsPatternFrom n off) (qcounterValue cs) env = some env := by
  intro n
  induction n with
  | zero =>
      intro cs off env hlen henv
      cases cs with
      | nil =>
          rw [qcounterVarsPatternFrom_zero]
          rw [show qcounterValue [] = .int 0 from rfl]
          rfl
      | cons c cs =>
          have hlen1 := qcounterLength_cons c cs
          omega
  | succ n ih =>
      cases n with
      | zero =>
          intro cs off env hlen henv
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have h1 : matchTerm (.sym (qcounterVarName off)) (.int c) env = some env :=
                    matchTerm_sym_var_bound (qcounterVarName off) c env
                      (qcounterVarName_ne_underscore off) (qcounterVarName_isVar off)
                      (henv 0 (by simp))
                  rw [qcounterVarsPatternFrom_one]
                  rw [show qcounterValue [c] = .int c from rfl]
                  rw [h1]
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  omega
      | succ m =>
          intro cs off env hlen henv
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hlen1 := qcounterLength_cons c ([] : List Int)
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  have hlen' : (d :: cs').length = m + 1 := by omega
                  have h1 : matchTerm (.sym (qcounterVarName off)) (.int c) env = some env :=
                    matchTerm_sym_var_bound (qcounterVarName off) c env
                      (qcounterVarName_ne_underscore off) (qcounterVarName_isVar off)
                      (henv 0 (by simp))
                  have henv' : ∀ j, j < (d :: cs').length →
                      env.lookup (qcounterVarName (off + 1 + j)) = some (.int (qcounterAt (d :: cs') j)) := by
                    intro j hj
                    have h := henv (j + 1) (by omega)
                    have hpos : off + (j + 1) = off + 1 + j := by omega
                    rw [hpos] at h
                    simpa [qcounterAt_cons_succ'] using h
                  have h2 := ih (d :: cs') (off + 1) env hlen' henv'
                  rw [qcounterVarsPatternFrom_succ]
                  rw [show qcounterValue (c :: d :: cs')
                    = .pair (.int c) (qcounterValue (d :: cs')) from rfl]
                  rw [matchTerm_pair _ _ _ _ _ _ h1]
                  rw [h2]

/--
The matching of the pattern of the counters of a case against the value of the
counters, when the environment already binds every counter but the tested one
to its own value: the match succeeds and leaves the environment alone.
-/
theorem matchTerm_qcounterPatternFrom_bound : ∀ (k off p : Nat) (cs : List Int) (n : Int)
    (env : Env),
    cs.length = k → off ≤ p → p < off + k → qcounterAt cs (p - off) = n →
    (∀ j, j < cs.length → off + j ≠ p → env.lookup (qcounterVarName (off + j)) = some (.int (qcounterAt cs j))) →
    matchTerm (qcounterPatternFrom k off p (.int n)) (qcounterValue cs) env = some env := by
  intro k
  induction k with
  | zero =>
      intro off p cs n env hlen hoff hp hval henv
      omega
  | succ k ih =>
      intro off p cs n env hlen hoff hp hval henv
      cases cs with
      | nil =>
          have := hlen
          simp at this
      | cons c cs' =>
          cases k with
          | zero =>
              cases cs' with
              | nil =>
                  have hp' : p = off := by omega
                  rw [hp'] at hval
                  rw [hp']
                  have hne' : c = n := by simpa [qcounterAt_cons_zero] using hval
                  rw [qcounterPatternFrom_one_eq off (.int n)]
                  rw [show qcounterValue [c] = .int c from rfl]
                  have hlit : matchTerm (.int n) (.int c) env = some env := by
                    simp [matchTerm, matchInt, hne']
                  rw [hlit]
              | cons d ds =>
                  have := hlen
                  simp at this
          | succ k' =>
              cases cs' with
              | nil =>
                  have := hlen
                  simp at this
              | cons d ds =>
                  have hlen' : (d :: ds).length = k' + 1 := by
                    have h1 := qcounterLength_cons c (d :: ds)
                    have h2 := qcounterLength_cons d ds
                    omega
                  by_cases hp' : p = off
                  · rw [hp'] at hval
                    rw [hp']
                    have hne' : c = n := by simpa [qcounterAt_cons_zero] using hval
                    rw [qcounterPatternFrom_succ_eq k' off off (.int n) rfl]
                    rw [show qcounterValue (c :: d :: ds)
                      = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                    have hlit : matchTerm (.int n) (.int c) env = some env := by
                      simp [matchTerm, matchInt, hne']
                    have henv'' : ∀ j, j < (d :: ds).length →
                        env.lookup (qcounterVarName (off + 1 + j)) = some (.int (qcounterAt (d :: ds) j)) := by
                      intro j hj
                      have h := henv (j + 1) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      have hne : off + 1 + j ≠ off := by omega
                      simpa [qcounterAt_cons_succ'] using h (by omega)
                    have hrest := matchTerm_qcounterVarsPatternFrom_bound (k' + 1) (d :: ds)
                      (off + 1) env hlen' henv''
                    rw [matchTerm_pair _ _ _ _ _ _ hlit]
                    rw [hrest]
                  · rw [qcounterPatternFrom_succ_ne k' off p (.int n) hp']
                    rw [show qcounterValue (c :: d :: ds)
                      = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                    have h1 : matchTerm (.sym (qcounterVarName off)) (.int c) env = some env := by
                      apply matchTerm_sym_var_bound (qcounterVarName off) c env
                        (qcounterVarName_ne_underscore off) (qcounterVarName_isVar off)
                      have h := henv 0 (by simp)
                      have hne : off + 0 ≠ p := by omega
                      simpa [qcounterAt_cons_zero] using h (by omega)
                    have henv'' : ∀ j, j < (d :: ds).length → off + 1 + j ≠ p →
                        env.lookup (qcounterVarName (off + 1 + j)) = some (.int (qcounterAt (d :: ds) j)) := by
                      intro j hj hne
                      have h := henv (j + 1) (by omega) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      simpa [qcounterAt_cons_succ'] using h
                    have htailval : qcounterAt (d :: ds) (p - (off + 1)) = n := by
                      have h := qcounterAt_tail c (d :: ds) p off (by omega)
                      rw [← h]
                      exact hval
                    have hrest := ih (off + 1) p (d :: ds) n env hlen' (by omega) (by omega)
                      htailval henv''
                    rw [matchTerm_pair _ _ _ _ _ _ h1]
                    rw [hrest]

/-! ## The matching of the pattern of a case -/

/-- A plain name is neither the wildcard, nor the name of a variable, nor the
name of a set variable. -/
theorem qplainNameB_eq (name : String) (h : qplainNameB name = true) :
    (name == "_") = false ∧ name.startsWith "$" = false ∧ name.startsWith "%" = false := by
  simp only [qplainNameB, Bool.and_eq_true] at h
  have h1 : !(name == "_") = true := h.1.1
  have h2 : !(name.startsWith "$") = true := h.1.2
  have h3 : !(name.startsWith "%") = true := h.2
  have h1' : ¬ name = "_" := by simpa using h1
  have h2' : ¬ name.startsWith "$" := by simpa using h2
  have h3' : ¬ name.startsWith "%" := by simpa using h3
  exact ⟨by simp [h1'], by simp [h2'], by simp [h3']⟩

/--
The matching of a literal symbol against the symbol of the same name succeeds.
-/
theorem matchTerm_sym_literal (name : String) (env : Env)
    (h1 : (name == "_") = false) (h2 : name.startsWith "$" = false)
    (h3 : name.startsWith "%" = false) :
    matchTerm (.sym name) (.symbolOf name) env = some env := by
  simp [matchTerm, matchSym, h1, h2, h3, matchLiteralSymbol, Value.symbolOf]

/--
The matching of the source of the pattern of a case of an instruction: the
name of the instruction is a literal symbol, and the internal marker matches
the internal marker.
-/
theorem matchTerm_qcaseSource (name : String) (env : Env) (hpl : qplainNameB name = true) :
    matchTerm (.pair (.sym name) .epsilon) (.pair (.symbolOf name) (.symbol .internal)) env
      = some env := by
  have hnames := qplainNameB_eq name hpl
  have h1 : matchTerm (.sym name) (.symbolOf name) env = some env :=
    matchTerm_sym_literal name env hnames.1 hnames.2.1 hnames.2.2
  have h2 : matchTerm .epsilon (.symbol .internal) env = some env := by
    simp [matchTerm, matchEpsilon]
  calc matchTerm (.pair (.sym name) .epsilon) (.pair (.symbolOf name) (.symbol .internal)) env
      = matchTerm .epsilon (.symbol .internal) env :=
        matchTerm_pair _ _ _ _ _ _ h1
    _ = some env := h2

/--
The test of a case holds on a list of counters when the counter it tests is
the number it tests against; the fallback case always holds.
-/
def QTest.holdsOn (t : QTest) (cs : List Int) (p : Nat) : Prop :=
  match t with
  | .is n => qcounterAt cs p = n
  | .other => True

/--
The environment the rule of a case binds: the target of the transition, and the
counters of the configuration.

The tested counter is not bound when the case tests it against a number: the
pattern of the test holds the literal it is tested against in its place.
-/
def qcaseEnv (i : QInstr) (c : QCase) (cs : List Int) (env : Env) : Env :=
  match c.test with
  | .is _ => qcounterEnvOnFromExcept cs 0 c.counter (env.insert "$next" (.symbolOf i.name))
  | .other => qcounterEnvOnFrom cs 0 (env.insert "$next" (.symbolOf i.name))

/-- The environment the rule of a case that tests a counter binds. -/
def qcaseEnvOnExcept (cs : List Int) (p : Nat) (env : Env) : Env :=
  qcounterEnvOnFromExcept cs 0 p env

/-- The environment the rule of a fallback case binds. -/
def qcaseEnvOn (cs : List Int) (env : Env) : Env :=
  qcounterEnvOnFrom cs 0 env

/--
The environment the rule of a case binds: the name of the target of the
transition, and the counters of the configuration.
-/
theorem qcaseEnv_next (i : QInstr) (c : QCase) (cs : List Int) (env : Env) :
    (qcaseEnv i c cs env).lookup "$next" = some (.symbolOf i.name) := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have hne : ∀ j, j < cs.length → 0 + j ≠ counter →
              "$next" ≠ qcounterVarName (0 + j) := by
            intro j hj _
            rw [Nat.zero_add]
            exact qnext_ne_qcounterVarName j
          have h := qcounterEnvOnFromExcept_lookup_ne cs 0 counter
            (env.insert "$next" (.symbolOf i.name)) "$next" hne
          show (qcounterEnvOnFromExcept cs 0 counter
            (env.insert "$next" (.symbolOf i.name))).lookup "$next" = some (.symbolOf i.name)
          rw [h]
          exact Env.lookup_insert_same env "$next" (.symbolOf i.name)
      | other =>
          have hne : ∀ j, j < cs.length → "$next" ≠ qcounterVarName (0 + j) := by
            intro j hj
            rw [Nat.zero_add]
            exact qnext_ne_qcounterVarName j
          have h := qcounterEnvOnFrom_lookup_ne cs 0
            (env.insert "$next" (.symbolOf i.name)) "$next" hne
          show (qcounterEnvOnFrom cs 0
            (env.insert "$next" (.symbolOf i.name))).lookup "$next" = some (.symbolOf i.name)
          rw [h]
          exact Env.lookup_insert_same env "$next" (.symbolOf i.name)

/--
The matching of the pattern of a case that tests a counter against the
internal transition of the instruction: the rule binds the target of the
transition and the counters of the configuration, but not the tested counter.
-/
theorem matchTerm_qcasePattern_is (M : QMachine) (i : QInstr) (cs : List Int) (p : Nat)
    (n : Int) (env : Env) (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount) (hp : p < M.counterCount)
    (hfree : ∀ j, j < cs.length → env.lookup (qcounterVarName j) = none)
    (hnext : env.lookup "$next" = none)
    (htest : qcounterAt cs p = n) :
    matchTerm (patInternal i.name "next" (qcasePattern M.counterCount 0 p (.is n)))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) env
      = some (qcounterEnvOnFromExcept cs 0 p (env.insert "$next" (.symbolOf i.name))) := by
  have hsrc : matchTerm (.pair (.sym i.name) .epsilon)
      (.pair (.symbolOf i.name) (.symbol .internal)) env = some env :=
    matchTerm_qcaseSource i.name env hpl
  have hnext' : matchTerm (.sym "$next") (.symbolOf i.name) env
      = some (env.insert "$next" (.symbolOf i.name)) :=
    matchTerm_sym_var_fresh "$next" (.symbolOf i.name) env (by simp) (by simp) hnext
  have hfree' : ∀ j, j < cs.length →
      (env.insert "$next" (.symbolOf i.name)).lookup (qcounterVarName j) = none := by
    intro j hj
    rw [Env.lookup_insert_ne_prop env "$next" (qcounterVarName j) (.symbolOf i.name)
      (qnext_ne_qcounterVarName j)]
    exact hfree j hj
  have hfree'' : ∀ j, j < cs.length → 0 + j ≠ p →
      (env.insert "$next" (.symbolOf i.name)).lookup (qcounterVarName (0 + j)) = none := by
    intro j hj hne
    simpa [Nat.zero_add] using hfree' j hj
  have hval : qcounterAt cs (p - 0) = n := by simpa using htest
  have h := matchTerm_qcounterPatternFrom M.counterCount 0 p cs n
    (env.insert "$next" (.symbolOf i.name)) hlen (by omega) (by omega) hval hfree''
  simp only [patInternal, subject, qcasePattern]
  rw [show "$" ++ "next" = "$next" from rfl]
  rw [matchTerm_arrow _ _ _ _ _ _ hsrc]
  rw [matchTerm_pair _ _ _ _ _ _ hnext']
  exact h

/--
The matching of the pattern of a fallback case against the internal transition
of the instruction: the rule binds the target of the transition and every
counter of the configuration.
-/
theorem matchTerm_qcasePattern_other (M : QMachine) (i : QInstr) (cs : List Int) (p : Nat)
    (env : Env) (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount)
    (hfree : ∀ j, j < cs.length → env.lookup (qcounterVarName j) = none)
    (hnext : env.lookup "$next" = none) :
    matchTerm (patInternal i.name "next" (qcasePattern M.counterCount 0 p (.other)))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) env
      = some (qcounterEnvOnFrom cs 0 (env.insert "$next" (.symbolOf i.name))) := by
  have hsrc : matchTerm (.pair (.sym i.name) .epsilon)
      (.pair (.symbolOf i.name) (.symbol .internal)) env = some env :=
    matchTerm_qcaseSource i.name env hpl
  have hnext' : matchTerm (.sym "$next") (.symbolOf i.name) env
      = some (env.insert "$next" (.symbolOf i.name)) :=
    matchTerm_sym_var_fresh "$next" (.symbolOf i.name) env (by simp) (by simp) hnext
  have hfree' : ∀ j, j < cs.length →
      (env.insert "$next" (.symbolOf i.name)).lookup (qcounterVarName j) = none := by
    intro j hj
    rw [Env.lookup_insert_ne_prop env "$next" (qcounterVarName j) (.symbolOf i.name)
      (qnext_ne_qcounterVarName j)]
    exact hfree j hj
  have hfree'' : ∀ j, j < cs.length →
      (env.insert "$next" (.symbolOf i.name)).lookup (qcounterVarName (0 + j)) = none := by
    intro j hj
    simpa [Nat.zero_add] using hfree' j hj
  have h := matchTerm_qcounterVarsPatternFrom M.counterCount cs 0
    (env.insert "$next" (.symbolOf i.name)) hlen hfree''
  simp only [patInternal, subject, qcasePattern]
  rw [show "$" ++ "next" = "$next" from rfl]
  rw [matchTerm_arrow _ _ _ _ _ _ hsrc]
  rw [matchTerm_pair _ _ _ _ _ _ hnext']
  exact h

/--
The matching of the pattern of a case of an instruction against the internal
transition of the instruction: the rule binds the target of the transition and
the counters of the configuration.
-/
theorem matchTerm_qcasePattern (M : QMachine) (i : QInstr) (c : QCase) (cs : List Int)
    (env : Env) (hpl : qplainNameB i.name = true) (hlen : cs.length = M.counterCount)
    (hc : c.counter < M.counterCount)
    (hfree : ∀ j, j < cs.length → env.lookup (qcounterVarName j) = none)
    (hnext : env.lookup "$next" = none)
    (htest : c.test.holdsOn cs c.counter) :
    matchTerm (patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) env
      = some (qcaseEnv i c cs env) := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have htest' : qcounterAt cs counter = n := by
            simp only [QTest.holdsOn] at htest
            exact htest
          have h := matchTerm_qcasePattern_is M i cs counter n env hpl hlen hc
            hfree hnext htest'
          simpa only [qcaseEnv] using h
      | other =>
          have h := matchTerm_qcasePattern_other M i cs counter env hpl hlen hfree hnext
          simpa only [qcaseEnv] using h

/-! ## The evaluation of the patterns of the scheme -/

/--
The evaluation of the pattern of the counters, when the environment binds every
counter to its own value: the value of the counters.

The fuel of the evaluation is `f`: the pattern is a chain of pairs, and every
level of the chain consumes one unit of it.
-/
theorem eval_qcounterVarsPatternFrom : ∀ (n off : Nat) (f : Nat) (cs : List Int)
    (env : Env) (st : String) (m : Automaton),
    1 ≤ n → cs.length = n →
    (∀ j, j < n → env.lookup (qcounterVarName (off + j)) = some (.int (qcounterAt cs j))) →
    2 * n ≤ f + 1 →
    evalExpr f (qcounterVarsPatternFrom n off) env st m
      = some (qcounterValue cs, m, []) := by
  intro n
  induction n with
  | zero =>
      intro off f cs env st m hn hlen henv hf
      omega
  | succ n ih =>
      cases n with
      | zero =>
          intro off f cs env st m hn hlen henv hf
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  rw [qcounterVarsPatternFrom_one]
                  have hlookup : env.lookup (qcounterVarName off) = some (.int c) := by
                    have h := henv 0 (by simp)
                    simpa [qcounterAt_cons_zero] using h
                  rw [evalExpr_sym_lookup f (qcounterVarName off) env st m (by omega) (.int c) hlookup]
                  simp [qcounterValue]
              | cons d ds =>
                  have hlen1 := qcounterLength_cons c (d :: ds)
                  have hlen2 := qcounterLength_cons d ds
                  omega
      | succ k =>
          intro off f cs env st m hn hlen henv hf
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs' =>
              cases cs' with
              | nil =>
                  have hlen1 := qcounterLength_cons c ([] : List Int)
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
              | cons d ds =>
                  have hlen' : (d :: ds).length = k + 1 := by
                    have h1 := qcounterLength_cons c (d :: ds)
                    have h2 := qcounterLength_cons d ds
                    omega
                  have henv' : ∀ j, j < k + 1 →
                      env.lookup (qcounterVarName (off + 1 + j))
                        = some (.int (qcounterAt (d :: ds) j)) := by
                    intro j hj
                    have h := henv (j + 1) (by omega)
                    have hpos : off + (j + 1) = off + 1 + j := by omega
                    rw [hpos] at h
                    simpa [qcounterAt_cons_succ'] using h
                  have hlookup : env.lookup (qcounterVarName off) = some (.int c) := by
                    have h := henv 0 (by omega)
                    simpa [qcounterAt_cons_zero] using h
                  have h1 : evalExpr (f - 1) (.sym (qcounterVarName off)) env st m
                      = some (.int c, m, []) :=
                    evalExpr_sym_lookup (f - 1) (qcounterVarName off) env st m (by omega)
                      (.int c) hlookup
                  have h2 := ih (off + 1) (f - 1) (d :: ds) env st m (by omega) hlen' henv'
                    (by omega)
                  rw [qcounterVarsPatternFrom_succ]
                  rw [show qcounterValue (c :: d :: ds)
                    = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                  rw [evalExpr_pair f _ _ env st m (by omega) (.int c) (qcounterValue (d :: ds))
                    m m [] [] (by rw [h1]) (by rw [h2])]
                  rfl

/--
The evaluation of the pattern of the counters of a case, when the environment
binds every counter but the tested one to its own value: the value of the
counters.

The fuel of the evaluation is `f`: the pattern is a chain of pairs, and every
level of the chain consumes one unit of it.
-/
theorem eval_qcounterPatternFrom : ∀ (k off p : Nat) (f : Nat) (cs : List Int) (n : Int)
    (env : Env) (st : String) (m : Automaton),
    1 ≤ k → cs.length = k → off ≤ p → p < off + k → qcounterAt cs (p - off) = n →
    (∀ j, j < k → off + j ≠ p → env.lookup (qcounterVarName (off + j))
      = some (.int (qcounterAt cs j))) →
    2 * k ≤ f + 1 →
    evalExpr f (qcounterPatternFrom k off p (.int n)) env st m
      = some (qcounterValue cs, m, []) := by
  intro k
  induction k with
  | zero =>
      intro off p f cs n env st m hk hlen hoff hp hval henv hf
      omega
  | succ k ih =>
      cases k with
      | zero =>
          intro off p f cs n env st m hk hlen hoff hp hval henv hf
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hp' : p = off := by omega
                  rw [hp'] at hval
                  rw [hp']
                  have hval' : c = n := by
                    simpa [qcounterAt_cons_zero] using hval
                  rw [qcounterPatternFrom_one_eq off (.int n)]
                  rw [show qcounterValue [c] = .int c from rfl]
                  rw [evalExpr_int f n env st m (by omega)]
                  rw [hval']
              | cons d cs' =>
                  have hlen1 := qcounterLength_cons c (d :: cs')
                  have hlen2 := qcounterLength_cons d cs'
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
      | succ k' =>
          intro off p f cs n env st m hk hlen hoff hp hval henv hf
          cases cs with
          | nil =>
              have hlen0 : ([] : List Int).length = 0 := rfl
              omega
          | cons c cs =>
              cases cs with
              | nil =>
                  have hlen1 := qcounterLength_cons c ([] : List Int)
                  have hlen0 : ([] : List Int).length = 0 := rfl
                  omega
              | cons d ds =>
                  have hlen' : (d :: ds).length = k' + 1 := by
                    have h1 := qcounterLength_cons c (d :: ds)
                    have h2 := qcounterLength_cons d ds
                    omega
                  by_cases hp' : p = off
                  · rw [hp'] at hval
                    rw [hp']
                    have hval' : c = n := by
                      simpa [qcounterAt_cons_zero] using hval
                    have henv' : ∀ j, j < k' + 1 →
                        env.lookup (qcounterVarName (off + 1 + j))
                          = some (.int (qcounterAt (d :: ds) j)) := by
                      intro j hj
                      have h := henv (j + 1) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      have hne : off + 1 + j ≠ off := by omega
                      simpa [qcounterAt_cons_succ'] using h (by omega)
                    have hrest := eval_qcounterVarsPatternFrom (k' + 1) (off + 1) (f - 1) (d :: ds)
                      env st m (by omega) hlen' henv' (by omega)
                    rw [qcounterPatternFrom_succ_eq k' off off (.int n) rfl]
                    rw [show qcounterValue (c :: d :: ds)
                      = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                    rw [evalExpr_pair f _ _ env st m (by omega) (.int n) (qcounterValue (d :: ds))
                      m m [] []
                      (by rw [evalExpr_int (f - 1) n env st m (by omega)])
                      (by rw [hrest])]
                    rw [hval']
                    rfl
                  · rw [qcounterPatternFrom_succ_ne k' off p (.int n) hp']
                    rw [show qcounterValue (c :: d :: ds)
                      = .pair (.int c) (qcounterValue (d :: ds)) from rfl]
                    have hlookup : env.lookup (qcounterVarName off) = some (.int c) := by
                      have h := henv 0 (by omega)
                      have hne : off + 0 ≠ p := by omega
                      simpa [qcounterAt_cons_zero] using h (by omega)
                    have h1 : evalExpr (f - 1) (.sym (qcounterVarName off)) env st m
                        = some (.int c, m, []) :=
                      evalExpr_sym_lookup (f - 1) (qcounterVarName off) env st m (by omega)
                        (.int c) hlookup
                    have hoff' : off + 1 ≤ p := by omega
                    have hp'' : p < (off + 1) + (k' + 1) := by omega
                    have hval' : qcounterAt (d :: ds) (p - (off + 1)) = n := by
                      rw [← qcounterAt_tail c (d :: ds) p off hoff']
                      exact hval
                    have henv' : ∀ j, j < k' + 1 → (off + 1) + j ≠ p →
                        env.lookup (qcounterVarName (off + 1 + j))
                          = some (.int (qcounterAt (d :: ds) j)) := by
                      intro j hj hjskip
                      have h := henv (j + 1) (by omega) (by omega)
                      have hpos : off + (j + 1) = off + 1 + j := by omega
                      rw [hpos] at h
                      simpa [qcounterAt_cons_succ'] using h
                    have hrest := ih (off + 1) p (f - 1) (d :: ds) n env st m (by omega) hlen'
                      (by omega) hp'' hval' henv' (by omega)
                    rw [evalExpr_pair f _ _ env st m (by omega) (.int c) (qcounterValue (d :: ds))
                      m m [] [] (by rw [h1]) (by rw [hrest])]
                    rfl

/--
The evaluation of the pattern of a case that tests a counter against a number:
the value of the counters.
-/
theorem eval_qcasePattern_is (k p : Nat) (n : Int) (cs : List Int) (env : Env)
    (st : String) (m : Automaton) (f : Nat)
    (hk : 1 ≤ k) (hlen : cs.length = k) (hp : p < k)
    (hval : qcounterAt cs p = n)
    (henv : ∀ j, j < k → j ≠ p → env.lookup (qcounterVarName j) = some (.int (qcounterAt cs j)))
    (hf : 2 * k ≤ f + 1) :
    evalExpr f (qcasePattern k 0 p (.is n)) env st m = some (qcounterValue cs, m, []) := by
  rw [qcasePattern]
  have hval' : qcounterAt cs (p - 0) = n := by simpa using hval
  have henv' : ∀ j, j < k → 0 + j ≠ p →
      env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj hne
    simpa using henv j hj (by simpa using hne)
  simpa using eval_qcounterPatternFrom k 0 p f cs n env st m hk hlen (by omega)
    (by omega) hval' henv' hf

/--
The evaluation of the pattern of the fallback case of an instruction: the value
of the counters.
-/
theorem eval_qcasePattern_other (k p : Nat) (cs : List Int) (env : Env)
    (st : String) (m : Automaton) (f : Nat)
    (hk : 1 ≤ k) (hlen : cs.length = k)
    (henv : ∀ j, j < k → env.lookup (qcounterVarName j) = some (.int (qcounterAt cs j)))
    (hf : 2 * k ≤ f + 1) :
    evalExpr f (qcasePattern k 0 p (.other)) env st m = some (qcounterValue cs, m, []) := by
  rw [qcasePattern]
  have henv' : ∀ j, j < k →
      env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj
    simpa using henv j hj
  simpa using eval_qcounterVarsPatternFrom k 0 f cs env st m hk hlen henv' hf

/-! ## The names of the instructions and of the halting states -/

/-- The name of the variable of the target of the transition is the name of a
variable. -/
theorem next_startsWith_var : "$next".startsWith "$" = true := by simp

/-- The name of the accepting state is not the name of a variable. -/
theorem acceptName_startsWith_ne_var : acceptName.startsWith "$" = false := by
  simp [acceptName]

/-- The name of the rejecting state is not the name of a variable. -/
theorem rejectName_startsWith_ne_var : rejectName.startsWith "$" = false := by
  simp [rejectName]

/-- A plain name is not the name of the variable of the target of the
transition. -/
theorem qplain_ne_next (name : String) (h : qplainNameB name = true) : name ≠ "$next" := by
  have hnames := qplainNameB_eq name h
  intro heq
  have h2 : "$next".startsWith "$" = true := next_startsWith_var
  rw [← heq] at h2
  rw [hnames.2.1] at h2
  exact Bool.noConfusion h2

/-- A plain name is not the name of the variable of a counter. -/
theorem qplain_ne_qcounterVarName (name : String) (h : qplainNameB name = true) (j : Nat) :
    name ≠ qcounterVarName j := by
  have hnames := qplainNameB_eq name h
  intro heq
  have h2 : (qcounterVarName j).startsWith "$" = true := qcounterVarName_isVar j
  rw [← heq] at h2
  rw [hnames.2.1] at h2
  exact Bool.noConfusion h2

/-- The name of the accepting state is not the name of the variable of the
target of the transition. -/
theorem acceptName_ne_next : acceptName ≠ "$next" := by
  intro heq
  have h2 : "$next".startsWith "$" = true := next_startsWith_var
  rw [← heq] at h2
  rw [acceptName_startsWith_ne_var] at h2
  exact Bool.noConfusion h2

/-- The name of the accepting state is not the name of the variable of a
counter. -/
theorem acceptName_ne_qcounterVarName (j : Nat) : acceptName ≠ qcounterVarName j := by
  intro heq
  have h2 : (qcounterVarName j).startsWith "$" = true := qcounterVarName_isVar j
  rw [← heq] at h2
  rw [acceptName_startsWith_ne_var] at h2
  exact Bool.noConfusion h2

/-- The name of the rejecting state is not the name of the variable of the
target of the transition. -/
theorem rejectName_ne_next : rejectName ≠ "$next" := by
  intro heq
  have h2 : "$next".startsWith "$" = true := next_startsWith_var
  rw [← heq] at h2
  rw [rejectName_startsWith_ne_var] at h2
  exact Bool.noConfusion h2

/-- The name of the rejecting state is not the name of the variable of a
counter. -/
theorem rejectName_ne_qcounterVarName (j : Nat) : rejectName ≠ qcounterVarName j := by
  intro heq
  have h2 : (qcounterVarName j).startsWith "$" = true := qcounterVarName_isVar j
  rw [← heq] at h2
  rw [rejectName_startsWith_ne_var] at h2
  exact Bool.noConfusion h2

/-- The name of an instruction of a machine that is well formed for the literal
scheme is a plain name. -/
theorem QMachine.literalWellFormed_instrAt_plain (M : QMachine) (h : M.LiteralWellFormed)
    (target : String) (i : QInstr) (hi : M.instrAt target = some i) :
    qplainNameB target = true := by
  have hinstr : i ∈ M.instrs := by
    simp only [QMachine.instrAt] at hi
    exact List.mem_of_find?_eq_some hi
  have hname : (i.name == target) = true := by
    simp only [QMachine.instrAt] at hi
    exact List.find?_some (p := fun j => j.name == target) (l := M.instrs) (a := i) hi
  have hpl := QMachine.literalWellFormed_name_plain M h i hinstr
  have heq : i.name = target := beq_iff_eq.mp hname
  rw [← heq]
  exact hpl

/-! ## The environment of the rule of a case -/

/-- The environment the rule of a case that tests a counter binds every counter
but the tested one to its own value. -/
theorem qcaseEnv_lookup_is (i : QInstr) (counter : Nat) (n : Int) (action : QAction)
    (cs : List Int) (env : Env) (j : Nat)
    (hj : j < cs.length) (hne : j ≠ counter) :
    (qcaseEnv i ⟨counter, .is n, action⟩ cs env).lookup (qcounterVarName j)
      = some (.int (qcounterAt cs j)) := by
  have hne' : 0 + j ≠ counter := by omega
  simp only [qcaseEnv]
  simpa using (qcounterEnvOnFromExcept_lookup cs 0 counter _ j hj hne')

/-- The environment the rule of the fallback case binds every counter to its own
value. -/
theorem qcaseEnv_lookup_other (i : QInstr) (counter : Nat) (action : QAction)
    (cs : List Int) (env : Env) (j : Nat)
    (hj : j < cs.length) :
    (qcaseEnv i ⟨counter, .other, action⟩ cs env).lookup (qcounterVarName j)
      = some (.int (qcounterAt cs j)) := by
  simp only [qcaseEnv]
  simpa using (qcounterEnvOnFrom_lookup cs 0 _ j hj)

/-- The environment the rule of a case binds does not bind a plain name. -/
theorem qcaseEnv_lookup_plain (i : QInstr) (c : QCase) (cs : List Int) (env : Env)
    (name : String) (hpl : qplainNameB name = true) (henv : env.lookup name = none) :
    (qcaseEnv i c cs env).lookup name = none := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have hne : ∀ j, j < cs.length → 0 + j ≠ counter → name ≠ qcounterVarName (0 + j) := by
            intro j hj hjskip heq
            have heq' : name = qcounterVarName j := by simpa using heq
            exact qplain_ne_qcounterVarName name hpl j heq'
          have h := qcounterEnvOnFromExcept_lookup_ne cs 0 counter
            (env.insert "$next" (.symbolOf i.name)) name hne
          simp only [qcaseEnv]
          rw [h]
          rw [Env.lookup_insert_ne_prop env "$next" name (.symbolOf i.name)
            (qplain_ne_next name hpl).symm]
          exact henv
      | other =>
          have hne : ∀ j, j < cs.length → name ≠ qcounterVarName (0 + j) := by
            intro j hj heq
            have heq' : name = qcounterVarName j := by simpa using heq
            exact qplain_ne_qcounterVarName name hpl j heq'
          have h := qcounterEnvOnFrom_lookup_ne cs 0
            (env.insert "$next" (.symbolOf i.name)) name hne
          simp only [qcaseEnv]
          rw [h]
          rw [Env.lookup_insert_ne_prop env "$next" name (.symbolOf i.name)
            (qplain_ne_next name hpl).symm]
          exact henv

/-! ## The evaluation of the terms of the scheme in the firing context -/

/-- The evaluation of the pattern of a case that tests a counter against a
number: the value of the transition the pattern denotes. -/
theorem eval_qcaseRulePattern_is (M : QMachine) (i : QInstr) (counter : Nat) (n : Int)
    (action : QAction) (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB i.name = true)
    (hk : 1 ≤ M.counterCount) (hlen : cs.length = M.counterCount)
    (hc : counter < M.counterCount)
    (hval : qcounterAt cs counter = n)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    eval (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.is n)))
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m b
      = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
        (.pair (.symbolOf i.name) (qcounterValue cs)), m, []) := by
  have hnext : (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil).lookup "$next"
      = some (.symbolOf i.name) := qcaseEnv_next i ⟨counter, .is n, action⟩ cs Env.nil
  have hname : (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil).lookup i.name = none := by
    refine qcaseEnv_lookup_plain i ⟨counter, .is n, action⟩ cs Env.nil i.name hpl ?_
    simp [Env.lookup]
  have hl1 : evalExpr ((b.evalFuel - 1) - 1) (.sym i.name)
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (.symbolOf i.name, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) i.name _ st m (by omega) hname]
  have hl2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (.symbol .internal, m, []) :=
    evalExpr_epsilon ((b.evalFuel - 1) - 1) _ st m (by omega)
  have hl : evalExpr (b.evalFuel - 1) (.pair (.sym i.name) .epsilon)
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (.pair (.symbolOf i.name) (.symbol .internal), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf i.name) (.symbol .internal) m m [] []
      (by rw [hl1]) (by rw [hl2])]
    rfl
  have hr1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "$next")
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (.symbolOf i.name, m, []) := by
    rw [evalExpr_sym_lookup ((b.evalFuel - 1) - 1) "$next" _ st m (by omega)
      (.symbolOf i.name) hnext]
  have hr2 : evalExpr ((b.evalFuel - 1) - 1) (qcasePattern M.counterCount 0 counter (.is n))
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (qcounterValue cs, m, []) := by
    have henv' : ∀ j, j < M.counterCount → j ≠ counter →
        (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil).lookup (qcounterVarName j)
          = some (.int (qcounterAt cs j)) := by
      intro j hj hne
      exact qcaseEnv_lookup_is i counter n action cs Env.nil j (by omega) hne
    exact eval_qcasePattern_is M.counterCount counter n cs
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m ((b.evalFuel - 1) - 1)
      hk hlen (by omega) hval henv' (by omega)
  have hr : evalExpr (b.evalFuel - 1)
      (.pair (.sym "$next") (qcasePattern M.counterCount 0 counter (.is n)))
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (.pair (.symbolOf i.name) (qcounterValue cs), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf i.name) (qcounterValue cs) m m [] []
      (by rw [hr1]) (by rw [hr2])]
    rfl
  have hwhole : evalExpr b.evalFuel
      (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.is n)))
      (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m
      = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
        (.pair (.symbolOf i.name) (qcounterValue cs)), m, []) := by
    rw [patInternal]
    rw [show "$" ++ "next" = "$next" from rfl]
    rw [evalExpr_arrow b.evalFuel _ _ _ st m (by omega)
      (.pair (.symbolOf i.name) (.symbol .internal)) (.pair (.symbolOf i.name) (qcounterValue cs))
      m m [] [] (by rw [hl]) (by rw [hr])]
    rfl
  simpa only [eval] using hwhole

/-- The evaluation of the pattern of the fallback case of an instruction: the
value of the transition the pattern denotes. -/
theorem eval_qcaseRulePattern_other (M : QMachine) (i : QInstr) (counter : Nat)
    (action : QAction) (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB i.name = true)
    (hk : 1 ≤ M.counterCount) (hlen : cs.length = M.counterCount)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    eval (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.other)))
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m b
      = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
        (.pair (.symbolOf i.name) (qcounterValue cs)), m, []) := by
  have hnext : (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil).lookup "$next"
      = some (.symbolOf i.name) := qcaseEnv_next i ⟨counter, .other, action⟩ cs Env.nil
  have hname : (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil).lookup i.name = none := by
    refine qcaseEnv_lookup_plain i ⟨counter, .other, action⟩ cs Env.nil i.name hpl ?_
    simp [Env.lookup]
  have hl1 : evalExpr ((b.evalFuel - 1) - 1) (.sym i.name)
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (.symbolOf i.name, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) i.name _ st m (by omega) hname]
  have hl2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (.symbol .internal, m, []) :=
    evalExpr_epsilon ((b.evalFuel - 1) - 1) _ st m (by omega)
  have hl : evalExpr (b.evalFuel - 1) (.pair (.sym i.name) .epsilon)
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (.pair (.symbolOf i.name) (.symbol .internal), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf i.name) (.symbol .internal) m m [] []
      (by rw [hl1]) (by rw [hl2])]
    rfl
  have hr1 : evalExpr ((b.evalFuel - 1) - 1) (.sym "$next")
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (.symbolOf i.name, m, []) := by
    rw [evalExpr_sym_lookup ((b.evalFuel - 1) - 1) "$next" _ st m (by omega)
      (.symbolOf i.name) hnext]
  have hr2 : evalExpr ((b.evalFuel - 1) - 1) (qcasePattern M.counterCount 0 counter (.other))
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (qcounterValue cs, m, []) := by
    have henv' : ∀ j, j < M.counterCount →
        (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil).lookup (qcounterVarName j)
          = some (.int (qcounterAt cs j)) := by
      intro j hj
      exact qcaseEnv_lookup_other i counter action cs Env.nil j (by omega)
    exact eval_qcasePattern_other M.counterCount counter cs
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m ((b.evalFuel - 1) - 1)
      hk hlen henv' (by omega)
  have hr : evalExpr (b.evalFuel - 1)
      (.pair (.sym "$next") (qcasePattern M.counterCount 0 counter (.other)))
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (.pair (.symbolOf i.name) (qcounterValue cs), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf i.name) (qcounterValue cs) m m [] []
      (by rw [hr1]) (by rw [hr2])]
    rfl
  have hwhole : evalExpr b.evalFuel
      (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.other)))
      (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m
      = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
        (.pair (.symbolOf i.name) (qcounterValue cs)), m, []) := by
    rw [patInternal]
    rw [show "$" ++ "next" = "$next" from rfl]
    rw [evalExpr_arrow b.evalFuel _ _ _ st m (by omega)
      (.pair (.symbolOf i.name) (.symbol .internal)) (.pair (.symbolOf i.name) (qcounterValue cs))
      m m [] [] (by rw [hl]) (by rw [hr])]
    rfl
  simpa only [eval] using hwhole

/-! ## The budget of the run of the scheme -/

/--
The budget of the run of the literal scheme of a machine.

The fuel of the evaluation is twice the number of the counters of the machine
plus a constant: the terms of the scheme are chains of pairs, and the pattern
of a case is one of them.

The fuel of the rewriting is the number of the clauses of the longest rule of
the scheme plus one, and the number of transitions is the one the theorem
leaves free.
-/
def QMachine.budget (M : QMachine) (F : Nat) : Budget :=
  { evalFuel := 2 * M.counterCount + 8, rewriteFuel := 4, maxSteps := F }

/-! ## The matching of the pattern of a case against the environment it binds -/

/-- The matching of a variable against the symbol it is bound to succeeds. -/
theorem matchTerm_sym_var_bound_symbol (x name : String) (env : Env)
    (hx1 : x ≠ "_") (hx2 : x.startsWith "$" = true)
    (h : env.lookup x = some (.symbolOf name)) :
    matchTerm (.sym x) (.symbolOf name) env = some env := by
  simp [matchTerm, matchSym, hx1, hx2, matchVariable, h, valueEqFull, valueEq, Value.symbolOf]

/--
The environment the rule of a case binds does not change the binding of a name
that is neither the name of the target nor the name of a counter.
-/
theorem qcaseEnv_lookup_other_name (i : QInstr) (c : QCase) (cs : List Int) (env : Env)
    (name : String)
    (hne : ∀ j, j < cs.length → name ≠ qcounterVarName j)
    (hnext : name ≠ "$next") :
    (qcaseEnv i c cs env).lookup name = env.lookup name := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have hne' : ∀ j, j < cs.length → 0 + j ≠ counter → name ≠ qcounterVarName (0 + j) := by
            intro j hj hjskip heq
            have heq' : name = qcounterVarName j := by simpa using heq
            exact hne j hj heq'
          have h := qcounterEnvOnFromExcept_lookup_ne cs 0 counter
            (env.insert "$next" (.symbolOf i.name)) name hne'
          simp only [qcaseEnv]
          rw [h]
          rw [Env.lookup_insert_ne_prop env "$next" name (.symbolOf i.name) hnext.symm]
      | other =>
          have hne' : ∀ j, j < cs.length → name ≠ qcounterVarName (0 + j) := by
            intro j hj heq
            have heq' : name = qcounterVarName j := by simpa using heq
            exact hne j hj heq'
          have h := qcounterEnvOnFrom_lookup_ne cs 0
            (env.insert "$next" (.symbolOf i.name)) name hne'
          simp only [qcaseEnv]
          rw [h]
          rw [Env.lookup_insert_ne_prop env "$next" name (.symbolOf i.name) hnext.symm]

/--
The matching of the pattern of a case that tests a counter, when the
environment already binds the variables of the pattern: the match succeeds and
leaves the environment alone.

The removal and the insertion of the rule of a case match the pattern of the
rule again, with the environment the rule has bound; the match must succeed
again, and bind nothing new.
-/
theorem matchTerm_qcasePattern_bound_is (M : QMachine) (i : QInstr) (p : Nat) (n : Int)
    (action : QAction) (cs : List Int) (env : Env) (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount) (hp : p < M.counterCount)
    (htest : qcounterAt cs p = n) :
    matchTerm (patInternal i.name "next" (qcasePattern M.counterCount 0 p (.is n)))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i ⟨p, .is n, action⟩ cs env)
      = some (qcaseEnv i ⟨p, .is n, action⟩ cs env) := by
  have hsrc : matchTerm (.pair (.sym i.name) .epsilon)
      (.pair (.symbolOf i.name) (.symbol .internal)) (qcaseEnv i ⟨p, .is n, action⟩ cs env)
      = some (qcaseEnv i ⟨p, .is n, action⟩ cs env) :=
    matchTerm_qcaseSource i.name _ hpl
  have hnext : (qcaseEnv i ⟨p, .is n, action⟩ cs env).lookup "$next"
      = some (.symbolOf i.name) := qcaseEnv_next i ⟨p, .is n, action⟩ cs env
  have hnext' : matchTerm (.sym "$next") (.symbolOf i.name)
      (qcaseEnv i ⟨p, .is n, action⟩ cs env)
      = some (qcaseEnv i ⟨p, .is n, action⟩ cs env) := by
    refine matchTerm_sym_var_bound_symbol "$next" i.name _ ?_ ?_ hnext
    · intro heq
      exact absurd heq (by simp)
    · simp
  have henv' : ∀ j, j < M.counterCount → j ≠ p →
      (qcaseEnv i ⟨p, .is n, action⟩ cs env).lookup (qcounterVarName j)
        = some (.int (qcounterAt cs j)) := by
    intro j hj hne
    exact qcaseEnv_lookup_is i p n action cs env j (by omega) hne
  have hval : qcounterAt cs (p - 0) = n := by simpa using htest
  have h := matchTerm_qcounterPatternFrom_bound M.counterCount 0 p cs n
    (qcaseEnv i ⟨p, .is n, action⟩ cs env) hlen (by omega) (by omega) hval
    (by
      intro j hj hne
      have hne' : j ≠ p := by simpa using hne
      have hh := henv' j (by omega) hne'
      simpa [Nat.zero_add] using hh)
  simp only [patInternal, subject, qcasePattern]
  rw [show "$" ++ "next" = "$next" from rfl]
  rw [matchTerm_arrow _ _ _ _ _ _ hsrc]
  rw [matchTerm_pair _ _ _ _ _ _ hnext']
  exact h

/--
The matching of the pattern of the fallback case of an instruction, when the
environment already binds the variables of the pattern: the match succeeds and
leaves the environment alone.
-/
theorem matchTerm_qcasePattern_bound_other (M : QMachine) (i : QInstr) (p : Nat)
    (action : QAction) (cs : List Int) (env : Env) (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount) :
    matchTerm (patInternal i.name "next" (qcasePattern M.counterCount 0 p (.other)))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i ⟨p, .other, action⟩ cs env)
      = some (qcaseEnv i ⟨p, .other, action⟩ cs env) := by
  have hsrc : matchTerm (.pair (.sym i.name) .epsilon)
      (.pair (.symbolOf i.name) (.symbol .internal)) (qcaseEnv i ⟨p, .other, action⟩ cs env)
      = some (qcaseEnv i ⟨p, .other, action⟩ cs env) :=
    matchTerm_qcaseSource i.name _ hpl
  have hnext : (qcaseEnv i ⟨p, .other, action⟩ cs env).lookup "$next"
      = some (.symbolOf i.name) := qcaseEnv_next i ⟨p, .other, action⟩ cs env
  have hnext' : matchTerm (.sym "$next") (.symbolOf i.name)
      (qcaseEnv i ⟨p, .other, action⟩ cs env)
      = some (qcaseEnv i ⟨p, .other, action⟩ cs env) := by
    refine matchTerm_sym_var_bound_symbol "$next" i.name _ ?_ ?_ hnext
    · intro heq
      exact absurd heq (by simp)
    · simp
  have henv' : ∀ j, j < M.counterCount →
      (qcaseEnv i ⟨p, .other, action⟩ cs env).lookup (qcounterVarName j)
        = some (.int (qcounterAt cs j)) := by
    intro j hj
    exact qcaseEnv_lookup_other i p action cs env j (by omega)
  have h := matchTerm_qcounterVarsPatternFrom_bound M.counterCount cs 0
    (qcaseEnv i ⟨p, .other, action⟩ cs env) hlen
    (by
      intro j hj
      have hh := henv' j (by omega)
      simpa [Nat.zero_add] using hh)
  simp only [patInternal, subject, qcasePattern]
  rw [show "$" ++ "next" = "$next" from rfl]
  rw [matchTerm_arrow _ _ _ _ _ _ hsrc]
  rw [matchTerm_pair _ _ _ _ _ _ hnext']
  exact h

/-! ## The evaluation of the terms of the scheme, with an explicit fuel -/

/--
The evaluation of the expression of the value of the counters of a case that
tests a counter, with an explicit fuel.

The fuel of the evaluation is at least the number of the counters plus four.
-/
theorem eval_qcaseValueExpr_is_fuel : ∀ (k p : Nat) (n : Int) (updates : List QUpdate)
    (cs : List Int) (env : Env) (st : String) (m : Automaton) (f : Nat),
    cs.length = k → p < k → qcounterAt cs p = n →
    (∀ j, j < k → j ≠ p → env.lookup (qcounterVarName j) = some (.int (qcounterAt cs j))) →
    k + 4 ≤ f →
    evalExpr f (qcaseValueExpr k p (.is n) updates) env st m
      = some (qcounterValue (qupdatedFrom updates 0 cs), m, []) := by
  intro k p n updates cs env st m f hlen hp hval henv hf
  have h1 : qcaseValueExpr k p (.is n) updates
      = qcounterValueExprFrom k 0 updates (some p) (.is n) := rfl
  rw [h1]
  have henv' : ∀ j, j < k → 0 + j ≠ p →
      env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj hne
    simpa using henv j hj (by simpa using hne)
  have hval' : qcounterAt cs (p - 0) = n := by simpa using hval
  have h := eval_qcounterValueExprFrom_some k 0 (f - k - 4) updates p n cs env st m
    hlen (by omega) (by omega) hval' henv'
  rw [show (f - k - 4) + k + 4 = f by omega] at h
  exact h

/--
The evaluation of the expression of the value of the counters of the fallback
case of an instruction, with an explicit fuel.

The fuel of the evaluation is at least the number of the counters plus four.
-/
theorem eval_qcaseValueExpr_other_fuel : ∀ (k p : Nat) (updates : List QUpdate)
    (cs : List Int) (env : Env) (st : String) (m : Automaton) (f : Nat),
    cs.length = k →
    (∀ j, j < k → env.lookup (qcounterVarName j) = some (.int (qcounterAt cs j))) →
    k + 4 ≤ f →
    evalExpr f (qcaseValueExpr k p (.other) updates) env st m
      = some (qcounterValue (qupdatedFrom updates 0 cs), m, []) := by
  intro k p updates cs env st m f hlen henv hf
  have h1 : qcaseValueExpr k p (.other) updates
      = qcounterValueExprFrom k 0 updates none (.other) := rfl
  rw [h1]
  have henv' : ∀ j, j < k →
      env.lookup (qcounterVarName (0 + j)) = some (.int (qcounterAt cs j)) := by
    intro j hj
    simpa using henv j hj
  have h := eval_qcounterValueExprFrom_none k 0 (f - k - 4) updates (.other) cs env st m
    hlen henv'
  rw [show (f - k - 4) + k + 4 = f by omega] at h
  exact h

/-! ## The evaluation of the term the rule of a case inserts -/

/--
The evaluation of the term of a transition of the internal marker: the term
denotes the transition `(source, epsilon) -> (target, value)`.

The source and the target are not bound in the environment, and the value is
the evaluation of the term of the payload.
-/
theorem eval_insInternal (src target : String) (val : Expr) (env : Env)
    (st : String) (m : Automaton) (b : Budget) (v : Value)
    (hsrc : env.lookup src = none) (htarget : env.lookup target = none)
    (hval : evalExpr ((b.evalFuel - 1) - 1) val env st m = some (v, m, []))
    (hfuel : 3 ≤ b.evalFuel) :
    eval (insInternal src target val) env st m b
      = some (.pair (.pair (.symbolOf src) (.symbol .internal))
        (.pair (.symbolOf target) v), m, []) := by
  have hl1 : evalExpr ((b.evalFuel - 1) - 1) (.sym src) env st m
      = some (.symbolOf src, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) src _ st m (by omega) hsrc]
  have hl2 : evalExpr ((b.evalFuel - 1) - 1) .epsilon env st m
      = some (.symbol .internal, m, []) :=
    evalExpr_epsilon ((b.evalFuel - 1) - 1) _ st m (by omega)
  have hl : evalExpr (b.evalFuel - 1) (.pair (.sym src) .epsilon) env st m
      = some (.pair (.symbolOf src) (.symbol .internal), m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf src) (.symbol .internal) m m [] []
      (by rw [hl1]) (by rw [hl2])]
    rfl
  have hr1 : evalExpr ((b.evalFuel - 1) - 1) (.sym target) env st m
      = some (.symbolOf target, m, []) := by
    rw [evalExpr_sym_none ((b.evalFuel - 1) - 1) target _ st m (by omega) htarget]
  have hr2 : evalExpr ((b.evalFuel - 1) - 1) val env st m = some (v, m, []) := hval
  have hr : evalExpr (b.evalFuel - 1) (.pair (.sym target) val) env st m
      = some (.pair (.symbolOf target) v, m, []) := by
    rw [evalExpr_pair (b.evalFuel - 1) _ _ _ st m (by omega)
      (.symbolOf target) v m m [] [] (by rw [hr1]) (by rw [hr2])]
    rfl
  have hwhole : evalExpr b.evalFuel (insInternal src target val) env st m
      = some (.pair (.pair (.symbolOf src) (.symbol .internal))
        (.pair (.symbolOf target) v), m, []) := by
    rw [insInternal]
    rw [evalExpr_arrow b.evalFuel _ _ _ st m (by omega)
      (.pair (.symbolOf src) (.symbol .internal)) (.pair (.symbolOf target) v)
      m m [] [] (by rw [hl]) (by rw [hr])]
    rfl
  simpa only [eval] using hwhole

/-! ## The firing of the rule of a case -/

/--
The automaton that results from the firing of the rule of a case: the internal
transition of the instruction is removed, the one that leads to the target of
the case is inserted, and the one of the target is materialised.
-/
def qcaseAutomaton (i : QInstr) (c : QCase) (cs : List Int) (m : Automaton) : Automaton :=
  let target := qcaseTarget c
  let v := qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs)
  insertTransitions (insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
      [⟨i.name, .internal, target, v⟩])
    (match c.action with
     | .halt _ => []
     | .goto _ _ => [⟨target, .internal, target, v⟩])

/--
The trace of the clauses of the rule of a case: the removal of the internal
transition of the instruction, the insertion of the one that leads to the
target of the case, and, when the case goes on, the materialisation of the
internal transition of the target.
-/
def qcaseRuleTrace (i : QInstr) (c : QCase) (cs : List Int) : Trace :=
  [traceRemove i.name [.internal]] ++
    ([traceInsert i.name .internal (qcaseTarget c)
      (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs))] ++
    (match c.action with
     | .halt _ => []
     | .goto _ _ => [traceInsert (qcaseTarget c) .internal (qcaseTarget c)
       (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs))]))

/--
The trace of the firing of the rule of a case: the trace of its clauses, and
the line that names the rule that fired.
-/
def qcaseFireTrace (M : QMachine) (i : QInstr) (c : QCase) (cs : List Int) : Trace :=
  qcaseRuleTrace i c cs ++
    [traceRuleFired (patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test))]

/-- The key of the transition the pattern of a case denotes. -/
theorem transitionKey_qcasePattern (i : QInstr) (cs : List Int) :
    transitionKey (.pair (.pair (.symbolOf i.name) (.symbol .internal))
      (.pair (.symbolOf i.name) (qcounterValue cs))) = some ⟨i.name, [.internal]⟩ := by
  simp [transitionKey, transitionKeyOfKey, transitionKeyOfSrc, symbolLabels, Value.symbolOf,
    Label.text]

/-- The transition the term of a transition of the internal marker denotes. -/
theorem transitionsOf_insInternal (src target : String) (v : Value) :
    transitionsOf (.pair (.pair (.symbolOf src) (.symbol .internal))
      (.pair (.symbolOf target) v)) = [⟨src, .internal, target, v⟩] := by
  simp [transitionsOf, transitionsOfPair, bulkTransitions, symbolLabels, symbolNames,
    Value.symbolOf, Label.text]

/--
The removal clause of the rule of a case: it removes the internal transition of
the instruction.
-/
theorem applyRemoval_qcaseRule (M : QMachine) (i : QInstr) (c : QCase)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hbound : matchTerm (patInternal i.name "next"
        (qcasePattern M.counterCount 0 c.counter c.test))
        (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
        (qcaseEnv i c cs Env.nil) = some (qcaseEnv i c cs Env.nil))
    (hevalpat : eval (patInternal i.name "next"
        (qcasePattern M.counterCount 0 c.counter c.test))
        (qcaseEnv i c cs Env.nil) st m b
        = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
          (.pair (.symbolOf i.name) (qcounterValue cs)), m, [])) :
    applyRemoval (patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i c cs Env.nil) m st b
      = some ⟨qcaseEnv i c cs Env.nil, removeTransition m ⟨i.name, [.internal]⟩,
        [traceRemove i.name [.internal]]⟩ := by
  simp only [applyRemoval, hbound, hevalpat, transitionKey_qcasePattern, List.nil_append]

/--
The insertion clause of the rule of a case that leads to the target of the
case: it inserts the internal transition that leads to the target.
-/
theorem applyInsertion_qcaseRule (M : QMachine) (i : QInstr) (c : QCase)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB i.name = true)
    (htarget : qplainNameB (qcaseTarget c) = true)
    (hfuel : 3 ≤ b.evalFuel)
    (hval : evalExpr ((b.evalFuel - 1) - 1)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c))
        (qcaseEnv i c cs Env.nil) st m
        = some (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs), m, [])) :
    applyInsertion (insInternal i.name (qcaseTarget c)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c)))
      .wildcard (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i c cs Env.nil) m st b
      = some ⟨qcaseEnv i c cs Env.nil,
        insertTransitions m [⟨i.name, .internal, qcaseTarget c,
          qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs)⟩],
        [traceInsert i.name .internal (qcaseTarget c)
          (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs))]⟩ := by
  have hname : (qcaseEnv i c cs Env.nil).lookup i.name = none := by
    refine qcaseEnv_lookup_plain i c cs Env.nil i.name hpl ?_
    simp [Env.lookup]
  have htgt : (qcaseEnv i c cs Env.nil).lookup (qcaseTarget c) = none := by
    refine qcaseEnv_lookup_plain i c cs Env.nil (qcaseTarget c) htarget ?_
    simp [Env.lookup]
  have hins : eval (insInternal i.name (qcaseTarget c)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c)))
        (qcaseEnv i c cs Env.nil) st m b
      = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
        (.pair (.symbolOf (qcaseTarget c))
          (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs))), m, []) :=
    eval_insInternal i.name (qcaseTarget c)
      (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c))
      (qcaseEnv i c cs Env.nil) st m b
      (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs)) hname htgt hval hfuel
  simp only [applyInsertion]
  have hwild : matchTerm .wildcard
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i c cs Env.nil) = some (qcaseEnv i c cs Env.nil) := by
    simp [matchTerm]
  simp only [hwild, hins, transitionsOf_insInternal]
  rfl

/--
The insertion clause of the rule of a case that goes on: it materialises the
internal transition of the target of the case.
-/
theorem applyInsertion_qcaseRule_target (M : QMachine) (i : QInstr) (c : QCase)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (htarget : qplainNameB (qcaseTarget c) = true)
    (hfuel : 3 ≤ b.evalFuel)
    (hval : evalExpr ((b.evalFuel - 1) - 1)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c))
        (qcaseEnv i c cs Env.nil) st m
        = some (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs), m, [])) :
    applyInsertion (insInternal (qcaseTarget c) (qcaseTarget c)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c)))
      .wildcard (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i c cs Env.nil) m st b
      = some ⟨qcaseEnv i c cs Env.nil,
        insertTransitions m [⟨qcaseTarget c, .internal, qcaseTarget c,
          qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs)⟩],
        [traceInsert (qcaseTarget c) .internal (qcaseTarget c)
          (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs))]⟩ := by
  have htgt : (qcaseEnv i c cs Env.nil).lookup (qcaseTarget c) = none := by
    refine qcaseEnv_lookup_plain i c cs Env.nil (qcaseTarget c) htarget ?_
    simp [Env.lookup]
  have hins : eval (insInternal (qcaseTarget c) (qcaseTarget c)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c)))
        (qcaseEnv i c cs Env.nil) st m b
      = some (.pair (.pair (.symbolOf (qcaseTarget c)) (.symbol .internal))
        (.pair (.symbolOf (qcaseTarget c))
          (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs))), m, []) :=
    eval_insInternal (qcaseTarget c) (qcaseTarget c)
      (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c))
      (qcaseEnv i c cs Env.nil) st m b
      (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs)) htgt htgt hval hfuel
  simp only [applyInsertion]
  have hwild : matchTerm .wildcard
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
      (qcaseEnv i c cs Env.nil) = some (qcaseEnv i c cs Env.nil) := by
    simp [matchTerm]
  simp only [hwild, hins, transitionsOf_insInternal]
  rfl

/--
The firing of the rule of a case of an instruction: the rule removes the
internal transition of the instruction and inserts the internal transition that
leads to the target of the case, together with the internal transition of that
target.
-/
theorem tryFireRule_qcaseRule_aux (M : QMachine) (i : QInstr) (c : QCase)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount)
    (hc : c.counter < M.counterCount)
    (htest : c.test.holdsOn cs c.counter)
    (htarget : qplainNameB (qcaseTarget c) = true)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel)
    (hval : ∀ (m' : Automaton), evalExpr ((b.evalFuel - 1) - 1)
        (qcaseValueExpr M.counterCount c.counter c.test (qcaseUpdates c))
        (qcaseEnv i c cs Env.nil) st m'
        = some (qcounterValue (qupdatedFrom (qcaseUpdates c) 0 cs), m', []))
    (hbound : matchTerm (patInternal i.name "next"
        (qcasePattern M.counterCount 0 c.counter c.test))
        (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
        (qcaseEnv i c cs Env.nil) = some (qcaseEnv i c cs Env.nil))
    (hevalpat : eval (patInternal i.name "next"
        (qcasePattern M.counterCount 0 c.counter c.test))
        (qcaseEnv i c cs Env.nil) st m b
        = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
          (.pair (.symbolOf i.name) (qcounterValue cs)), m, [])) :
    ∃ tr, tryFireRule (qcaseRule M i c)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) st m b
      = some ⟨qcaseEnv i c cs Env.nil, qcaseAutomaton i c cs m, tr⟩ := by
  have htype : typeCompatibleImpl
      (patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) = true := by
    simp [typeCompatibleImpl, patternType, valueType, patInternal, subject]
  have hguard : guardHolds none (qcaseEnv i c cs Env.nil) st m b = some (true, []) := by
    simp [guardHolds]
  have hfree : ∀ j, j < cs.length → (Env.nil).lookup (qcounterVarName j) = none := by
    intro j hj
    simp [Env.lookup]
  have hnext : (Env.nil).lookup "$next" = none := by
    simp [Env.lookup]
  have hmatch : matchTerm
      (patInternal i.name "next" (qcasePattern M.counterCount 0 c.counter c.test))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) Env.nil
      = some (qcaseEnv i c cs Env.nil) :=
    matchTerm_qcasePattern M i c cs Env.nil hpl hlen hc hfree hnext htest
  cases c with
  | mk counter test action =>
      cases action with
      | halt accepts =>
          have hrem : applyClause 3 (removal (patInternal i.name "next"
                (qcasePattern M.counterCount 0 counter test)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, test, .halt accepts⟩ cs Env.nil) m st b
              = some ⟨qcaseEnv i ⟨counter, test, .halt accepts⟩ cs Env.nil,
                  removeTransition m ⟨i.name, [.internal]⟩,
                  [traceRemove i.name [.internal]]⟩ := by
            simp only [applyClause]
            exact applyRemoval_qcaseRule M i ⟨counter, test, .halt accepts⟩ cs st m b
              hbound hevalpat
          have hins : applyClause 2 (insertion (insInternal i.name
                (qcaseTarget ⟨counter, test, .halt accepts⟩)
                (qcaseValueExpr M.counterCount counter test
                  (qcaseUpdates ⟨counter, test, .halt accepts⟩))))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, test, .halt accepts⟩ cs Env.nil)
              (removeTransition m ⟨i.name, [.internal]⟩) st b
              = some ⟨qcaseEnv i ⟨counter, test, .halt accepts⟩ cs Env.nil,
                  insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                    [⟨i.name, .internal, qcaseTarget ⟨counter, test, .halt accepts⟩,
                      qcounterValue (qupdatedFrom
                        (qcaseUpdates ⟨counter, test, .halt accepts⟩) 0 cs)⟩],
                  [traceInsert i.name .internal
                    (qcaseTarget ⟨counter, test, .halt accepts⟩)
                    (qcounterValue (qupdatedFrom
                      (qcaseUpdates ⟨counter, test, .halt accepts⟩) 0 cs))]⟩ := by
            simp only [applyClause]
            exact applyInsertion_qcaseRule M i ⟨counter, test, .halt accepts⟩ cs st
              (removeTransition m ⟨i.name, [.internal]⟩) b hpl htarget (by omega) (hval _)
          have hclauses : applyClauses b.rewriteFuel
                [removal (patInternal i.name "next"
                    (qcasePattern M.counterCount 0 counter test)),
                 insertion (insInternal i.name
                   (qcaseTarget ⟨counter, test, .halt accepts⟩)
                   (qcaseValueExpr M.counterCount counter test
                     (qcaseUpdates ⟨counter, test, .halt accepts⟩)))]
                (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
                (qcaseEnv i ⟨counter, test, .halt accepts⟩ cs Env.nil) m st b
              = some ⟨qcaseEnv i ⟨counter, test, .halt accepts⟩ cs Env.nil,
                  insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                    [⟨i.name, .internal, qcaseTarget ⟨counter, test, .halt accepts⟩,
                      qcounterValue (qupdatedFrom
                        (qcaseUpdates ⟨counter, test, .halt accepts⟩) 0 cs)⟩],
                  qcaseRuleTrace i ⟨counter, test, .halt accepts⟩ cs⟩ := by
            rw [show b.rewriteFuel = 4 from hrewrite]
            simp only [applyClauses]
            simp only [hrem]
            simp only [hins]
            simp only [List.append_nil]
            simp only [qcaseRuleTrace, qcaseTarget, qcaseUpdates, List.append_nil]
          have hauto : insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                [⟨i.name, .internal, qcaseTarget ⟨counter, test, .halt accepts⟩,
                  qcounterValue (qupdatedFrom
                    (qcaseUpdates ⟨counter, test, .halt accepts⟩) 0 cs)⟩]
              = qcaseAutomaton i ⟨counter, test, .halt accepts⟩ cs m := by
            simp only [qcaseAutomaton, insertTransitions, qcaseTarget, qcaseUpdates]
          simp only [tryFireRule, rule, qcaseRule, qcaseClauses, htype]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          simp only [hmatch, hguard]
          rw [hclauses]
          refine ⟨qcaseFireTrace M i ⟨counter, test, .halt accepts⟩ cs, ?_⟩
          simp only [Option.some.injEq]
          rw [hauto]
          rfl
      | goto target updates =>
          have hrem : applyClause 3 (removal (patInternal i.name "next"
                (qcasePattern M.counterCount 0 counter test)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil) m st b
              = some ⟨qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil,
                  removeTransition m ⟨i.name, [.internal]⟩,
                  [traceRemove i.name [.internal]]⟩ := by
            simp only [applyClause]
            exact applyRemoval_qcaseRule M i ⟨counter, test, .goto target updates⟩ cs st m b
              hbound hevalpat
          have hins : applyClause 2 (insertion (insInternal i.name target
                (qcaseValueExpr M.counterCount counter test updates)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil)
              (removeTransition m ⟨i.name, [.internal]⟩) st b
              = some ⟨qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil,
                  insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                    [⟨i.name, .internal, target,
                      qcounterValue (qupdatedFrom updates 0 cs)⟩],
                  [traceInsert i.name .internal target
                    (qcounterValue (qupdatedFrom updates 0 cs))]⟩ := by
            simp only [applyClause]
            exact applyInsertion_qcaseRule M i ⟨counter, test, .goto target updates⟩ cs st
              (removeTransition m ⟨i.name, [.internal]⟩) b hpl htarget (by omega) (hval _)
          have hins2 : applyClause 1 (insertion (insInternal target target
                (qcaseValueExpr M.counterCount counter test updates)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil)
              (insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                [⟨i.name, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩]) st b
              = some ⟨qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil,
                  insertTransitions (insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                    [⟨i.name, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩])
                    [⟨target, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩],
                  [traceInsert target .internal target
                    (qcounterValue (qupdatedFrom updates 0 cs))]⟩ := by
            simp only [applyClause]
            exact applyInsertion_qcaseRule_target M i ⟨counter, test, .goto target updates⟩ cs st
              _ b htarget (by omega) (hval _)
          have hclauses : applyClauses b.rewriteFuel
                [removal (patInternal i.name "next"
                    (qcasePattern M.counterCount 0 counter test)),
                 insertion (insInternal i.name target
                   (qcaseValueExpr M.counterCount counter test updates)),
                 insertion (insInternal target target
                   (qcaseValueExpr M.counterCount counter test updates))]
                (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
                (qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil) m st b
              = some ⟨qcaseEnv i ⟨counter, test, .goto target updates⟩ cs Env.nil,
                  insertTransitions (insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                    [⟨i.name, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩])
                    [⟨target, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩],
                  qcaseRuleTrace i ⟨counter, test, .goto target updates⟩ cs⟩ := by
            rw [show b.rewriteFuel = 4 from hrewrite]
            simp only [applyClauses]
            simp only [hrem]
            simp only [hins]
            simp only [hins2]
            simp only [List.append_nil]
            simp only [qcaseRuleTrace, qcaseTarget, qcaseUpdates]
          have hauto : insertTransitions (insertTransitions (removeTransition m ⟨i.name, [.internal]⟩)
                [⟨i.name, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩])
                [⟨target, .internal, target, qcounterValue (qupdatedFrom updates 0 cs)⟩]
              = qcaseAutomaton i ⟨counter, test, .goto target updates⟩ cs m := by
            simp only [qcaseAutomaton, insertTransitions, qcaseTarget, qcaseUpdates]
          simp only [tryFireRule, rule, qcaseRule, qcaseClauses, qcaseTarget, qcaseUpdates,
            htype]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          simp only [hmatch, hguard]
          rw [hclauses]
          refine ⟨qcaseFireTrace M i ⟨counter, test, .goto target updates⟩ cs, ?_⟩
          simp only [Option.some.injEq]
          rw [hauto]
          rfl

/--
The firing of the rule of a case of an instruction, when the case applies: the
rule removes the internal transition of the instruction and inserts the internal
transition that leads to the target of the case, together with the internal
transition of that target.

The fuel of the evaluation is at least twice the number of the counters of the
machine plus six, and the fuel of the rewriting is four.
-/
theorem tryFireRule_qcaseRule (M : QMachine) (i : QInstr) (c : QCase)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB i.name = true)
    (hk : 1 ≤ M.counterCount)
    (hlen : cs.length = M.counterCount)
    (hc : c.counter < M.counterCount)
    (htest : c.test.holdsOn cs c.counter)
    (htarget : qplainNameB (qcaseTarget c) = true)
    (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∃ tr, tryFireRule (qcaseRule M i c)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) st m b
      = some ⟨qcaseEnv i c cs Env.nil, qcaseAutomaton i c cs m, tr⟩ := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have htest' : qcounterAt cs counter = n := by
            simp only [QTest.holdsOn] at htest
            exact htest
          have hbound : matchTerm
              (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.is n)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil)
              = some (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) :=
            matchTerm_qcasePattern_bound_is M i counter n action cs Env.nil hpl hlen hc htest'
          have hevalpat : eval
              (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.is n)))
              (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m b
              = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
                (.pair (.symbolOf i.name) (qcounterValue cs)), m, []) :=
            eval_qcaseRulePattern_is M i counter n action cs st m b hpl hk hlen hc
              htest' (by omega)
          have hval : ∀ (m' : Automaton), evalExpr ((b.evalFuel - 1) - 1)
                (qcaseValueExpr M.counterCount counter (.is n)
                  (qcaseUpdates ⟨counter, .is n, action⟩))
                (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m'
                = some (qcounterValue (qupdatedFrom
                    (qcaseUpdates ⟨counter, .is n, action⟩) 0 cs), m', []) := by
            intro m'
            have henv' : ∀ j, j < M.counterCount → j ≠ counter →
                (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil).lookup (qcounterVarName j)
                  = some (.int (qcounterAt cs j)) := by
              intro j hj hne
              exact qcaseEnv_lookup_is i counter n action cs Env.nil j (by omega) hne
            have h := eval_qcaseValueExpr_is_fuel M.counterCount counter n
              (qcaseUpdates ⟨counter, .is n, action⟩) cs
              (qcaseEnv i ⟨counter, .is n, action⟩ cs Env.nil) st m'
              ((b.evalFuel - 1) - 1) hlen (by omega) htest' henv' (by omega)
            exact h
          obtain ⟨tr, hfire⟩ := tryFireRule_qcaseRule_aux M i ⟨counter, .is n, action⟩ cs st m b
            hpl hlen hc htest' htarget hrewrite hfuel hval hbound hevalpat
          exact ⟨tr, hfire⟩
      | other =>
          have hbound : matchTerm
              (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.other)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil)
              = some (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) :=
            matchTerm_qcasePattern_bound_other M i counter action cs Env.nil hpl hlen
          have hevalpat : eval
              (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.other)))
              (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m b
              = some (.pair (.pair (.symbolOf i.name) (.symbol .internal))
                (.pair (.symbolOf i.name) (qcounterValue cs)), m, []) :=
            eval_qcaseRulePattern_other M i counter action cs st m b hpl hk hlen (by omega)
          have hval : ∀ (m' : Automaton), evalExpr ((b.evalFuel - 1) - 1)
                (qcaseValueExpr M.counterCount counter (.other)
                  (qcaseUpdates ⟨counter, .other, action⟩))
                (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m'
                = some (qcounterValue (qupdatedFrom
                    (qcaseUpdates ⟨counter, .other, action⟩) 0 cs), m', []) := by
            intro m'
            have henv' : ∀ j, j < M.counterCount →
                (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil).lookup (qcounterVarName j)
                  = some (.int (qcounterAt cs j)) := by
              intro j hj
              exact qcaseEnv_lookup_other i counter action cs Env.nil j (by omega)
            have h := eval_qcaseValueExpr_other_fuel M.counterCount counter
              (qcaseUpdates ⟨counter, .other, action⟩) cs
              (qcaseEnv i ⟨counter, .other, action⟩ cs Env.nil) st m'
              ((b.evalFuel - 1) - 1) hlen henv' (by omega)
            exact h
          obtain ⟨tr, hfire⟩ := tryFireRule_qcaseRule_aux M i ⟨counter, .other, action⟩ cs st m b
            hpl hlen hc (by simp [QTest.holdsOn]) htarget hrewrite hfuel hval hbound hevalpat
          exact ⟨tr, hfire⟩


/-! ## The selection of the rule of a case -/

/-- The test of a case is the fallback case when the case is the fallback
case. -/
theorem QTest.eq_other_true (t : QTest) (h : (t == .other) = true) :
    (t != .other) = false := by
  simp [bne, h]

/-- The test of a case is the fallback case when it is equal to the fallback
case. -/
theorem QTest.eq_other_of_beq (t : QTest) (h : (t == .other) = true) : t = .other := by
  cases t with
  | is n => exact Bool.noConfusion h
  | other => rfl

/-- The test of a case is not the fallback case when the case is not the
fallback case. -/
theorem QTest.eq_other_false (t : QTest) (h : (t != .other) = true) :
    (t == .other) = false := by
  simp only [bne] at h
  cases hb : (t == .other) <;> simp_all

/-- The rule of a case matches the internal transition of the instruction when
the test of the case holds.

The tested counter must be one of the counters of the machine: otherwise the
pattern of the case would hold no literal, and the rule would match every
value.
-/
def qcaseMatches (M : QMachine) (cs : List Int) (c : QCase) : Prop :=
  match c.test with
  | .is n => c.counter < M.counterCount ∧ qcounterAt cs c.counter = n
  | .other => True

/-- A plain name does not match the internal marker. -/
theorem matchTerm_sym_internal_none (name : String) (env : Env)
    (h : qplainNameB name = true) :
    matchTerm (.sym name) (.symbol .internal) env = none := by
  have hnames := qplainNameB_eq name h
  simp [matchTerm, matchSym, hnames.1, hnames.2.1, hnames.2.2, matchLiteralSymbol]

/-- A plain name does not match the symbol of another name. -/
theorem matchTerm_sym_literal_ne (name value : String) (env : Env)
    (h : qplainNameB name = true) (hne : name ≠ value) :
    matchTerm (.sym name) (.symbolOf value) env = none := by
  have hnames := qplainNameB_eq name h
  have hne' : value ≠ name := fun h => hne h.symm
  simp [matchTerm, matchSym, hnames.1, hnames.2.1, hnames.2.2, matchLiteralSymbol,
    Value.symbolOf, hne']

/--
The rule of the loading phase does not match the internal transition of an
instruction: the label of the transition is the internal marker, and not the
symbol the rule reads.
-/
theorem matchTerm_qloadPattern_none (M : QMachine) (name : String) (cs : List Int) (env : Env)
    (hne : name ≠ qloadName) :
    matchTerm (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount))
      (subject (Transition.mk name .internal name (qcounterValue cs))) env = none := by
  have hsrc : matchTerm (.sym qloadName) (.symbolOf name) env = none :=
    matchTerm_sym_literal_ne qloadName name env (by simp [qplainNameB, qloadName])
      (fun h => hne h.symm)
  have hleft : matchTerm (.pair (.sym qloadName) (.sym loadSymbol))
      (.pair (.symbolOf name) (.symbol .internal)) env = none :=
    matchTerm_pair_none _ _ _ _ _ hsrc
  simp only [patLit, subject]
  exact matchTerm_arrow_none _ _ _ _ _ hleft

/--
The rule of the marker does not match the internal transition of an
instruction: the label of the transition is the internal marker, and not the
symbol the rule reads.
-/
theorem matchTerm_qmarkerPattern_none (M : QMachine) (name : String) (cs : List Int) (env : Env)
    (hne : name ≠ qloadName) :
    matchTerm (patLit qloadName markerName "to" (qloadPattern M.counterCount))
      (subject (Transition.mk name .internal name (qcounterValue cs))) env = none := by
  have hsrc : matchTerm (.sym qloadName) (.symbolOf name) env = none :=
    matchTerm_sym_literal_ne qloadName name env (by simp [qplainNameB, qloadName])
      (fun h => hne h.symm)
  have hleft : matchTerm (.pair (.sym qloadName) (.sym markerName))
      (.pair (.symbolOf name) (.symbol .internal)) env = none :=
    matchTerm_pair_none _ _ _ _ _ hsrc
  simp only [patLit, subject]
  exact matchTerm_arrow_none _ _ _ _ _ hleft

/--
The rule of a case of an instruction does not match the internal transition of
another instruction: the source of the transition is not the source the rule
names.
-/
theorem matchTerm_qcasePattern_none_source (M : QMachine) (j : QInstr) (c : QCase)
    (name : String) (cs : List Int) (env : Env)
    (hpl : qplainNameB j.name = true) (hne : j.name ≠ name) :
    matchTerm (patInternal j.name "next" (qcasePattern M.counterCount 0 c.counter c.test))
      (subject (Transition.mk name .internal name (qcounterValue cs))) env = none := by
  have hsrc : matchTerm (.sym j.name) (.symbolOf name) env = none :=
    matchTerm_sym_literal_ne j.name name env hpl hne
  have hleft : matchTerm (.pair (.sym j.name) .epsilon)
      (.pair (.symbolOf name) (.symbol .internal)) env = none :=
    matchTerm_pair_none _ _ _ _ _ hsrc
  simp only [patInternal, subject]
  exact matchTerm_arrow_none _ _ _ _ _ hleft

/--
The rule of a case that tests a counter does not match the internal transition
of the instruction when the test does not hold: the counter the test is made on
is matched by the literal of the test, and the two are different.
-/
theorem matchTerm_qcasePattern_is_none (M : QMachine) (i : QInstr) (cs : List Int) (p : Nat)
    (n : Int) (env : Env) (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount) (hp : p < M.counterCount)
    (hnext : env.lookup "$next" = none)
    (hne : qcounterAt cs p ≠ n) :
    matchTerm (patInternal i.name "next" (qcasePattern M.counterCount 0 p (.is n)))
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) env = none := by
  have hsrc : matchTerm (.pair (.sym i.name) .epsilon)
      (.pair (.symbolOf i.name) (.symbol .internal)) env = some env :=
    matchTerm_qcaseSource i.name env hpl
  have hnext' : matchTerm (.sym "$next") (.symbolOf i.name) env
      = some (env.insert "$next" (.symbolOf i.name)) :=
    matchTerm_sym_var_fresh "$next" (.symbolOf i.name) env (by simp) (by simp) hnext
  have hval : matchTerm (qcounterPatternFrom M.counterCount 0 p (.int n)) (qcounterValue cs)
      (env.insert "$next" (.symbolOf i.name)) = none := by
    refine matchTerm_qcounterPatternFrom_none M.counterCount 0 p cs n
      (env.insert "$next" (.symbolOf i.name)) hlen (by omega) (by omega) ?_
    simpa using hne
  have hright : matchTerm (.pair (.sym "$next") (qcounterPatternFrom M.counterCount 0 p (.int n)))
      (.pair (.symbolOf i.name) (qcounterValue cs)) env = none :=
    matchTerm_pair_none' _ _ _ _ _ _ hnext' hval
  simp only [patInternal, subject, qcasePattern]
  rw [show "$" ++ "next" = "$next" from rfl]
  rw [matchTerm_arrow _ _ _ _ _ _ hsrc]
  exact hright

/-- A rule whose pattern does not match does not fire. -/
theorem tryFireRule_none_of_match_none (pattern : Expr) (guard : Option Expr) (clauses : List Clause)
    (subject : Value) (st : String) (m : Automaton) (b : Budget)
    (h : matchTerm pattern subject Env.nil = none) :
    tryFireRule ⟨pattern, guard, clauses⟩ subject st m b = none := by
  simp only [tryFireRule]
  rw [h]
  simp only [ite_self]

/-- The rule of the loading phase does not fire against an internal transition. -/
theorem tryFireRule_qloadRule_none (M : QMachine) (name : String) (cs : List Int)
    (st : String) (m : Automaton) (b : Budget) (hne : name ≠ qloadName) :
    tryFireRule (qloadRule M) (subject (Transition.mk name .internal name (qcounterValue cs)))
      st m b = none := by
  simp only [qloadRule, rule]
  exact tryFireRule_none_of_match_none
    (patLit qloadName loadSymbol "to" (qloadPattern M.counterCount)) none _
    (subject (Transition.mk name .internal name (qcounterValue cs))) st m b
    (matchTerm_qloadPattern_none M name cs Env.nil hne)

/-- The rule of the marker does not fire against an internal transition. -/
theorem tryFireRule_qmarkerRule_none (M : QMachine) (name : String) (cs : List Int)
    (st : String) (m : Automaton) (b : Budget) (hne : name ≠ qloadName) :
    tryFireRule (qmarkerRule M) (subject (Transition.mk name .internal name (qcounterValue cs)))
      st m b = none := by
  simp only [qmarkerRule, rule]
  exact tryFireRule_none_of_match_none
    (patLit qloadName markerName "to" (qloadPattern M.counterCount)) none _
    (subject (Transition.mk name .internal name (qcounterValue cs))) st m b
    (matchTerm_qmarkerPattern_none M name cs Env.nil hne)

/--
The rule of a case of an instruction does not fire against the internal
transition of another instruction.
-/
theorem tryFireRule_qcaseRule_none_source (M : QMachine) (j : QInstr) (c : QCase)
    (name : String) (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB j.name = true) (hne : j.name ≠ name) :
    tryFireRule (qcaseRule M j c) (subject (Transition.mk name .internal name (qcounterValue cs)))
      st m b = none := by
  simp only [qcaseRule, rule]
  exact tryFireRule_none_of_match_none
    (patInternal j.name "next" (qcasePattern M.counterCount 0 c.counter c.test)) none _
    (subject (Transition.mk name .internal name (qcounterValue cs))) st m b
    (matchTerm_qcasePattern_none_source M j c name cs Env.nil hpl hne)

/--
The rule of a case of an instruction does not fire against the internal
transition of the instruction when the case does not match: the test of the
case does not hold.
-/
theorem tryFireRule_qcaseRule_none (M : QMachine) (i : QInstr) (c : QCase)
    (cs : List Int) (st : String) (m : Automaton) (b : Budget)
    (hpl : qplainNameB i.name = true)
    (hlen : cs.length = M.counterCount)
    (hc : c.counter < M.counterCount)
    (hnomatch : ¬ qcaseMatches M cs c) :
    tryFireRule (qcaseRule M i c)
      (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) st m b = none := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have hne : qcounterAt cs counter ≠ n := by
            intro heq
            apply hnomatch
            exact ⟨hc, heq⟩
          have hmatch : matchTerm (patInternal i.name "next"
              (qcasePattern M.counterCount 0 counter (.is n)))
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) Env.nil = none :=
            matchTerm_qcasePattern_is_none M i cs counter n Env.nil hpl hlen hc
              (by simp [Env.lookup]) hne
          simp only [qcaseRule, rule]
          exact tryFireRule_none_of_match_none
            (patInternal i.name "next" (qcasePattern M.counterCount 0 counter (.is n))) none _
            (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) st m b hmatch
      | other =>
          exact (hnomatch trivial).elim

/-- The test of a case holds on the counters when it holds on the counter. -/
theorem QTest.holdsOn_of_holds (t : QTest) (cs : List Int) (p : Nat)
    (h : t.holds (qcounterAt cs p) = true) : t.holdsOn cs p := by
  cases t with
  | is n =>
      simp only [QTest.holdsOn]
      simp only [QTest.holds] at h
      simpa only [beq_iff_eq] using h
  | other =>
      simp [QTest.holds] at h

/--
A case whose test does not hold, and which is not the fallback case, does not
match the internal transition of the instruction.
-/
theorem qcaseMatches_false (M : QMachine) (cs : List Int) (c : QCase)
    (hc : c.counter < M.counterCount)
    (hnotfb : (c.test != .other) = true)
    (hholds : c.test.holds (qcounterAt cs c.counter) = false) :
    ¬ qcaseMatches M cs c := by
  cases c with
  | mk counter test action =>
      cases test with
      | is n =>
          have hne : qcounterAt cs counter ≠ n := by
            intro heq
            have h3 : QTest.holds (.is n) (qcounterAt cs counter) = true := by
              simp [QTest.holds, heq]
            rw [h3] at hholds
            exact Bool.noConfusion hholds
          intro hm
          have hm' : counter < M.counterCount ∧ qcounterAt cs counter = n := hm
          exact hne hm'.2
      | other =>
          exact Bool.noConfusion hnotfb

/-- Every case of a well-formed list of cases tests a counter that exists. -/
theorem QCases.CountersBelowB_mem (n : Nat) (cases : List QCase)
    (h : QCases.CountersBelowB n cases = true) (c : QCase) (hc : c ∈ cases) :
    c.counter < n := by
  induction cases with
  | nil => simp at hc
  | cons c' cases ih =>
      simp only [QCases.CountersBelowB, Bool.and_eq_true] at h
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact of_decide_eq_true h.1
      · exact ih h.2 hc

/--
The head of a list of well-formed cases is not the fallback case, when the
list has more than one case.
-/
theorem QCases.WellFormedB_head_not_fallback (c : QCase) (rest : List QCase)
    (hwf : QCases.WellFormedB (c :: rest) = true) (hrest : rest ≠ []) :
    (c.test != .other) = true := by
  simp only [QCases.WellFormedB] at hwf
  simp only [Bool.and_eq_true] at hwf
  exact hwf.1

/-- The case of a list of cases that applies to a configuration: the first one
whose test holds, or the fallback case when no test holds. -/
def qcasesApplicable (cases : List QCase) (σ : QConfig) : Option QCase :=
  match cases.find? (fun c => c.test.holds (qcounterAt σ.counters c.counter)) with
  | some c => some c
  | none => cases.find? (fun c => c.test == .other)

/-- The case of the instruction that applies is the case of its list of cases
that applies. -/
theorem qcasesApplicable_eq (i : QInstr) (σ : QConfig) :
    qcasesApplicable i.cases σ = QInstr.applicable i σ := rfl

/--
The tail of a well-formed list of cases, when it is not empty, is well formed.
-/
theorem QCases.WellFormedB_tail : ∀ (cs : List QCase),
    QCases.WellFormedB cs = true → ∀ (c : QCase) (rest : List QCase),
      cs = c :: rest → rest ≠ [] → QCases.WellFormedB rest = true := by
  intro cs h c rest hcs hne
  rw [hcs] at h
  cases rest with
  | nil => exact (hne rfl).elim
  | cons e rest =>
      have h' := h
      change (!c.isFallback && QCases.WellFormedB (e :: rest) = true) at h'
      simp only [Bool.and_eq_true] at h'
      exact h'.2

/--
The rule of the case that applies is the first rule of the cases of the
instruction that fires.
-/
theorem fireOnce_qinstrRules_aux (M : QMachine) (i : QInstr) (cs : List Int) (m : Automaton)
    (b : Budget) (hpl : qplainNameB i.name = true) (hk : 1 ≤ M.counterCount)
    (hlen : cs.length = M.counterCount) (hrewrite : b.rewriteFuel = 4)
    (hfuel : 2 * M.counterCount + 6 ≤ b.evalFuel) :
    ∀ (cases : List QCase) (c : QCase),
      QCases.WellFormed cases → QCases.CountersBelow M.counterCount cases →
      qcasesApplicable cases ⟨i.name, cs⟩ = some c →
      qplainNameB (qcaseTarget c) = true →
      ∃ tr, fireOnce (cases.map (fun c' => qcaseRule M i c'))
          (subject (Transition.mk i.name .internal i.name (qcounterValue cs))) i.name m b
        = some ⟨qcaseEnv i c cs Env.nil, qcaseAutomaton i c cs m, tr⟩ := by
  intro cases
  induction cases with
  | nil =>
      intro c hwf hbelow happ htarget
      simp [qcasesApplicable] at happ
  | cons c' rest ih =>
      intro c hwf hbelow happ htarget
      by_cases hp : c'.test.holds (qcounterAt cs c'.counter) = true
      · -- the test of the head holds: the head is the case that applies
        have hhead : qcasesApplicable (c' :: rest) ⟨i.name, cs⟩ = some c' := by
          simp [qcasesApplicable, hp]
        have hc : c' = c := by
          rw [hhead] at happ
          exact Option.some.inj happ
        have hbelow' : c'.counter < M.counterCount :=
          QCases.CountersBelowB_mem M.counterCount (c' :: rest) hbelow c' List.mem_cons_self
        have htest' : c'.test.holdsOn cs c'.counter :=
          QTest.holdsOn_of_holds c'.test cs c'.counter hp
        have htarget' : qplainNameB (qcaseTarget c') = true := by
          rw [hc]
          exact htarget
        obtain ⟨tr, hfire⟩ := tryFireRule_qcaseRule M i c' cs i.name m b hpl hk hlen
          hbelow' htest' htarget' hrewrite hfuel
        refine ⟨tr, ?_⟩
        simp only [fireOnce, List.map_cons]
        rw [hfire]
        rw [hc]
      · -- the test of the head does not hold
        by_cases hfb : (c'.test == .other) = true
        · -- the head is the fallback case: it is the last case of the instruction
          have hrest : rest = [] := by
            by_contra hne
            have hnotfb := QCases.WellFormedB_head_not_fallback c' rest hwf hne
            have hne' : (c'.test != .other) = false := QTest.eq_other_true c'.test hfb
            rw [hne'] at hnotfb
            exact Bool.noConfusion hnotfb
          subst hrest
          have hp' : c'.test.holds (qcounterAt cs c'.counter) = false :=
            Bool.eq_false_of_ne_true hp
          have hhead : qcasesApplicable [c'] ⟨i.name, cs⟩ = some c' := by
            simp [qcasesApplicable, hp', hfb]
          have hc : c' = c := by
            rw [hhead] at happ
            exact Option.some.inj happ
          have hbelow' : c'.counter < M.counterCount :=
            QCases.CountersBelowB_mem M.counterCount [c'] hbelow c' (by simp)
          have htest' : c'.test.holdsOn cs c'.counter := by
            rw [QTest.eq_other_of_beq c'.test hfb]
            simp [QTest.holdsOn]
          have htarget' : qplainNameB (qcaseTarget c') = true := by
            rw [hc]
            exact htarget
          obtain ⟨tr, hfire⟩ := tryFireRule_qcaseRule M i c' cs i.name m b hpl hk hlen
            hbelow' htest' htarget' hrewrite hfuel
          refine ⟨tr, ?_⟩
          simp only [fireOnce, List.map_cons]
          rw [hfire]
          rw [hc]
        · -- the head is not the fallback case: it does not match, and the case
          -- that applies is in the tail
          have hp' : c'.test.holds (qcounterAt cs c'.counter) = false :=
            Bool.eq_false_of_ne_true hp
          have hnotfb : (c'.test != .other) = true := by
            have hne : (c'.test == .other) = false := Bool.eq_false_of_ne_true hfb
            simp [bne, hne]
          have hbelow' : c'.counter < M.counterCount :=
            QCases.CountersBelowB_mem M.counterCount (c' :: rest) hbelow c' List.mem_cons_self
          have hnomatch : ¬ qcaseMatches M cs c' :=
            qcaseMatches_false M cs c' hbelow' hnotfb hp'
          have hnone : tryFireRule (qcaseRule M i c')
              (subject (Transition.mk i.name .internal i.name (qcounterValue cs)))
              i.name m b = none :=
            tryFireRule_qcaseRule_none M i c' cs i.name m b hpl hlen hbelow' hnomatch
          have hfind1 : (c' :: rest).find? (fun x => x.test.holds (qcounterAt cs x.counter))
                = rest.find? (fun x => x.test.holds (qcounterAt cs x.counter)) := by
            simp [hp']
          have hfind2 : (c' :: rest).find? (fun x => x.test == .other)
                = rest.find? (fun x => x.test == .other) := by
            have hne : (c'.test == .other) = false := Bool.eq_false_of_ne_true hfb
            simp [hne]
          have happ_eq : qcasesApplicable (c' :: rest) ⟨i.name, cs⟩
              = qcasesApplicable rest ⟨i.name, cs⟩ := by
            unfold qcasesApplicable
            rw [hfind1, hfind2]
          have happ' : qcasesApplicable rest ⟨i.name, cs⟩ = some c := by
            rw [happ_eq] at happ
            exact happ
          have hrest : rest ≠ [] := by
            intro hrest
            subst hrest
            simp [qcasesApplicable] at happ'
          have hwf' : QCases.WellFormed rest := by
            simp only [QCases.WellFormed]
            exact QCases.WellFormedB_tail (c' :: rest) hwf c' rest rfl hrest
          have hbelow'' : QCases.CountersBelow M.counterCount rest := by
            simp only [QCases.CountersBelow] at hbelow
            simp only [QCases.CountersBelowB, Bool.and_eq_true] at hbelow
            exact hbelow.2
          obtain ⟨tr, hfire⟩ := ih c hwf' hbelow'' happ' htarget
          refine ⟨tr, ?_⟩
          simp only [fireOnce, List.map_cons]
          rw [hnone]
          exact hfire

end

end Quiver
