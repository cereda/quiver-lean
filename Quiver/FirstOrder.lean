/-
Copyright (c) 2026 Paulo Roberto Massa Cereda
SPDX-License-Identifier: GPL-3.0-or-later
-/

module

public import Quiver.Syntax
public import Quiver.Eval
public import Quiver.EvalMono
public import Quiver.CounterSim

public import Mathlib.Data.Nat.Init

/-!
# The evaluation of a first-order term

The interpreter of the reference implementation evaluates the terms of the
rules without a budget of their own, and the evaluation of a term that applies
a closure to an argument may never end.  The formalisation is a bounded model:
its evaluator has a fuel, and the fuel runs out.

The fuel is only needed by the applications.  Every other term is evaluated by
a recursion on the term itself, and the recursion ends as soon as the fuel is
at least the depth of the term.  This module makes the distinction explicit.

The *first-order fragment* of the language is the fragment of the terms that
mention no function: no abstraction and no application.  The evaluation of a
term of that fragment is a structural recursion on the term, and the module
proves that the evaluation of such a term does not change when the fuel grows,
as soon as the fuel is at least the depth of the term
(`evalExpr_firstOrder_stable`).  The evaluation of a first-order term is thus
a function of the term and of its context, and not of the fuel: the fuel of
the evaluation is an artefact of the bounded model, for the terms of that
fragment.

The module also gives the depth of the terms of the encoding of a counter
machine, and shows that they are first-order: the terms of the encoding
mention no function, and their depth is at most the number of the counters of
the machine plus a constant.  The constant is the one the budget of the
encoding uses.
-/

namespace Quiver

@[expose] public section

/-! ## The first-order fragment -/

/--
True when the term mentions no function: it has no abstraction and no
application.

The evaluation of an abstraction does not evaluate its body, and so a
function in the term is not by itself a problem; but the evaluation of an
application evaluates the body of the closure it applies, and that body may
be the application itself.  The fragment below has neither, and its
evaluation is a recursion on the term.
-/
def Expr.isFirstOrder : Expr → Bool
  | .sym _ => true
  | .epsilon => true
  | .pair l r => l.isFirstOrder && r.isFirstOrder
  | .seq items => items.all Expr.isFirstOrder
  | .arrow l r => l.isFirstOrder && r.isFirstOrder
  | .plus l r => l.isFirstOrder && r.isFirstOrder
  | .minus l r => l.isFirstOrder && r.isFirstOrder
  | .int _ => true
  | .bind _ _ => true
  | .wildcard => true
  | .bool _ => true
  | .lam _ _ => false
  | .app _ _ => false
  | .emit e => e.isFirstOrder
  | .stateRef => true
  | .transitionsFrom s => s.isFirstOrder
  | .targetsFrom s => s.isFirstOrder
  | .symbolsFrom s => s.isFirstOrder
  | .isEmpty e => e.isFirstOrder
  | .size e => e.isFirstOrder
  | .setOf e => e.isFirstOrder
  | .union l r => l.isFirstOrder && r.isFirstOrder
  | .intersection l r => l.isFirstOrder && r.isFirstOrder
  | .difference l r => l.isFirstOrder && r.isFirstOrder
  | .contains s e => s.isFirstOrder && e.isFirstOrder
  | .cloneAutomaton => true
  | .freshState => true

-- The depth of a term, and the depth of a list of terms, are defined together:
-- the depth of a sequence literal is the depth of its items, and the depth of
-- a list is one more than the depth of its deepest term.
mutual

/-- The depth of a term. -/
def Expr.depth : Expr → Nat
  | .sym _ => 1
  | .epsilon => 1
  | .pair l r => 1 + max l.depth r.depth
  | .seq items => 1 + List.exprDepth items
  | .arrow l r => 1 + max l.depth r.depth
  | .plus l r => 1 + max l.depth r.depth
  | .minus l r => 1 + max l.depth r.depth
  | .int _ => 1
  | .bind _ _ => 1
  | .wildcard => 1
  | .bool _ => 1
  | .lam _ _ => 1
  | .app fn arg => 1 + max fn.depth arg.depth
  | .emit e => 1 + e.depth
  | .stateRef => 1
  | .transitionsFrom s => 1 + s.depth
  | .targetsFrom s => 1 + s.depth
  | .symbolsFrom s => 1 + s.depth
  | .isEmpty e => 1 + e.depth
  | .size e => 1 + e.depth
  | .setOf e => 1 + e.depth
  | .union l r => 1 + max l.depth r.depth
  | .intersection l r => 1 + max l.depth r.depth
  | .difference l r => 1 + max l.depth r.depth
  | .contains s e => 1 + max s.depth e.depth
  | .cloneAutomaton => 1
  | .freshState => 1

/--
The depth of a list of terms: one more than the depth of its deepest term.

The list itself costs one unit of fuel, and so the depth of the empty list is
one.
-/
def List.exprDepth : List Expr → Nat
  | [] => 1
  | e :: es => 1 + max e.depth (List.exprDepth es)

end

/-- Every term is at least as deep as one. -/
theorem Expr.depth_pos (e : Expr) : 1 ≤ e.depth := by
  cases e <;> simp [Expr.depth]

/-- Every list of terms is at least as deep as one. -/
theorem List.exprDepth_pos (items : List Expr) : 1 ≤ List.exprDepth items := by
  cases items with
  | nil => simp [List.exprDepth]
  | cons e es =>
    simp only [List.exprDepth]
    omega

/-- Every term of a list is at most as deep as the list. -/
theorem List.depth_le_exprDepth : ∀ (items : List Expr) (e : Expr),
    e ∈ items → e.depth ≤ List.exprDepth items := by
  intro items
  induction items with
  | nil => intro e h; simp at h
  | cons x xs ih =>
    intro e h
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h
      simp only [List.exprDepth]
      omega
    · have hle := ih e h
      simp only [List.exprDepth] at hle ⊢
      omega

/-! ## The stability of the evaluation of a first-order term -/

/--
The stability of the evaluation of a first-order term, in its two halves: the
evaluation of a term, and the evaluation of the items of a sequence.

The statement is the conjunction of the two halves, and the bound on the depth
is the parameter of the induction: the subterms of a term are strictly less
deep than the term, and so the induction on the depth is well founded.
-/
def FirstOrderStable (d : Nat) : Prop :=
  (∀ (e : Expr), e.depth ≤ d → ∀ (n : Nat), e.depth ≤ n → e.isFirstOrder = true →
    ∀ (env : Env) (st : String) (m : Automaton),
      evalExpr n e env st m = evalExpr (n + 1) e env st m) ∧
  (∀ (items : List Expr), List.exprDepth items ≤ d → ∀ (n : Nat),
    List.exprDepth items ≤ n → items.all Expr.isFirstOrder = true →
    ∀ (env : Env) (st : String) (m : Automaton),
      evalSeqItems n items env st m = evalSeqItems (n + 1) items env st m)

/--
The evaluation of a first-order term does not change when the fuel grows, as
soon as the fuel is at least the depth of the term.

The proof is an induction on the depth of the term, and it is mutual over the
evaluation of a term and the evaluation of the items of a sequence, because a
sequence literal evaluates its items.
-/
theorem firstOrderStable : ∀ d : Nat, FirstOrderStable d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    constructor
    · intro e hed n hdepth hfirst env st m
      cases n with
      | zero =>
        have hpos := Expr.depth_pos e
        omega
      | succ k =>
        cases e with
        | sym name =>
          simp only [evalExpr]
        | epsilon =>
          simp only [evalExpr]
        | pair l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | seq items =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hitems : List.exprDepth items ≤ k := by omega
          simp only [Expr.isFirstOrder] at hfirst
          rw [(ih (List.exprDepth items) (by omega)).2 items (by omega) k hitems hfirst
            env st m]
        | arrow l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | plus l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | minus l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | int k' =>
          simp only [evalExpr]
        | bind name e =>
          simp only [evalExpr]
        | wildcard =>
          simp only [evalExpr]
        | bool b =>
          simp only [evalExpr]
        | lam params body =>
          simp only [Expr.isFirstOrder, Bool.false_eq_true] at hfirst
        | app fn arg =>
          simp only [Expr.isFirstOrder, Bool.false_eq_true] at hfirst
        | emit e =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : e.depth ≤ k := by omega
          have he := (ih e.depth (by omega)).1 e (by omega) k hdl hfirst env st m
          rw [he]
        | stateRef =>
          simp only [evalExpr]
        | transitionsFrom s =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : s.depth ≤ k := by omega
          have hs := (ih s.depth (by omega)).1 s (by omega) k hdl hfirst env st m
          rw [hs]
        | targetsFrom s =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : s.depth ≤ k := by omega
          have hs := (ih s.depth (by omega)).1 s (by omega) k hdl hfirst env st m
          rw [hs]
        | symbolsFrom s =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : s.depth ≤ k := by omega
          have hs := (ih s.depth (by omega)).1 s (by omega) k hdl hfirst env st m
          rw [hs]
        | isEmpty e =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : e.depth ≤ k := by omega
          have he := (ih e.depth (by omega)).1 e (by omega) k hdl hfirst env st m
          rw [he]
        | size e =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : e.depth ≤ k := by omega
          have he := (ih e.depth (by omega)).1 e (by omega) k hdl hfirst env st m
          rw [he]
        | setOf e =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          simp only [Expr.isFirstOrder] at hfirst
          have hdl : e.depth ≤ k := by omega
          have he := (ih e.depth (by omega)).1 e (by omega) k hdl hfirst env st m
          rw [he]
        | union l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | intersection l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | difference l r =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : l.depth ≤ k := by
            have hmax : l.depth ≤ max l.depth r.depth := Nat.le_max_left _ _
            omega
          have hdr : r.depth ≤ k := by
            have hmax : r.depth ≤ max l.depth r.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hl := (ih l.depth (by omega)).1 l (by omega) k hdl hfirst.1 env st m
          have hr := (ih r.depth (by omega)).1 r (by omega) k hdr hfirst.2 env st
          rw [hl]
          congr 1
          funext x
          cases x
          rw [hr _]
        | contains s e =>
          simp only [evalExpr]
          simp only [Expr.depth] at hed hdepth
          have hdl : s.depth ≤ k := by
            have hmax : s.depth ≤ max s.depth e.depth := Nat.le_max_left _ _
            omega
          have hde : e.depth ≤ k := by
            have hmax : e.depth ≤ max s.depth e.depth := Nat.le_max_right _ _
            omega
          simp only [Expr.isFirstOrder, Bool.and_eq_true] at hfirst
          have hs := (ih s.depth (by omega)).1 s (by omega) k hdl hfirst.1 env st m
          have he := (ih e.depth (by omega)).1 e (by omega) k hde hfirst.2 env st
          rw [hs]
          congr 1
          funext x
          cases x
          rw [he _]
        | cloneAutomaton =>
          simp only [evalExpr]
        | freshState =>
          simp only [evalExpr]
    · intro items hed n hdepth hfirst env st m
      cases n with
      | zero =>
        have hpos := List.exprDepth_pos items
        omega
      | succ k =>
        cases items with
        | nil =>
          simp only [evalSeqItems]
        | cons e es =>
          simp only [evalSeqItems]
          simp only [List.exprDepth] at hed hdepth
          have hde : e.depth ≤ k := by
            have hmax : e.depth ≤ max e.depth (List.exprDepth es) := Nat.le_max_left _ _
            omega
          have hdes : List.exprDepth es ≤ k := by
            have hmax : List.exprDepth es ≤ max e.depth (List.exprDepth es) := Nat.le_max_right _ _
            omega
          simp only [List.all, Bool.and_eq_true] at hfirst
          have he := (ih e.depth (by omega)).1 e (by omega) k hde hfirst.1 env st m
          have hes := (ih (List.exprDepth es) (by omega)).2 es (by omega) k hdes hfirst.2 env st
          rw [he]
          congr 1
          funext x
          cases x
          rw [hes _]

/--
The evaluation of a first-order term does not change when the fuel grows, as
soon as the fuel is at least the depth of the term.

The evaluation of a first-order term is thus a function of the term and of its
context, and not of the fuel: the fuel of the evaluation is an artefact of the
bounded model, for the terms of the first-order fragment.
-/
theorem evalExpr_firstOrder_stable (e : Expr) (h : e.isFirstOrder = true)
    (env : Env) (st : String) (m : Automaton) (n : Nat) (hd : e.depth ≤ n) :
    evalExpr n e env st m = evalExpr (n + 1) e env st m :=
  (firstOrderStable e.depth).1 e (by omega) n hd h env st m

/--
The evaluation of the items of a sequence of first-order terms does not change
when the fuel grows, as soon as the fuel is at least the depth of the list.
-/
theorem evalSeqItems_firstOrder_stable (items : List Expr)
    (h : items.all Expr.isFirstOrder = true)
    (env : Env) (st : String) (m : Automaton) (n : Nat)
    (hd : List.exprDepth items ≤ n) :
    evalSeqItems n items env st m = evalSeqItems (n + 1) items env st m :=
  (firstOrderStable (List.exprDepth items)).2 items (by omega) n hd h env st m

/--
The evaluation of a first-order term with a fuel that is at least the depth of
the term gives the same result as the evaluation with any larger fuel.
-/
theorem evalExpr_firstOrder_mono (e : Expr) (h : e.isFirstOrder = true)
    (env : Env) (st : String) (m : Automaton) (n n' : Nat) (hd : e.depth ≤ n) (hn : n ≤ n') :
    evalExpr n e env st m = evalExpr n' e env st m := by
  refine Nat.le_induction (motive := fun k (_ : n ≤ k) =>
      evalExpr n e env st m = evalExpr k e env st m)
    rfl
    (fun k hk ih => ih.trans (evalExpr_firstOrder_stable e h env st m k (by omega)))
    n' hn

/-! ## The terms of the encoding of a counter machine -/

/--
The pattern of the counters is first-order: it mentions no function.
-/
theorem counterPattern_isFirstOrder : ∀ (names : List String),
    (counterPattern names).isFirstOrder = true := by
  intro names
  induction names with
  | nil => simp [counterPattern, Expr.isFirstOrder]
  | cons x names ih =>
    simp [counterPattern, Expr.isFirstOrder, ih]

/--
The depth of the pattern of the counters: one more than the number of the
counters.
-/
theorem counterPattern_depth : ∀ (names : List String),
    (counterPattern names).depth = names.length + 1 := by
  intro names
  induction names with
  | nil => simp [counterPattern, Expr.depth]
  | cons x names ih =>
    simp only [counterPattern, Expr.depth, List.length_cons]
    rw [ih]
    omega

/--
The pattern of the zero test of the counters is first-order: it mentions no
function.
-/
theorem counterZeroPattern_isFirstOrder : ∀ (names : List String) (c : Nat),
    (counterZeroPattern names c).isFirstOrder = true := by
  intro names
  induction names with
  | nil => intro c; simp [counterZeroPattern, Expr.isFirstOrder]
  | cons x names ih =>
    intro c
    cases c with
    | zero => simp [counterZeroPattern, counterZeroHead, Expr.isFirstOrder, counterPattern_isFirstOrder]
    | succ c => simp [counterZeroPattern, Expr.isFirstOrder, ih]

/--
The depth of the pattern of the zero test of the counters: at most two more
than the number of the counters.
-/
theorem counterZeroPattern_depth : ∀ (names : List String) (c : Nat),
    (counterZeroPattern names c).depth ≤ names.length + 2 := by
  intro names
  induction names with
  | nil => intro c; simp [counterZeroPattern, Expr.depth]
  | cons x names ih =>
    intro c
    cases c with
    | zero =>
      simp only [counterZeroPattern, counterZeroHead, Expr.depth, List.length_cons]
      rw [counterPattern_depth]
      omega
    | succ c =>
      simp only [counterZeroPattern, Expr.depth, List.length_cons]
      have h := ih c
      omega

/--
The expression that updates the counters is first-order: it mentions no
function.
-/
theorem counterUpdate_isFirstOrder : ∀ (names : List String) (c : Nat) (d : Int),
    (counterUpdate names c d).isFirstOrder = true := by
  intro names
  induction names with
  | nil => intro c d; simp [counterUpdate, Expr.isFirstOrder]
  | cons x names ih =>
    intro c d
    cases c with
    | zero =>
      simp [counterUpdate, counterUpdateHead, Expr.isFirstOrder, counterPattern_isFirstOrder]
    | succ c => simp [counterUpdate, Expr.isFirstOrder, ih]

/--
The depth of the expression that updates the counters: at most two more than
the number of the counters.
-/
theorem counterUpdate_depth : ∀ (names : List String) (c : Nat) (d : Int),
    (counterUpdate names c d).depth ≤ names.length + 2 := by
  intro names
  induction names with
  | nil => intro c d; simp [counterUpdate, Expr.depth]
  | cons x names ih =>
    intro c d
    cases c with
    | zero =>
      simp only [counterUpdate, counterUpdateHead, Expr.depth, List.length_cons]
      rw [counterPattern_depth]
      omega
    | succ c =>
      simp only [counterUpdate, Expr.depth, List.length_cons]
      have h := ih c d
      omega

/--
The pattern of a configuration is first-order: it mentions no function.
-/
theorem configPattern_isFirstOrder (M : CounterMachine) (i : Nat) :
    (configPattern M i).isFirstOrder = true := by
  simp [configPattern, Expr.isFirstOrder, counterPattern_isFirstOrder]

/--
The depth of the pattern of a configuration: two more than the number of the
counters of the machine.
-/
theorem configPattern_depth (M : CounterMachine) (i : Nat) :
    (configPattern M i).depth = M.counterCount + 2 := by
  have hn := counterNames_length M
  simp only [configPattern, Expr.depth]
  rw [counterPattern_depth]
  omega

/--
The pattern of the zero test of a configuration is first-order: it mentions no
function.
-/
theorem configZeroPattern_isFirstOrder (M : CounterMachine) (i c : Nat) :
    (configZeroPattern M i c).isFirstOrder = true := by
  simp [configZeroPattern, Expr.isFirstOrder, counterZeroPattern_isFirstOrder]

/--
The depth of the pattern of the zero test of a configuration: at most three
more than the number of the counters of the machine.
-/
theorem configZeroPattern_depth (M : CounterMachine) (i c : Nat) :
    (configZeroPattern M i c).depth ≤ M.counterCount + 3 := by
  have hn := counterNames_length M
  simp only [configZeroPattern, Expr.depth]
  have h := counterZeroPattern_depth (counterNames M) c
  omega

/--
The expression that updates a configuration is first-order: it mentions no
function.
-/
theorem configUpdate_isFirstOrder (M : CounterMachine) (i c : Nat) (d : Int) :
    (configUpdate M i c d).isFirstOrder = true := by
  simp [configUpdate, Expr.isFirstOrder, counterUpdate_isFirstOrder]

/--
The depth of the expression that updates a configuration: at most three more
than the number of the counters of the machine.
-/
theorem configUpdate_depth (M : CounterMachine) (i c : Nat) (d : Int) :
    (configUpdate M i c d).depth ≤ M.counterCount + 3 := by
  have hn := counterNames_length M
  simp only [configUpdate, Expr.depth]
  have h := counterUpdate_depth (counterNames M) c d
  omega

/--
The pattern of the internal transition of the machine is first-order when the
value it carries is.
-/
theorem machinePattern_isFirstOrder (value : Expr) (h : value.isFirstOrder = true) :
    (machinePattern value).isFirstOrder = true := by
  simp [machinePattern, Expr.isFirstOrder, h]

/--
The depth of the pattern of the internal transition of the machine: two more
than the depth of the value it carries.
-/
theorem machinePattern_depth (value : Expr) :
    (machinePattern value).depth = value.depth + 2 := by
  have hpos := Expr.depth_pos value
  simp only [machinePattern, Expr.depth]
  omega

/--
The term of the internal transition of the machine is first-order when the
value it carries is.
-/
theorem machineTerm_isFirstOrder (target : String) (value : Expr)
    (h : value.isFirstOrder = true) :
    (machineTerm target value).isFirstOrder = true := by
  simp [machineTerm, Expr.isFirstOrder, h]

/--
The depth of the term of the internal transition of the machine: two more than
the depth of the value it carries.
-/
theorem machineTerm_depth (target : String) (value : Expr) :
    (machineTerm target value).depth = value.depth + 2 := by
  have hpos := Expr.depth_pos value
  simp only [machineTerm, Expr.depth]
  omega

/--
The depth of the pattern of the internal transition of the machine: four more
than the number of the counters of the machine.
-/
theorem machinePattern_configPattern_depth (M : CounterMachine) (i : Nat) :
    (machinePattern (configPattern M i)).depth = M.counterCount + 4 := by
  rw [machinePattern_depth, configPattern_depth]

/--
The depth of the term of the internal transition of the machine: at most five
more than the number of the counters of the machine.
-/
theorem machineTerm_configUpdate_depth (M : CounterMachine) (target : Nat) (c : Nat) (d : Int) :
    (machineTerm machineName (configUpdate M target c d)).depth ≤ M.counterCount + 5 := by
  rw [machineTerm_depth]
  have h := configUpdate_depth M target c d
  omega
/--
The terms of the encoding of the machine are first-order, and their depth is
at most the number of the counters of the machine plus five.

The budget of the machine gives the evaluator the fuel of the number of the
counters plus eight, and so it is more than enough: the fuel of the
evaluation of the terms of the encoding is an artefact of the bounded model.
-/
theorem encoding_terms_firstOrder (M : CounterMachine) (i target c : Nat) (d : Int) :
    (machinePattern (configPattern M i)).isFirstOrder = true ∧
      (machineTerm machineName (configUpdate M target c d)).isFirstOrder = true ∧
      (machinePattern (configPattern M i)).depth ≤ M.counterCount + 8 ∧
      (machineTerm machineName (configUpdate M target c d)).depth ≤ M.counterCount + 8 := by
  refine ⟨machinePattern_isFirstOrder _ (configPattern_isFirstOrder M i),
    machineTerm_isFirstOrder _ _ (configUpdate_isFirstOrder M target c d), ?_, ?_⟩
  · rw [machinePattern_configPattern_depth]
    omega
  · have h := machineTerm_configUpdate_depth M target c d
    omega

/-- The budget of the machine is a budget the machine fits in. -/
theorem CounterMachine.fitsBudget_budget (M : CounterMachine) (F : Nat) :
    M.FitsBudget (M.budget F) := by
  simp only [CounterMachine.FitsBudget, CounterMachine.budget]
  omega

/--
The evaluation of the pattern of the internal transition of the machine with
the fuel of the budget of the machine.

The fuel of the budget of the machine is the number of the counters of the
machine plus eight, and the depth of the term is four less.
-/
theorem eval_machinePattern_budget (M : CounterMachine) (i : Nat) (cs : List Nat)
    (st : String) (m : Automaton) (F : Nat)
    (hlen : (counterNames M).length = cs.length) :
    evalExpr (M.counterCount + 8) (machinePattern (configPattern M i))
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (machinePatternValue i cs, m, []) := by
  have h := eval_machinePattern M i cs st m (M.budget F)
    (CounterMachine.fitsBudget_budget M F) hlen
  simpa only [eval, CounterMachine.budget] using h

/--
The evaluation of the pattern of the internal transition of the machine with
the fuel of its depth gives the same result as the evaluation with the fuel of
the budget of the machine.

The fuel of the budget of the machine is more than enough for the pattern: the
pattern is first-order, and its depth is the number of the counters of the
machine plus four.
-/
theorem eval_machinePattern_depth (M : CounterMachine) (i : Nat) (cs : List Nat)
    (st : String) (m : Automaton) (F : Nat)
    (hlen : (counterNames M).length = cs.length) :
    evalExpr ((machinePattern (configPattern M i)).depth)
      (machinePattern (configPattern M i))
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (machinePatternValue i cs, m, []) := by
  have h := eval_machinePattern_budget M i cs st m F hlen
  have hd := machinePattern_configPattern_depth M i
  rw [evalExpr_firstOrder_mono (machinePattern (configPattern M i))
    (machinePattern_isFirstOrder _ (configPattern_isFirstOrder M i))
    (counterEnvOn (counterNames M) cs Env.nil) st m
    ((machinePattern (configPattern M i)).depth) (M.counterCount + 8) (by omega) (by omega)]
  exact h

/--
The evaluation of the term of the internal transition of the machine with the
fuel of the budget of the machine.

The fuel of the budget of the machine is the number of the counters of the
machine plus eight, and the depth of the term is five less.
-/
theorem eval_machineTerm_budget (M : CounterMachine) (target : Nat) (c : Nat) (k : Nat)
    (d : Int) (cs : List Nat) (st : String) (m : Automaton) (F : Nat)
    (hlen : (counterNames M).length = cs.length)
    (hd : d = Int.ofNat k - Int.ofNat (counterAt cs c)) :
    evalExpr (M.counterCount + 8) (machineTerm machineName (configUpdate M target c d))
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (machineTermValue machineName
        (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k))), m, []) := by
  have h := eval_machineTerm M target c k d cs st m (M.budget F)
    (CounterMachine.fitsBudget_budget M F) hlen hd
  simpa only [eval, CounterMachine.budget] using h

/--
The evaluation of the term of the internal transition of the machine with the
fuel of its depth gives the same result as the evaluation with the fuel of the
budget of the machine.

The fuel of the budget of the machine is more than enough for the term: the
term is first-order, and its depth is at most the number of the counters of
the machine plus five.
-/
theorem eval_machineTerm_depth (M : CounterMachine) (target : Nat) (c : Nat) (k : Nat)
    (d : Int) (cs : List Nat) (st : String) (m : Automaton) (F : Nat)
    (hlen : (counterNames M).length = cs.length)
    (hd : d = Int.ofNat k - Int.ofNat (counterAt cs c)) :
    evalExpr ((machineTerm machineName (configUpdate M target c d)).depth)
      (machineTerm machineName (configUpdate M target c d))
      (counterEnvOn (counterNames M) cs Env.nil) st m
      = some (machineTermValue machineName
        (.pair (.int (Int.ofNat target)) (counterValue (counterSet cs c k))), m, []) := by
  have h := eval_machineTerm_budget M target c k d cs st m F hlen hd
  have hdepth := machineTerm_configUpdate_depth M target c d
  rw [evalExpr_firstOrder_mono (machineTerm machineName (configUpdate M target c d))
    (machineTerm_isFirstOrder _ _ (configUpdate_isFirstOrder M target c d))
    (counterEnvOn (counterNames M) cs Env.nil) st m
    ((machineTerm machineName (configUpdate M target c d)).depth) (M.counterCount + 8)
    (by omega) (by omega)]
  exact h

end

end Quiver
