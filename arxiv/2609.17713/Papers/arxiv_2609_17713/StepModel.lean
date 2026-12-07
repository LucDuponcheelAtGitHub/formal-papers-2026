module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Tactic.Linarith

/-!
# Step-Counted Array and Loop Execution Model

This module defines a lightweight unit-cost execution and step-accounting model used to give
concrete, memoized, bottom-up array-backed implementations of Algorithms 3.1, 5.1, and 6.2 of
Ciccarelli and Furini (`arXiv:2609.17713v1`) with end-to-end step counts across every algorithmic
phase (sorting/grouping, initialization, DP transitions, terminal scans, and backtracking).

## Main declarations

- `Timed`: computation pairing a return value with an exact elementary step count, together with
  `Timed.pure`, `Timed.tick`, `Timed.bind`, and `Timed.map`.
- `stepRange`, `stepFoldl`: bounded loop combinators with compositional invariant and step-bound
  lemmas (`stepRange_spec`, `stepRange_const_spec`, `stepFoldl_prefix_spec`).
- `SizedArray`: fixed-capacity `Array α` wrapper supporting $O(1)$-cost indexed reads (`readSA`),
  writes (`writeSA`), and DP minimum-weight relaxations with backpointers (`relaxSA`).
- `boyerMooreThresholdTimed`: $O(|L|)$ Boyer–Moore strict-majority detector returning `some c`
  iff $|L| + 1 < 2 \cdot |\{x \in L : \mathrm{key}(x) = c\}|$.
- `insertionSortTimed`: $O(|L|^2)$ step-counted sorting by natural-number key, proving
  `List.Perm` and `List.Pairwise`.
-/

public section

namespace Papers.arxiv_2609_17713

/-! ### Timed Computations and Bounded Loops -/

/-- A computation returning a value of type `α` and charging `steps` elementary operations. -/
@[ext]
structure Timed (α : Type*) where
  /-- Computed output value. -/
  val : α
  /-- Number of elementary steps executed. -/
  steps : ℕ
  deriving Repr, DecidableEq

namespace Timed

/-- Zero-cost pure value. -/
@[expose] def pure {α : Type*} (x : α) : Timed α := ⟨x, 0⟩

/-- Charge `k` additional elementary steps to a `Timed` computation. -/
@[expose] def tick {α : Type*} (k : ℕ) (m : Timed α) : Timed α := ⟨m.val, m.steps + k⟩

/-- Sequential composition summing the step counts of both computations. -/
@[expose] def bind {α β : Type*} (m : Timed α) (f : α → Timed β) : Timed β :=
  let r := f m.val
  ⟨r.val, m.steps + r.steps⟩

/-- Map a zero-cost pure post-processing function over the output value. -/
@[expose] def map {α β : Type*} (f : α → β) (m : Timed α) : Timed β :=
  ⟨f m.val, m.steps⟩

@[simp] theorem pure_val {α : Type*} (x : α) : (pure x).val = x := rfl
@[simp] theorem pure_steps {α : Type*} (x : α) : (pure x).steps = 0 := rfl

@[simp] theorem tick_val {α : Type*} (k : ℕ) (m : Timed α) : (m.tick k).val = m.val := rfl
@[simp] theorem tick_steps {α : Type*} (k : ℕ) (m : Timed α) :
    (m.tick k).steps = m.steps + k := rfl

@[simp] theorem bind_val {α β : Type*} (m : Timed α) (f : α → Timed β) :
    (m.bind f).val = (f m.val).val := rfl
@[simp] theorem bind_steps {α β : Type*} (m : Timed α) (f : α → Timed β) :
    (m.bind f).steps = m.steps + (f m.val).steps := rfl

@[simp] theorem map_val {α β : Type*} (f : α → β) (m : Timed α) :
    (m.map f).val = f m.val := rfl
@[simp] theorem map_steps {α β : Type*} (f : α → β) (m : Timed α) :
    (m.map f).steps = m.steps := rfl

end Timed

/-- Step-counted loop running `body j` for `j = i, i + 1, ..., i + len - 1`, charging
`stepCost` loop-control steps per iteration. -/
@[expose] def stepRange {α : Type*} (i : ℕ) :
    ℕ → ℕ → (ℕ → α → Timed α) → α → Timed α
  | 0, _, _, s => Timed.pure s
  | len + 1, stepCost, body, s =>
      ((body i s).bind (stepRange (i + 1) len stepCost body)).tick stepCost

@[simp]
theorem stepRange_zero {α : Type*} (i stepCost : ℕ) (body : ℕ → α → Timed α) (s : α) :
    stepRange i 0 stepCost body s = Timed.pure s := rfl

@[simp]
theorem stepRange_succ {α : Type*} (i len stepCost : ℕ) (body : ℕ → α → Timed α)
    (s : α) :
    stepRange i (len + 1) stepCost body s =
      ((body i s).bind (stepRange (i + 1) len stepCost body)).tick stepCost := rfl

/-- Simultaneous invariant and sum-of-bounds step guarantee for `stepRange`. -/
theorem stepRange_spec {α : Type*} (P : ℕ → α → Prop) (stepCost : ℕ)
    (body : ℕ → α → Timed α) (B : ℕ → ℕ) :
    ∀ (len i : ℕ) (s : α),
      P i s →
      (∀ j s', i ≤ j → j < i + len → P j s' →
        P (j + 1) (body j s').val ∧ (body j s').steps ≤ B j) →
      P (i + len) (stepRange i len stepCost body s).val ∧
        (stepRange i len stepCost body s).steps ≤
          ∑ k ∈ Finset.range len, (B (i + k) + stepCost)
  | 0, i, s, hP, _ => by simp [hP]
  | len + 1, i, s, hP, hstep => by
      have hi := hstep i s (le_refl i) (by omega) hP
      have ih := stepRange_spec P stepCost body B len (i + 1) (body i s).val hi.1
        fun j s' hj1 hj2 hPj ↦ hstep j s' (by omega) (by omega) hPj
      refine ⟨?_, ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1 len] using ih.1
      · simp only [stepRange_succ, Timed.tick_steps, Timed.bind_steps]
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero]
        have hsum :
            (∑ k ∈ Finset.range len, (B (i + 1 + k) + stepCost)) =
              ∑ k ∈ Finset.range len, (B (i + (k + 1)) + stepCost) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.add_assoc i 1 k, Nat.add_comm 1 k]
        omega

/-- Uniform per-iteration step bound for `stepRange`. -/
theorem stepRange_const_spec {α : Type*} (P : ℕ → α → Prop) (stepCost B : ℕ)
    (body : ℕ → α → Timed α) (len i : ℕ) (s : α) (hP : P i s)
    (hstep : ∀ j s', i ≤ j → j < i + len → P j s' →
      P (j + 1) (body j s').val ∧ (body j s').steps ≤ B) :
    P (i + len) (stepRange i len stepCost body s).val ∧
      (stepRange i len stepCost body s).steps ≤ len * (B + stepCost) := by
  have h := stepRange_spec P stepCost body (fun _ ↦ B) len i s hP hstep
  refine ⟨h.1, le_trans h.2 ?_⟩
  simp [Finset.sum_const, Finset.card_range]

/-- Step-counted fold over a list, charging `stepCost` loop-control steps per element. -/
@[expose] def stepFoldl {α β : Type*} :
    List β → ℕ → (β → α → Timed α) → α → Timed α
  | [], _, _, s => Timed.pure s
  | x :: xs, stepCost, body, s =>
      ((body x s).bind (stepFoldl xs stepCost body)).tick stepCost

@[simp]
theorem stepFoldl_nil {α β : Type*} (stepCost : ℕ) (body : β → α → Timed α) (s : α) :
    stepFoldl [] stepCost body s = Timed.pure s := rfl

@[simp]
theorem stepFoldl_cons {α β : Type*} (x : β) (xs : List β) (stepCost : ℕ)
    (body : β → α → Timed α) (s : α) :
    stepFoldl (x :: xs) stepCost body s =
      ((body x s).bind (stepFoldl xs stepCost body)).tick stepCost := rfl

private theorem stepFoldl_prefix_aux {α β : Type*} (P : List β → α → Prop)
    (stepCost : ℕ) (body : β → α → Timed α) (B : ℕ) :
    ∀ (l seen : List β) (s : α),
      P seen s →
      (∀ pref x s', x ∈ l → P pref s' →
        P (pref ++ [x]) (body x s').val ∧ (body x s').steps ≤ B) →
      P (seen ++ l) (stepFoldl l stepCost body s).val ∧
        (stepFoldl l stepCost body s).steps ≤ l.length * (B + stepCost)
  | [], seen, s, hP, _ => by simp [hP]
  | x :: xs, seen, s, hP, hstep => by
      have hx := hstep seen x s (by simp) hP
      have ih := stepFoldl_prefix_aux P stepCost body B xs (seen ++ [x]) (body x s).val hx.1
        fun pref y s' hy hPy ↦ hstep pref y s' (by simp [hy]) hPy
      refine ⟨?_, ?_⟩
      · simpa [List.append_assoc] using ih.1
      · simp only [stepFoldl_cons, Timed.tick_steps, Timed.bind_steps, List.length_cons]
        nlinarith [hx.2, ih.2]

/-- Prefix-invariant and step-bound lemma for `stepFoldl`. -/
theorem stepFoldl_prefix_spec {α β : Type*} (P : List β → α → Prop)
    (stepCost : ℕ) (body : β → α → Timed α) (B : ℕ) (l : List β) (s : α)
    (hP : P [] s)
    (hstep : ∀ pref x s', x ∈ l → P pref s' →
      P (pref ++ [x]) (body x s').val ∧ (body x s').steps ≤ B) :
    P l (stepFoldl l stepCost body s).val ∧
      (stepFoldl l stepCost body s).steps ≤ l.length * (B + stepCost) := by
  simpa using stepFoldl_prefix_aux P stepCost body B l [] s hP hstep

/-! ### Fixed-Capacity Arrays with $O(1)$ Indexed Access and Relaxation -/

/-- An `Array α` statically guaranteed to have size `sz`. -/
structure SizedArray (α : Type*) (sz : ℕ) where
  /-- Underlying backing array. -/
  data : Array α
  /-- Exact length invariant. -/
  hsize : data.size = sz

namespace SizedArray

/-- Allocate and initialize a `SizedArray α sz` with default value `v`, charging `sz + 1` steps. -/
@[expose] def mkTimed {α : Type*} (sz : ℕ) (v : α) : Timed (SizedArray α sz) :=
  ⟨⟨Array.replicate sz v, Array.size_replicate⟩, sz + 1⟩

/-- Total $O(1)$ read of entry `idx < sz`. -/
@[expose] def get {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz) : α :=
  a.data[idx]'(by rw [a.hsize]; exact h)

/-- Total $O(1)$ write of entry `idx < sz`. -/
@[expose] def set {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz)
    (v : α) : SizedArray α sz :=
  ⟨a.data.set idx v (by rw [a.hsize]; exact h), by simp [a.hsize]⟩

theorem get_mkTimed {α : Type*} (sz : ℕ) (v : α) (idx : ℕ) (h : idx < sz) :
    ((mkTimed sz v).val).get idx h = v := by
  simp [mkTimed, get]

theorem mkTimed_steps {α : Type*} (sz : ℕ) (v : α) :
    (mkTimed sz v).steps = sz + 1 := rfl

theorem get_set_self {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz)
    (v : α) : (a.set idx h v).get idx h = v := by
  simp only [set, get]
  exact Array.getElem_set_self (xs := a.data) (i := idx) (v := v) (by rw [a.hsize]; exact h)

theorem get_set_ne {α : Type*} {sz : ℕ} (a : SizedArray α sz) {idx idx' : ℕ}
    (h : idx < sz) (h' : idx' < sz) (hne : idx' ≠ idx) (v : α) :
    (a.set idx h v).get idx' h' = a.get idx' h' := by
  simp only [set, get]
  exact Array.getElem_set_ne (xs := a.data) (i := idx) (j := idx') (v := v)
    (by rw [a.hsize]; exact h) (by rw [a.hsize]; exact h') (Ne.symm hne)

/-- Step-counted $O(1)$ array read (1 step). -/
@[expose] def readSA {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz) :
    Timed α :=
  ⟨a.get idx h, 1⟩

theorem readSA_val {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz) :
    (a.readSA idx h).val = a.get idx h := rfl

theorem readSA_steps {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz) :
    (a.readSA idx h).steps = 1 := rfl

/-- Step-counted $O(1)$ array write (1 step). -/
@[expose] def writeSA {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz)
    (v : α) : Timed (SizedArray α sz) :=
  ⟨a.set idx h v, 1⟩

theorem writeSA_val {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz)
    (v : α) : (a.writeSA idx h v).val = a.set idx h v := rfl

theorem writeSA_steps {α : Type*} {sz : ℕ} (a : SizedArray α sz) (idx : ℕ) (h : idx < sz)
    (v : α) : (a.writeSA idx h v).steps = 1 := rfl

/-- Step-counted $O(1)$ DP minimum-weight relaxation storing `(weight, backpointer)`
(2 steps). -/
@[expose] def relaxSA {β : Type*} {sz : ℕ}
    (a : SizedArray (WithTop ℤ × Option β) sz) (idx : ℕ) (h : idx < sz)
    (w : ℤ) (bp : β) : Timed (SizedArray (WithTop ℤ × Option β) sz) :=
  let cur := a.get idx h
  if (w : WithTop ℤ) < cur.1 then
    ⟨a.set idx h ((w : WithTop ℤ), some bp), 2⟩
  else
    ⟨a, 2⟩

theorem relaxSA_steps {β : Type*} {sz : ℕ}
    (a : SizedArray (WithTop ℤ × Option β) sz) (idx : ℕ) (h : idx < sz)
    (w : ℤ) (bp : β) : (a.relaxSA idx h w bp).steps = 2 := by
  unfold relaxSA
  by_cases hlt : (w : WithTop ℤ) < (a.get idx h).1
  · simp [hlt]
  · simp [hlt]

theorem get_relaxSA_self_le {β : Type*} {sz : ℕ}
    (a : SizedArray (WithTop ℤ × Option β) sz) (idx : ℕ) (h : idx < sz)
    (w : ℤ) (bp : β) :
    ((a.relaxSA idx h w bp).val.get idx h).1 ≤ (w : WithTop ℤ) := by
  unfold relaxSA
  dsimp only
  split_ifs with hlt
  · exact le_of_eq (congrArg Prod.fst (a.get_set_self idx h ((w : WithTop ℤ), some bp)))
  · exact le_of_not_gt hlt

theorem get_relaxSA_mono {β : Type*} {sz : ℕ}
    (a : SizedArray (WithTop ℤ × Option β) sz) (idx idx' : ℕ)
    (h : idx < sz) (h' : idx' < sz) (w : ℤ) (bp : β) :
    ((a.relaxSA idx h w bp).val.get idx' h').1 ≤ (a.get idx' h').1 := by
  unfold relaxSA
  dsimp only
  split_ifs with hlt
  · by_cases heq : idx' = idx
    · rcases heq with rfl
      simp [a.get_set_self, le_of_lt hlt]
    · simp [a.get_set_ne h h' heq]
  · exact le_rfl

theorem get_relaxSA_eq_or {β : Type*} {sz : ℕ}
    (a : SizedArray (WithTop ℤ × Option β) sz) (idx idx' : ℕ)
    (h : idx < sz) (h' : idx' < sz) (w : ℤ) (bp : β) :
    (a.relaxSA idx h w bp).val.get idx' h' = a.get idx' h' ∨
      (idx' = idx ∧ (a.relaxSA idx h w bp).val.get idx' h' = ((w : WithTop ℤ), some bp)) := by
  unfold relaxSA
  dsimp only
  split_ifs with hlt
  · by_cases heq : idx' = idx
    · rcases heq with rfl
      right
      exact ⟨rfl, get_set_self a idx' h _⟩
    · left
      exact get_set_ne a h h' heq _
  · left
    rfl

end SizedArray

/-! ### Linear-Time Boyer–Moore Color-Violation Detector -/

/-- Boyer–Moore pass-1 fold step maintaining `(candidate, counter)`. -/
@[expose] def boyerMooreStep {α : Type*} (key : α → ℕ) (x : α) (st : ℕ × ℕ) :
    Timed (ℕ × ℕ) :=
  if st.2 = 0 then ⟨(key x, 1), 2⟩
  else if key x = st.1 then ⟨(st.1, st.2 + 1), 2⟩
  else ⟨(st.1, st.2 - 1), 2⟩

/-- Boyer–Moore pass-2 verification fold step counting occurrences of `cand`. -/
@[expose] def boyerMooreCountStep {α : Type*} (key : α → ℕ) (cand : ℕ) (x : α)
    (cnt : ℕ) : Timed ℕ :=
  ⟨cnt + if key x = cand then 1 else 0, 1⟩

/-- Linear-time Boyer–Moore color-feasibility violation detector: returns `some c` iff
`L.length + 1 < 2 * L.countP (fun x ↦ key x = c)`, in at most `5 * L.length + 1` steps,
independent of the number of colors `m`. -/
@[expose] def boyerMooreThresholdTimed {α : Type*} (L : List α) (key : α → ℕ) :
    Timed (Option ℕ) :=
  (stepFoldl L 1 (boyerMooreStep key) (0, 0)).bind fun st ↦
    (stepFoldl L 1 (boyerMooreCountStep key st.1) 0).bind fun cnt ↦
      if L.length + 1 < 2 * cnt then Timed.pure (some st.1) |>.tick 1
      else Timed.pure none |>.tick 1

private theorem boyerMoorePass1_inv {α : Type*} (key : α → ℕ) :
    ∀ (l pref : List α) (st : ℕ × ℕ),
      (∀ c : ℕ, 2 * pref.countP (fun x ↦ key x = c) + (if st.1 = c then 0 else st.2) ≤
        pref.length + (if st.1 = c then st.2 else 0)) →
      ∀ c : ℕ,
        2 * (pref ++ l).countP (fun x ↦ key x = c) +
          (if (stepFoldl l 1 (boyerMooreStep key) st).val.1 = c then 0
           else (stepFoldl l 1 (boyerMooreStep key) st).val.2) ≤
        (pref ++ l).length +
          (if (stepFoldl l 1 (boyerMooreStep key) st).val.1 = c then
             (stepFoldl l 1 (boyerMooreStep key) st).val.2
           else 0)
  | [], pref, st, hinv, c => by
      dsimp only [stepFoldl_nil, Timed.pure_val]
      rw [List.append_nil]
      exact hinv c
  | x :: xs, pref, st, hinv, c => by
      have hnext :
          ∀ d : ℕ, 2 * (pref ++ [x]).countP (fun y ↦ key y = d) +
              (if (boyerMooreStep key x st).val.1 = d then 0
               else (boyerMooreStep key x st).val.2) ≤
            (pref ++ [x]).length +
              (if (boyerMooreStep key x st).val.1 = d
               then (boyerMooreStep key x st).val.2 else 0) := by
        intro d
        have hd := hinv d
        simp only [List.countP_append, List.countP_cons, List.countP_nil, List.length_append,
          List.length_cons, List.length_nil] at hd ⊢
        unfold boyerMooreStep
        by_cases h0 : st.2 = 0
        · simp only [h0, ↓reduceIte]
          by_cases hxd : key x = d <;> by_cases hst : st.1 = d <;>
            simp only [hxd, hst, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
              Nat.zero_add, h0] at hd ⊢ <;> omega
        · by_cases hxst : key x = st.1
          · simp only [h0, ↓reduceIte, hxst]
            by_cases hst : st.1 = d
            · subst hst
              simp only [↓reduceIte, decide_true] at hd ⊢
              omega
            · have hxd : key x ≠ d := by rw [hxst]; exact hst
              simp only [hst, ↓reduceIte, decide_false, Bool.false_eq_true] at hd ⊢
              omega
          · simp only [h0, ↓reduceIte, hxst]
            by_cases hst : st.1 = d
            · subst hst
              have hxd : key x ≠ st.1 := hxst
              simp only [↓reduceIte, hxd, decide_false, Bool.false_eq_true] at hd ⊢
              omega
            · by_cases hxd : key x = d <;>
                simp only [hst, hxd, ↓reduceIte, decide_true, decide_false,
                  Bool.false_eq_true] at hd ⊢ <;> omega
      have ih := boyerMoorePass1_inv key xs (pref ++ [x]) (boyerMooreStep key x st).val hnext c
      simp only [stepFoldl_cons, Timed.tick_val, Timed.bind_val, List.append_assoc,
        List.singleton_append] at ih ⊢
      by_cases hst' :
          (stepFoldl xs 1 (boyerMooreStep key) (boyerMooreStep key x st).val).val.1 = c <;>
        simp only [hst', ↓reduceIte] at ih ⊢ <;> omega

private theorem boyerMoorePass2_val {α : Type*} (key : α → ℕ) (cand : ℕ) :
    ∀ (l : List α) (cnt : ℕ),
      (stepFoldl l 1 (boyerMooreCountStep key cand) cnt).val =
        cnt + l.countP (fun x ↦ key x = cand)
  | [], cnt => by simp
  | x :: xs, cnt => by
      simp only [stepFoldl_cons, Timed.tick_val, Timed.bind_val, boyerMooreCountStep,
        boyerMoorePass2_val, List.countP_cons]
      by_cases h : key x = cand <;> simp [h]; omega

theorem boyerMooreThresholdTimed_steps_le {α : Type*} (L : List α) (key : α → ℕ) :
    (boyerMooreThresholdTimed L key).steps ≤ 5 * L.length + 1 := by
  unfold boyerMooreThresholdTimed
  have h1 := (stepFoldl_prefix_spec (fun _ _ ↦ True) 1 (boyerMooreStep key) 2 L (0, 0) trivial
    fun _ x st _ _ ↦ ⟨trivial, by unfold boyerMooreStep; split_ifs <;> simp⟩).2
  have h2 : ∀ cand : ℕ,
      (stepFoldl L 1 (boyerMooreCountStep key cand) 0).steps ≤ L.length * (1 + 1) :=
    fun cand ↦ (stepFoldl_prefix_spec (fun _ _ ↦ True) 1 (boyerMooreCountStep key cand) 1 L 0
      trivial fun _ x _ _ _ ↦ ⟨trivial, by simp [boyerMooreCountStep]⟩).2
  simp only [Timed.bind_steps]
  split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;>
    linarith [h1, h2 (stepFoldl L 1 (boyerMooreStep key) (0, 0)).val.1]

theorem boyerMooreThresholdTimed_eq_some_iff {α : Type*} (L : List α) (key : α → ℕ)
    (c : ℕ) :
    (boyerMooreThresholdTimed L key).val = some c ↔
      L.length + 1 < 2 * L.countP (fun x ↦ key x = c) := by
  unfold boyerMooreThresholdTimed
  simp only [Timed.bind_val, boyerMoorePass2_val, Nat.zero_add]
  constructor
  · intro h
    split_ifs at h with hlt
    · simp only [Timed.tick_val, Timed.pure_val, Option.some.injEq] at h
      subst h
      exact hlt
    · simp at h
  · intro hgt
    have hinv := boyerMoorePass1_inv key L [] (0, 0) (fun d ↦ by simp) c
    simp only [List.nil_append] at hinv
    have hst : (stepFoldl L 1 (boyerMooreStep key) (0, 0)).val.1 = c := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hinv
      omega
    rw [hst]
    simp [hgt]

/-! ### Step-Counted Sorting by Natural-Number Key -/

/-- Insert `x` into a sorted list `ys` ordered by `key`, charging `O(|ys|)` steps. -/
@[expose] def insertTimed {α : Type*} (key : α → ℕ) (x : α) : List α → Timed (List α)
  | [] => (Timed.pure [x]).tick 1
  | y :: ys =>
      if key x ≤ key y then
        (Timed.pure (x :: y :: ys)).tick 1
      else
        ((insertTimed key x ys).map fun r ↦ y :: r).tick 1

theorem insertTimed_perm {α : Type*} (key : α → ℕ) (x : α) :
    ∀ l : List α, (insertTimed key x l).val.Perm (x :: l)
  | [] => by simp [insertTimed]
  | y :: ys => by
      unfold insertTimed
      split_ifs
      · exact List.Perm.refl _
      · simp only [Timed.tick_val, Timed.map_val]
        exact ((insertTimed_perm key x ys).cons y).trans (List.Perm.swap x y ys)

theorem insertTimed_pairwise {α : Type*} (key : α → ℕ) (x : α) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a ≤ key b) →
      (insertTimed key x l).val.Pairwise (fun a b ↦ key a ≤ key b)
  | [], _ => by simp [insertTimed]
  | y :: ys, hpair => by
      unfold insertTimed
      split_ifs with hle
      · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hle
          · exact le_trans hle ((List.pairwise_cons.mp hpair).1 z hmem), hpair⟩
      · simp only [Timed.tick_val, Timed.map_val]
        have hys := (List.pairwise_cons.mp hpair).2
        have hrec := insertTimed_pairwise key x hys
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrec⟩
        have hz' := (insertTimed_perm key x ys).subset hz
        rcases List.mem_cons.mp hz' with rfl | hmem
        · omega
        · exact (List.pairwise_cons.mp hpair).1 z hmem

theorem insertTimed_steps_le {α : Type*} (key : α → ℕ) (x : α) :
    ∀ l : List α, (insertTimed key x l).steps ≤ l.length + 1
  | [] => by simp [insertTimed]
  | y :: ys => by
      unfold insertTimed
      split_ifs
      · simp
      · simp only [Timed.tick_steps, Timed.map_steps, List.length_cons]
        have := insertTimed_steps_le key x ys
        omega

/-- Sort `l` by nondecreasing `key`, returning a `List.Perm` and charging `≤ |l|^2 + |l|`
steps. -/
@[expose] def insertionSortTimed {α : Type*} (key : α → ℕ) : List α → Timed (List α)
  | [] => Timed.pure []
  | x :: xs => (insertionSortTimed key xs).bind (insertTimed key x)

theorem insertionSortTimed_perm {α : Type*} (key : α → ℕ) :
    ∀ l : List α, (insertionSortTimed key l).val.Perm l
  | [] => by simp [insertionSortTimed]
  | x :: xs => by
      simp only [insertionSortTimed, Timed.bind_val]
      exact (insertTimed_perm key x _).trans ((insertionSortTimed_perm key xs).cons x)

theorem insertionSortTimed_pairwise {α : Type*} (key : α → ℕ) :
    ∀ l : List α, (insertionSortTimed key l).val.Pairwise (fun a b ↦ key a ≤ key b)
  | [] => by simp [insertionSortTimed]
  | x :: xs => by
      simp only [insertionSortTimed, Timed.bind_val]
      exact insertTimed_pairwise key x (insertionSortTimed_pairwise key xs)

theorem insertionSortTimed_steps_le {α : Type*} (key : α → ℕ) :
    ∀ l : List α, (insertionSortTimed key l).steps ≤ l.length * (l.length + 1)
  | [] => by simp [insertionSortTimed]
  | x :: xs => by
      simp only [insertionSortTimed, Timed.bind_steps, List.length_cons]
      have h1 := insertionSortTimed_steps_le key xs
      have h2 := insertTimed_steps_le key x (insertionSortTimed key xs).val
      have hlen : (insertionSortTimed key xs).val.length = xs.length :=
        (insertionSortTimed_perm key xs).length_eq
      rw [hlen] at h2
      nlinarith

/-! ### Step-Counted List-to-Finset Conversion and List Append -/

/-- Step-counted conversion from `List α` to `Finset α`, charging `2 * l.length + 1` steps. -/
@[expose] def listToFinsetTimed {α : Type*} [DecidableEq α] (l : List α) : Timed (Finset α) :=
  (stepFoldl l 1 (fun x s ↦ ⟨insert x s, 1⟩) ∅).tick 1

private theorem listToFinsetTimed_fold_val {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (s : Finset α),
      (stepFoldl l 1 (fun x acc ↦ ⟨insert x acc, 1⟩) s).val = l.toFinset ∪ s
  | [], s => by simp
  | x :: xs, s => by
      simp only [stepFoldl_cons, Timed.tick_val, Timed.bind_val,
        listToFinsetTimed_fold_val, List.toFinset_cons]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

theorem listToFinsetTimed_val {α : Type*} [DecidableEq α] (l : List α) :
    (listToFinsetTimed l).val = l.toFinset := by
  unfold listToFinsetTimed
  simp [listToFinsetTimed_fold_val]

theorem listToFinsetTimed_steps_le {α : Type*} [DecidableEq α] (l : List α) :
    (listToFinsetTimed l).steps ≤ 2 * l.length + 1 := by
  unfold listToFinsetTimed
  have h := (stepFoldl_prefix_spec (fun _ _ ↦ True) 1
    (fun (x : α) (s : Finset α) ↦ ⟨insert x s, 1⟩) 1 l ∅ trivial
    (fun _ _ _ _ _ ↦ ⟨trivial, le_rfl⟩)).2
  simp only [Timed.tick_steps]
  omega

/-- Step-counted list concatenation `l₁ ++ l₂` via fold over `l₁`, charging `2 * l₁.length + 1`
steps. -/
@[expose] def listAppendTimed {α : Type*} (l₁ l₂ : List α) : Timed (List α) :=
  match l₁ with
  | [] => Timed.pure l₂ |>.tick 1
  | x :: xs => ((listAppendTimed xs l₂).map fun r ↦ x :: r).tick 2

theorem listAppendTimed_val {α : Type*} (l₁ l₂ : List α) :
    (listAppendTimed l₁ l₂).val = l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp [listAppendTimed]
  | cons x xs ih => simp [listAppendTimed, ih]

theorem listAppendTimed_steps_le {α : Type*} (l₁ l₂ : List α) :
    (listAppendTimed l₁ l₂).steps ≤ 2 * l₁.length + 1 := by
  induction l₁ with
  | nil => simp [listAppendTimed]
  | cons x xs ih =>
      simp only [listAppendTimed, Timed.tick_steps, Timed.map_steps, List.length_cons]
      omega

/-- Step-counted conversion from `List α` union an accumulator `Finset α`, charging at most
`2 * l.length + 1` steps. -/
@[expose] def listToFinsetUnionTimed {α : Type*} [DecidableEq α] (l : List α)
    (s₀ : Finset α) : Timed (Finset α) :=
  (stepFoldl l 1 (fun x s ↦ ⟨insert x s, 1⟩) s₀).tick 1

theorem listToFinsetUnionTimed_val {α : Type*} [DecidableEq α] (l : List α)
    (s₀ : Finset α) :
    (listToFinsetUnionTimed l s₀).val = l.toFinset ∪ s₀ :=
  listToFinsetTimed_fold_val l s₀

theorem listToFinsetUnionTimed_steps_le {α : Type*} [DecidableEq α] (l : List α)
    (s₀ : Finset α) :
    (listToFinsetUnionTimed l s₀).steps ≤ 2 * l.length + 1 := by
  unfold listToFinsetUnionTimed
  have h := (stepFoldl_prefix_spec (fun _ _ ↦ True) 1
    (fun (x : α) (s : Finset α) ↦ ⟨insert x s, 1⟩) 1 l s₀ trivial
    (fun _ _ _ _ _ ↦ ⟨trivial, le_rfl⟩)).2
  simp only [Timed.tick_steps]
  omega

/-- Step-counted sum `∑ i ∈ S, f i` over a finite domain `Fin n`, charging at most `2 * n`
steps. -/
@[expose] def finsetSumStepTimed {n : ℕ} (f : Fin n → ℤ) (S : Finset (Fin n)) : Timed ℤ :=
  stepRange 0 n 1 (fun j acc ↦
    if hj : j < n then
      if ⟨j, hj⟩ ∈ S then ⟨acc + f ⟨j, hj⟩, 1⟩ else ⟨acc, 1⟩
    else ⟨acc, 1⟩) 0

theorem finsetSumStepTimed_val {n : ℕ} (f : Fin n → ℤ) (S : Finset (Fin n)) :
    (finsetSumStepTimed f S).val = ∑ i ∈ S, f i := by
  let P : ℕ → ℤ → Prop := fun k acc ↦
    acc = ∑ i ∈ S.filter (fun i : Fin n ↦ i.val < k), f i
  have h0 : P 0 0 := by simp [P]
  have hspec := (stepRange_const_spec P 1 1
    (fun j acc ↦
      if hj : j < n then
        if ⟨j, hj⟩ ∈ S then ⟨acc + f ⟨j, hj⟩, 1⟩ else ⟨acc, 1⟩
      else ⟨acc, 1⟩) n 0 0 h0
    fun j acc _ hj hPj ↦ by
      have hjn : j < n := by omega
      dsimp only [P] at hPj ⊢
      refine ⟨?_, by split_ifs <;> rfl⟩
      simp only [hjn, ↓reduceDIte]
      by_cases hjS : (⟨j, hjn⟩ : Fin n) ∈ S
      · simp only [hjS, ↓reduceIte]
        have hnot : (⟨j, hjn⟩ : Fin n) ∉ S.filter (fun i : Fin n ↦ i.val < j) := by
          simp
        have hfilt : S.filter (fun i : Fin n ↦ i.val < j + 1) =
            insert ⟨j, hjn⟩ (S.filter (fun i : Fin n ↦ i.val < j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hiS, hij⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
            · exact Or.inr ⟨hiS, hlt⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hiS, hlt⟩)
            · have hieq : i = ⟨j, hjn⟩ := Fin.ext heq
              refine ⟨hieq ▸ hjS, ?_⟩
              omega
            · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt, Finset.sum_insert hnot, hPj, add_comm]
      · simp only [hjS, ↓reduceIte]
        have hfilt : S.filter (fun i : Fin n ↦ i.val < j + 1) =
            S.filter (fun i : Fin n ↦ i.val < j) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hij⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
            · exact ⟨hiS, hlt⟩
            · exact False.elim (hjS ((Fin.ext heq : i = ⟨j, hjn⟩) ▸ hiS))
          · rintro ⟨hiS, hlt⟩
            exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt, hPj]).1
  simp only [Nat.zero_add, P] at hspec
  have hS : S.filter (fun i : Fin n ↦ i.val < n) = S := by
    ext i
    simp
  rw [hS] at hspec
  exact hspec

theorem finsetSumStepTimed_steps_le {n : ℕ} (f : Fin n → ℤ) (S : Finset (Fin n)) :
    (finsetSumStepTimed f S).steps ≤ 2 * n := by
  have h := (stepRange_const_spec (fun _ _ ↦ True) 1 1
    (fun j acc ↦
      if hj : j < n then
        if ⟨j, hj⟩ ∈ S then ⟨acc + f ⟨j, hj⟩, 1⟩ else ⟨acc, 1⟩
      else ⟨acc, 1⟩) n 0 0 trivial
    fun _ _ _ _ _ ↦ ⟨trivial, by split_ifs <;> rfl⟩).2
  unfold finsetSumStepTimed
  omega

/-- Step-counted $O(n)$ profit-window setup and item-profit scaling pass: computes
`(∀ i, 0 ≤ prof i, max_i prof i)` in a linear scan, evaluates `mkWindow`, and materializes
`scaleFn (prof i)` into a `SizedArray ℤ n`, charging at most `5 * n + 2` elementary steps. -/
@[expose] def profitWindowSetupTimed {n : ℕ} [NeZero n] (prof : Fin n → ℤ)
    (mkWindow : Bool → ℤ → ℤ × ℤ) (scaleFn : ℤ → ℤ) : Timed ((Fin n → ℤ) × ℤ × ℤ) :=
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  (stepRange 0 n 1 (fun j (st : Bool × ℤ) ↦
    if hj : j < n then
      let pj := prof ⟨j, hj⟩
      ⟨(st.1 && decide (0 ≤ pj), max st.2 pj), 1⟩
    else ⟨st, 1⟩) (true, prof i0)).bind fun res1 ↦
      let win := mkWindow res1.1 res1.2
      (SizedArray.mkTimed n (0 : ℤ)).bind fun arr0 ↦
        (stepRange 0 n 1 (fun j (arr : SizedArray ℤ n) ↦
          if hj : j < n then
            arr.writeSA j hj (scaleFn (prof ⟨j, hj⟩))
          else Timed.pure arr) arr0).bind fun arr1 ↦
            Timed.pure (fun i : Fin n ↦ arr1.get i.val i.isLt, win.1, win.2) |>.tick 1

theorem profitWindowSetupTimed_spec {n : ℕ} [NeZero n] (prof : Fin n → ℤ)
    (mkWindow : Bool → ℤ → ℤ × ℤ) (scaleFn : ℤ → ℤ) :
    ∃ (b : Bool) (pmax : ℤ),
      (b = true ↔ ∀ i : Fin n, 0 ≤ prof i) ∧
      (∀ i : Fin n, prof i ≤ pmax) ∧
      (∃ i : Fin n, prof i = pmax) ∧
      (profitWindowSetupTimed prof mkWindow scaleFn).val =
        (fun i ↦ scaleFn (prof i), (mkWindow b pmax).1, (mkWindow b pmax).2) := by
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let P₁ : ℕ → Bool × ℤ → Prop := fun k st ↦
    (st.1 = true ↔ ∀ i : Fin n, i.val < k → 0 ≤ prof i) ∧
    (∀ i : Fin n, i.val < k → prof i ≤ st.2) ∧
    (∃ i : Fin n, prof i = st.2)
  have hP₁0 : P₁ 0 (true, prof i0) :=
    ⟨⟨fun _ _ hk ↦ by omega, fun _ ↦ rfl⟩, fun _ hk ↦ by omega, ⟨i0, rfl⟩⟩
  have hscan1 := (stepRange_const_spec P₁ 1 1
    (fun j (st : Bool × ℤ) ↦
      if hj : j < n then
        let pj := prof ⟨j, hj⟩
        ⟨(st.1 && decide (0 ≤ pj), max st.2 pj), 1⟩
      else ⟨st, 1⟩) n 0 (true, prof i0) hP₁0
    fun j st _ hj hPj ↦ by
      have hjn : j < n := by omega
      rcases hPj with ⟨hb, hle, ⟨imax, himax⟩⟩
      refine ⟨?_, by split_ifs; rfl⟩
      simp only [hjn, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hb]
        constructor
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact h1 i hlt
          · have hieq : i = ⟨j, hjn⟩ := Fin.ext heq
            exact hieq ▸ h2
        · intro hall
          exact ⟨fun i hi ↦ hall i (Nat.lt_succ_of_lt hi), hall ⟨j, hjn⟩ (Nat.lt_succ_self j)⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact le_trans (hle i hlt) (le_max_left _ _)
        · have hieq : i = ⟨j, hjn⟩ := Fin.ext heq
          exact hieq ▸ le_max_right _ _
      · by_cases hmx : st.2 ≤ prof ⟨j, hjn⟩
        · exact ⟨⟨j, hjn⟩, (max_eq_right hmx).symm⟩
        · exact ⟨imax, himax.trans (max_eq_left (le_of_not_ge hmx)).symm⟩).1
  simp only [Nat.zero_add] at hscan1
  let res1 := (stepRange 0 n 1 (fun j (st : Bool × ℤ) ↦
    if hj : j < n then
      let pj := prof ⟨j, hj⟩
      ⟨(st.1 && decide (0 ≤ pj), max st.2 pj), 1⟩
    else ⟨st, 1⟩) (true, prof i0)).val
  let arr0 := (SizedArray.mkTimed n (0 : ℤ)).val
  let P₂ : ℕ → SizedArray ℤ n → Prop := fun k arr ↦
    ∀ (j : ℕ) (hj : j < k) (hjn : j < n), arr.get j hjn = scaleFn (prof ⟨j, hjn⟩)
  have hscan2 := (stepRange_const_spec P₂ 1 1
    (fun j (arr : SizedArray ℤ n) ↦
      if hj : j < n then arr.writeSA j hj (scaleFn (prof ⟨j, hj⟩)) else Timed.pure arr)
    n 0 arr0 (fun _ hj _ ↦ by omega)
    fun j arr _ hj hPj ↦ by
      have hjn : j < n := by omega
      refine ⟨?_, by simp only [hjn, ↓reduceDIte, SizedArray.writeSA_steps]; rfl⟩
      simp only [hjn, ↓reduceDIte, SizedArray.writeSA_val]
      intro u hu hun
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · rw [SizedArray.get_set_ne _ hjn hun (ne_of_lt hlt)]
        exact hPj u hlt hun
      · rw [SizedArray.get_set_self]).1
  simp only [Nat.zero_add] at hscan2
  refine ⟨res1.1, res1.2, ?_, ?_, hscan1.2.2, ?_⟩
  · simpa [Fin.isLt] using hscan1.1
  · intro i; exact hscan1.2.1 i i.isLt
  · unfold profitWindowSetupTimed
    simp only [Timed.bind_val, Timed.tick_val, Timed.pure_val]
    refine Prod.ext (funext fun i ↦ hscan2 i.val i.isLt i.isLt) rfl

theorem profitWindowSetupTimed_steps_le {n : ℕ} [NeZero n] (prof : Fin n → ℤ)
    (mkWindow : Bool → ℤ → ℤ × ℤ) (scaleFn : ℤ → ℤ) :
    (profitWindowSetupTimed prof mkWindow scaleFn).steps ≤ 5 * n + 2 := by
  unfold profitWindowSetupTimed
  have h1 := (stepRange_const_spec (fun _ _ ↦ True) 1 1
    (fun j (st : Bool × ℤ) ↦
      if hj : j < n then
        ⟨(st.1 && decide (0 ≤ prof ⟨j, hj⟩), max st.2 (prof ⟨j, hj⟩)), 1⟩
      else ⟨st, 1⟩) n 0 (true, prof ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) trivial
    fun _ _ _ _ _ ↦ ⟨trivial, by split_ifs <;> rfl⟩).2
  have h2 := (stepRange_const_spec (fun _ _ ↦ True) 1 1
    (fun j (arr : SizedArray ℤ n) ↦
      if hj : j < n then arr.writeSA j hj (scaleFn (prof ⟨j, hj⟩)) else Timed.pure arr)
    n 0 (SizedArray.mkTimed n (0 : ℤ)).val trivial fun _ _ _ _ _ ↦ ⟨trivial, by
      split_ifs
      · simp [SizedArray.writeSA_steps]
      · simp⟩).2
  simp only [Timed.bind_steps, Timed.tick_steps, Timed.pure_steps, SizedArray.mkTimed_steps]
  omega

end Papers.arxiv_2609_17713

