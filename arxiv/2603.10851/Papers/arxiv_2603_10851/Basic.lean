module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Boza, "New Upper Bounds for the
   Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and $R(3,3,6)$", arXiv:2603.10851,
   https://arxiv.org/abs/2603.10851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.Ramsey.ExactValues
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Combinatorics.ExtremalGraphTheory.RamseyAlteration
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Basic Ramsey Sum Bounds, Neighborhood Color Pullbacks, and Parity Refinements

This module formalizes Section 1 of Luis Boza's paper on upper bounds for classical multicolor
Ramsey numbers (`arXiv:2603.10851v2`), proved under standard Lean axioms on top of
`SimpleGraph.multicolorCliqueRamsey` and `SimpleGraph.TopEdgeLabeling`:

1. **The multicolor sum bound `ramseySumBound`**: defines
   `ramseySumBound k := 2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) - |κ|`
   (representing $P(k_1, \dots, k_r)$ with guarded `ℕ` subtraction), proves equivalence
   invariance, lower bounds (`2 ≤ ramseySumBound k`), the exact `ℤ` cast formula, and explicit
   evaluations on `Fin 2`, `Fin 3`, `Fin 4`, constant tuples, and `Fin.snoc` tuples.
2. **Color-neighborhood pullback**: for a `κ`-edge-labeling `C` avoiding `K_{k i}` in each color
   `i`, pulling back `C` to the `i₀`-neighborhood of a vertex `v` avoids `K_{k i}` for `i ≠ i₀`
   and avoids `K_{k i₀ - 1}` for `i₀`.
3. **Regularity of critical colorings**: derives `degree ≤ R(..., k_{i₀} - 1, ...) - 1`, exact
   regularity on `P(k) - 1` vertices, and the color-class edge-count formula.
4. **Greenwood–Gleason sum and parity upper bound**: establishes
   `multicolorCliqueRamsey k ≤ ramseySumBound k`, and strict inequality
   `multicolorCliqueRamsey k ≤ ramseySumBound k - 1` when both `ramseySumBound k` and some
   decremented Ramsey number are even.

## Main declarations

- `Papers.arxiv_2603_10851.ramseySumBound`: the multicolor Greenwood–Gleason sum bound $P(k)$,
  with tuple update/bridging helpers `multicolorCliqueRamsey_fin_one`,
  `multicolorCliqueRamsey_fin_two_vec`, `multicolorCliqueRamsey_fin_three_two_left`,
  `multicolorCliqueRamsey_fin_three_two_mid`, `update_fin_three_zero`, `update_fin_three_one`,
  `update_fin_three_two`, `update_snoc_last`, `snoc_const_three_four_two`, and
  `snoc_const_three_four_three`.
- `Papers.arxiv_2603_10851.cliqueFree_pullback_neighborSet`: neighborhood pullback preserving
  decrements of clique-freeness.
- `Papers.arxiv_2603_10851.degree_labelGraph_le`,
  `Papers.arxiv_2603_10851.degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one`,
  `Papers.arxiv_2603_10851.two_mul_card_edgeFinset_labelGraph_eq_of_card_eq`,
  `Papers.arxiv_2603_10851.card_edgeFinset_labelGraph_eq_div_two_of_card_eq`: degree upper
  bound, regularity on $P(k) - 1$ vertices, and color-class edge-count formula.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_le_ramseySumBound`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_even`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_lt_ramseySumBound_of_even`: general upper
  bound and even-parity strict refinement.

## Source correspondence

Corresponds to Section 1 of `UpperBoundsClassicalRamsey.tex`
(`arXiv:2603.10851v2`):
- Definition of $P(k_1, \dots, k_r)$ (lines 88–92): `ramseySumBound`.
- Theorem 1.1 (lines 94–97 & 150–152):
  `multicolorCliqueRamsey_le_ramseySumBound`,
  `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_even`,
  `multicolorCliqueRamsey_lt_ramseySumBound_of_even`.
- Lemma 1.2 (lines 114–148):
  `degree_labelGraph_le`,
  `degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one`,
  `degree_labelGraph_eq_of_eq_ramseySumBound_sub_one`,
  `two_mul_card_edgeFinset_labelGraph_eq_of_card_eq`,
  `two_mul_card_edgeFinset_labelGraph_eq`,
  `card_edgeFinset_labelGraph_eq_div_two_of_card_eq`,
  `card_edgeFinset_labelGraph_eq_div_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10851

open SimpleGraph

/-! ### 1. Multicolor Sum Bound and Guarded Subtraction API -/

section SumBound

/-- For any finite color palette `κ` and target clique sizes `k : κ → ℕ` with `1 ≤ k i`, the
multicolor clique Ramsey number is at least `1`. -/
theorem one_le_multicolorCliqueRamsey {κ : Type*} [Finite κ] {k : κ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    1 ≤ multicolorCliqueRamsey k := by
  let C : TopEdgeLabeling (Fin 0) κ := default
  have hfree : ∀ i : κ, (C.labelGraph i).CliqueFree (k i) := by
    intro i S hS
    have hcard : S.card = k i := hS.card_eq
    have hne : S.Nonempty := Finset.card_pos.mp (by have := hk i; omega)
    obtain ⟨x, _⟩ := hne
    exact Fin.elim0 x
  have hlt := lt_multicolorCliqueRamsey_of_cliqueFree C hfree
  rw [Fintype.card_fin] at hlt
  omega

/-- The multicolor Greenwood–Gleason sum bound
`P(k) = 2 - |κ| + ∑ i : κ, R(Function.update k i (k i - 1))`, written with guarded `ℕ`
subtraction as `2 + ∑ i, R(...) - |κ|`. -/
noncomputable def ramseySumBound {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ → ℕ) : ℕ :=
  2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) - Fintype.card κ

/-- Definitional unfolding of `ramseySumBound`. -/
lemma ramseySumBound_def {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ → ℕ) :
    ramseySumBound k =
      2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) - Fintype.card κ := by
  rfl

/-- `ramseySumBound` is invariant under reindexing the color palette along an equivalence
`e : κ' ≃ κ`. -/
theorem ramseySumBound_comp_equiv {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (e : κ' ≃ κ) (k : κ → ℕ) :
    ramseySumBound (k ∘ e) = ramseySumBound k := by
  rw [ramseySumBound_def, ramseySumBound_def, Fintype.card_congr e]
  congr 1
  rw [show (∑ j : κ', multicolorCliqueRamsey (Function.update (k ∘ e) j ((k ∘ e) j - 1))) =
      ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) from by
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    have hupd : Function.update (k ∘ e) j ((k ∘ e) j - 1) =
        Function.update k (e j) (k (e j) - 1) ∘ e := by
      ext x
      by_cases hxj : x = j
      · subst hxj
        simp
      · simp [hxj, e.injective.ne hxj]
    rw [hupd, multicolorCliqueRamsey_comp_equiv e]]

/-- Lower bound on the unsubtracted sum ensuring that the `ℕ` subtraction in `ramseySumBound`
never underflows when `∀ i, 2 ≤ k i`. -/
theorem card_le_two_add_sum_multicolorCliqueRamsey {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) :
    Fintype.card κ + 2 ≤
      2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) := by
  have hterm : ∀ i : κ, 1 ≤ multicolorCliqueRamsey (Function.update k i (k i - 1)) := by
    intro i
    apply one_le_multicolorCliqueRamsey
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      have := hk j
      omega
    · simp only [Function.update_of_ne hji]
      have := hk j
      omega
  have hsum : Fintype.card κ ≤ ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) := by
    calc
      Fintype.card κ = ∑ _i : κ, 1 := by simp
      _ ≤ ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
  omega

/-- Rewriting `ramseySumBound k + Fintype.card κ` without `ℕ` subtraction when `∀ i, 2 ≤ k i`. -/
theorem ramseySumBound_add_card_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) :
    ramseySumBound k + Fintype.card κ =
      2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) := by
  have hle := card_le_two_add_sum_multicolorCliqueRamsey hk
  rw [ramseySumBound_def]
  omega

/-- When every color has target clique size at least `2`, `2 ≤ ramseySumBound k`. -/
theorem two_le_ramseySumBound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) : 2 ≤ ramseySumBound k := by
  have hle := card_le_two_add_sum_multicolorCliqueRamsey hk
  rw [ramseySumBound_def]
  omega

/-- When every color has target clique size at least `2`, `1 ≤ ramseySumBound k - 1`. -/
theorem one_le_ramseySumBound_sub_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) : 1 ≤ ramseySumBound k - 1 := by
  have h2 := two_le_ramseySumBound hk
  omega

/-- Exact `ℤ`-valued identity `(ramseySumBound k : ℤ) = 2 - |κ| + ∑ i, R(...)`, avoiding
`ℕ` subtraction underflow. -/
theorem intCast_ramseySumBound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) :
    (ramseySumBound k : ℤ) =
      2 - (Fintype.card κ : ℤ) +
        ∑ i : κ, (multicolorCliqueRamsey (Function.update k i (k i - 1)) : ℤ) := by
  have hadd : (ramseySumBound k + Fintype.card κ : ℤ) =
      (2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) : ℕ) := by
    exact_mod_cast ramseySumBound_add_card_eq hk
  push_cast at hadd
  linarith

end SumBound

/-! ### 2. Dropping Color `2` and Evaluating on Concrete Tuples -/

section TupleHelpers

/-- Prepending a color of clique order `2` via `Matrix.vecCons` leaves `multicolorCliqueRamsey`
unchanged. -/
theorem multicolorCliqueRamsey_vecCons_two {n : ℕ} (k : Fin n → ℕ) :
    multicolorCliqueRamsey (Matrix.vecCons 2 k) = multicolorCliqueRamsey k :=
  multicolorCliqueRamsey_cons_two k

/-- One-color Ramsey number `R(a) = a`. -/
theorem multicolorCliqueRamsey_fin_one (a : ℕ) :
    multicolorCliqueRamsey ![a] = a := by
  simpa using multicolorCliqueRamsey_unique ![a]

/-- Two-color vector Ramsey number `R(a, b) = cliqueRamsey a b`. -/
theorem multicolorCliqueRamsey_fin_two_vec (a b : ℕ) :
    multicolorCliqueRamsey ![a, b] = cliqueRamsey a b := by
  simpa using multicolorCliqueRamsey_fin_two ![a, b]

/-- Swapping the first two coordinates of a 3-color tuple preserves `multicolorCliqueRamsey`. -/
theorem multicolorCliqueRamsey_fin_three_swap_zero_one (a b c : ℕ) :
    multicolorCliqueRamsey ![a, b, c] = multicolorCliqueRamsey ![b, a, c] := by
  have hcomp : ![b, a, c] = ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp, multicolorCliqueRamsey_comp_equiv]

/-- Swapping the last two coordinates of a 3-color tuple preserves `multicolorCliqueRamsey`. -/
theorem multicolorCliqueRamsey_fin_three_swap_one_two (a b c : ℕ) :
    multicolorCliqueRamsey ![a, b, c] = multicolorCliqueRamsey ![a, c, b] := by
  have hcomp : ![a, c, b] = ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp, multicolorCliqueRamsey_comp_equiv]

/-- Swapping the outer coordinates of a 3-color tuple preserves `multicolorCliqueRamsey`. -/
theorem multicolorCliqueRamsey_fin_three_swap_zero_two (a b c : ℕ) :
    multicolorCliqueRamsey ![a, b, c] = multicolorCliqueRamsey ![c, b, a] := by
  have hcomp : ![c, b, a] = ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp, multicolorCliqueRamsey_comp_equiv]

/-- `R(2, a, b) = R(a, b)`. -/
theorem multicolorCliqueRamsey_fin_three_two_left (a b : ℕ) :
    multicolorCliqueRamsey ![2, a, b] = cliqueRamsey a b := by
  rw [multicolorCliqueRamsey_vecCons_two, multicolorCliqueRamsey_fin_two_vec]

/-- `R(a, 2, b) = R(a, b)`. -/
theorem multicolorCliqueRamsey_fin_three_two_mid (a b : ℕ) :
    multicolorCliqueRamsey ![a, 2, b] = cliqueRamsey a b := by
  rw [multicolorCliqueRamsey_fin_three_swap_zero_one, multicolorCliqueRamsey_fin_three_two_left]

/-- `R(a, b, 2) = R(a, b)`. -/
theorem multicolorCliqueRamsey_fin_three_two_right (a b : ℕ) :
    multicolorCliqueRamsey ![a, b, 2] = cliqueRamsey a b := by
  rw [multicolorCliqueRamsey_fin_three_swap_zero_two, multicolorCliqueRamsey_fin_three_two_left,
    cliqueRamsey_comm]

private lemma update_vecCons_zero {α : Type*} {n : ℕ} (x y : α) (u : Fin n → α) :
    Function.update (Matrix.vecCons x u) 0 y = Matrix.vecCons y u := by
  ext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_ne_zero]

private lemma update_vecCons_succ {α : Type*} {n : ℕ} (x y : α) (u : Fin n → α) (i : Fin n) :
    Function.update (Matrix.vecCons x u) i.succ y = Matrix.vecCons x (Function.update u i y) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero i).symm]
  | succ j =>
    by_cases hji : j = i
    · subst hji; simp
    · simp [(Fin.succ_injective n).ne hji, hji]

private lemma update_fin_two_zero {α : Type*} (a b x : α) :
    Function.update ![a, b] 0 x = ![x, b] :=
  update_vecCons_zero a x ![b]

private lemma update_fin_two_one {α : Type*} (a b x : α) :
    Function.update ![a, b] 1 x = ![a, x] := by
  rw [show (1 : Fin 2) = Fin.succ 0 by rfl, update_vecCons_succ]
  congr 1
  exact update_vecCons_zero b x ![]

/-- Updating coordinate `0` of `![a, b, c]`. -/
theorem update_fin_three_zero {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 0 x = ![x, b, c] :=
  update_vecCons_zero a x ![b, c]

/-- Updating coordinate `1` of `![a, b, c]`. -/
theorem update_fin_three_one {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 1 x = ![a, x, c] := by
  rw [show (1 : Fin 3) = Fin.succ 0 by rfl, update_vecCons_succ, update_fin_two_zero]

/-- Updating coordinate `2` of `![a, b, c]`. -/
theorem update_fin_three_two {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 2 x = ![a, b, x] := by
  rw [show (2 : Fin 3) = Fin.succ 1 by rfl, update_vecCons_succ, update_fin_two_one]

private lemma update_fin_four_zero {α : Type*} (a b c d x : α) :
    Function.update ![a, b, c, d] 0 x = ![x, b, c, d] :=
  update_vecCons_zero a x ![b, c, d]

private lemma update_fin_four_one {α : Type*} (a b c d x : α) :
    Function.update ![a, b, c, d] 1 x = ![a, x, c, d] := by
  rw [show (1 : Fin 4) = Fin.succ 0 by rfl, update_vecCons_succ, update_fin_three_zero]

private lemma update_fin_four_two {α : Type*} (a b c d x : α) :
    Function.update ![a, b, c, d] 2 x = ![a, b, x, d] := by
  rw [show (2 : Fin 4) = Fin.succ 1 by rfl, update_vecCons_succ, update_fin_three_one]

private lemma update_fin_four_three {α : Type*} (a b c d x : α) :
    Function.update ![a, b, c, d] 3 x = ![a, b, c, x] := by
  rw [show (3 : Fin 4) = Fin.succ 2 by rfl, update_vecCons_succ, update_fin_three_two]

/-- Updating the last coordinate of `Fin.snoc`. -/
theorem update_snoc_last {α : Type*} {n : ℕ} (p : Fin n → α) (a x : α) :
    Function.update (Fin.snoc p a) (Fin.last n) x = Fin.snoc (α := fun _ ↦ α) p x := by
  ext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.castSucc_ne_last]

private lemma update_snoc_castSucc {α : Type*} {n : ℕ} (p : Fin n → α) (a x : α) (i : Fin n) :
    Function.update (Fin.snoc p a) i.castSucc x =
      Fin.snoc (α := fun _ ↦ α) (Function.update p i x) a := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [(Fin.castSucc_ne_last i).symm]
  | cast j =>
    by_cases hji : j = i
    · subst hji
      simp
    · simp [(Fin.castSucc_injective n).ne hji, hji]

/-- Explicit `ramseySumBound` formula on `Fin 2`. -/
@[simp, grind =]
theorem ramseySumBound_fin_two (a b : ℕ) :
    ramseySumBound ![a, b] = cliqueRamsey (a - 1) b + cliqueRamsey a (b - 1) := by
  rw [ramseySumBound_def, Fin.sum_univ_two]
  simp [update_fin_two_zero, update_fin_two_one, multicolorCliqueRamsey_fin_two_vec]

/-- Explicit `ramseySumBound` formula on `Fin 3`. -/
@[simp, grind =]
theorem ramseySumBound_fin_three (a b c : ℕ) :
    ramseySumBound ![a, b, c] =
      multicolorCliqueRamsey ![a - 1, b, c] + multicolorCliqueRamsey ![a, b - 1, c] +
        multicolorCliqueRamsey ![a, b, c - 1] - 1 := by
  rw [ramseySumBound_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fintype.card_fin]
  rw [update_fin_three_zero, update_fin_three_one, update_fin_three_two]
  omega

/-- Explicit `ramseySumBound` formula on `Fin 4`. -/
@[simp, grind =]
theorem ramseySumBound_fin_four (a b c d : ℕ) :
    ramseySumBound ![a, b, c, d] =
      multicolorCliqueRamsey ![a - 1, b, c, d] + multicolorCliqueRamsey ![a, b - 1, c, d] +
        multicolorCliqueRamsey ![a, b, c - 1, d] +
        multicolorCliqueRamsey ![a, b, c, d - 1] - 2 := by
  rw [ramseySumBound_def, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fintype.card_fin]
  rw [update_fin_four_zero, update_fin_four_one, update_fin_four_two, update_fin_four_three]
  omega

/-- General evaluation of `ramseySumBound` on a constant tuple `fun _ : Fin (n + 1) ↦ m`. -/
theorem ramseySumBound_const (n m : ℕ) :
    ramseySumBound (fun _ : Fin (n + 1) ↦ m) =
      1 + (n + 1) * multicolorCliqueRamsey (Fin.cons (m - 1) (fun _ : Fin n ↦ m)) - n := by
  rw [ramseySumBound_def, Fintype.card_fin]
  have hterm : ∀ i : Fin (n + 1),
      multicolorCliqueRamsey (Function.update (fun _ : Fin (n + 1) ↦ m) i (m - 1)) =
        multicolorCliqueRamsey (Fin.cons (m - 1) (fun _ : Fin n ↦ m)) := by
    intro i
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i
    have hcomp : Fin.cons (m - 1) (fun _ : Fin n ↦ m) =
        Function.update (fun _ : Fin (n + 1) ↦ m) i (m - 1) ∘ e := by
      ext j
      cases j using Fin.cases with
      | zero => simp [e]
      | succ j =>
        have hne : e j.succ ≠ i := fun h ↦ by
          have : j.succ = e.symm i := e.injective (by simpa [e] using h)
          have h0 : e.symm i = 0 := by simp [e]
          exact Fin.succ_ne_zero j (this.trans h0)
        simp [hne]
    rw [hcomp, multicolorCliqueRamsey_comp_equiv e]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- Explicit `ramseySumBound` formula on `fun _ : Fin (n + 1) ↦ 3`, yielding
`1 + (n + 1) * R_n(3) - n`. -/
theorem ramseySumBound_const_three (n : ℕ) :
    ramseySumBound (fun _ : Fin (n + 1) ↦ 3) =
      1 + (n + 1) * multicolorCliqueRamsey (fun _ : Fin n ↦ 3) - n := by
  rw [ramseySumBound_const, show (3 - 1 : ℕ) = 2 by rfl, multicolorCliqueRamsey_cons_two]

/-- Explicit `ramseySumBound` formula on `Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4`, i.e.,
`P(3, ..., 3, 4)` with `n + 1` threes and one `4`. -/
theorem ramseySumBound_snoc_const_three_four (n : ℕ) :
    ramseySumBound (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) =
      (n + 1) * multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) +
        multicolorCliqueRamsey (fun _ : Fin (n + 2) ↦ 3) - n := by
  rw [ramseySumBound_def, Fintype.card_fin, Fin.sum_univ_castSucc]
  have hlast : multicolorCliqueRamsey
      (Function.update (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) (Fin.last (n + 1))
        (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin (n + 1) ↦ 3) 4 (Fin.last (n + 1)) - 1)) =
      multicolorCliqueRamsey (fun _ : Fin (n + 2) ↦ 3) := by
    rw [Fin.snoc_last (α := fun _ ↦ ℕ), show (4 - 1 : ℕ) = 3 by rfl, update_snoc_last]
    have hconst : Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 3 = fun _ : Fin (n + 2) ↦ 3 := by
      ext j
      induction j using Fin.lastCases <;> simp
    rw [hconst]
  have hcast : ∀ i : Fin (n + 1),
      multicolorCliqueRamsey
        (Function.update (Fin.snoc (fun _ : Fin (n + 1) ↦ 3) 4) i.castSucc
          (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin (n + 1) ↦ 3) 4 i.castSucc - 1)) =
        multicolorCliqueRamsey (Fin.snoc (fun _ : Fin n ↦ 3) 4) := by
    intro i
    rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), show (3 - 1 : ℕ) = 2 by rfl, update_snoc_castSucc]
    let a : Fin (n + 2) := i.castSucc
    let b : Fin (n + 2) := (Fin.last n).castSucc
    let c : Fin (n + 2) := Fin.last (n + 1)
    let e : Fin (n + 2) ≃ Fin (n + 2) := (Equiv.swap a b).trans (Equiv.swap a c)
    have hac : a ≠ c := Fin.castSucc_ne_last i
    have hbc : b ≠ c := Fin.castSucc_ne_last (Fin.last n)
    let lhs : Fin (n + 2) → ℕ :=
      Fin.snoc (α := fun _ ↦ ℕ) (Fin.snoc (α := fun _ ↦ ℕ) (fun _ : Fin n ↦ 3) 4) 2
    let rhs : Fin (n + 2) → ℕ :=
      Fin.snoc (α := fun _ ↦ ℕ) (Function.update (fun _ : Fin (n + 1) ↦ 3) i 2) 4
    have hcomp : lhs = rhs ∘ e := by
      ext j
      induction j using Fin.lastCases with
      | last =>
        have he : e c = a := by
          simp [e, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        have hl : lhs c = 2 := Fin.snoc_last (α := fun _ ↦ ℕ) 2 _
        change lhs c = rhs (e c)
        rw [hl, he]
        simp [rhs, a]
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          have he : e b = c := by simp [e]
          have hl : lhs b = 4 := by simp [lhs, b]
          change lhs b = rhs (e b)
          rw [hl, he]
          exact (Fin.snoc_last (α := fun _ ↦ ℕ) 4 _).symm
        | cast j =>
          let x : Fin (n + 2) := j.castSucc.castSucc
          have hxb : x ≠ b := (Fin.castSucc_injective (n + 1)).ne (Fin.castSucc_ne_last j)
          have hxc : x ≠ c := Fin.castSucc_ne_last j.castSucc
          have hswap_ne_c : Equiv.swap a b x ≠ c := fun h ↦ hxc <| by
            have hx := congrArg (Equiv.swap a b) h
            rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at hx
          have hex_ne_c : e x ≠ c := fun h ↦ hxb <| by
            have h1 : Equiv.swap a b x = a := by simpa [e] using congrArg (Equiv.swap a c) h
            simpa using congrArg (Equiv.swap a b) h1
          have hex_ne_a : e x ≠ a := fun h ↦ hswap_ne_c <| by
            simpa [e] using congrArg (Equiv.swap a c) h
          obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), e x = y.castSucc :=
            ⟨(e x).castPred hex_ne_c, (Fin.castSucc_castPred (e x) hex_ne_c).symm⟩
          have hyi : y ≠ i := fun hyi ↦ hex_ne_a (hy.trans (congrArg Fin.castSucc hyi))
          have hl : lhs x = 3 := by simp [lhs, x]
          change lhs x = rhs (e x)
          rw [hl, hy]
          simp [rhs, hyi]
    change multicolorCliqueRamsey rhs = _
    rw [← multicolorCliqueRamsey_comp_equiv e rhs, ← hcomp]
    exact multicolorCliqueRamsey_snoc_two (Fin.snoc (fun _ : Fin n ↦ 3) 4)
  rw [hlast, Finset.sum_congr rfl fun i _ ↦ hcast i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- Bridging lemma identifying `Fin.snoc (fun _ : Fin 2 ↦ 3) 4` with `![3, 3, 4]`. -/
theorem snoc_const_three_four_two :
    Fin.snoc (fun _ : Fin 2 ↦ 3) 4 = ![3, 3, 4] := by
  ext i; fin_cases i <;> rfl

/-- Bridging lemma identifying `Fin.snoc (fun _ : Fin 3 ↦ 3) 4` with `![3, 3, 3, 4]`. -/
theorem snoc_const_three_four_three :
    Fin.snoc (fun _ : Fin 3 ↦ 3) 4 = ![3, 3, 3, 4] := by
  ext i; fin_cases i <;> rfl

end TupleHelpers

/-! ### 3. Color-Neighborhood Pullback and Regularity of Critical Colorings -/

section NeighborhoodAndRegularity

/-- Adjacency characterization in a color class of a pulled-back complete-graph edge labeling. -/
theorem labelGraph_pullback_adj {V V' κ : Type*} (C : TopEdgeLabeling V κ) (f : V' ↪ V)
    (i : κ) (x y : V') :
    ((C.pullback f).labelGraph i).Adj x y ↔ (C.labelGraph i).Adj (f x) (f y) := by
  simp only [TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.pullback, EdgeLabeling.get_eq,
    EdgeLabeling.pullback_apply]
  constructor
  · rintro ⟨hxy, hget⟩
    refine ⟨f.injective.ne hxy, ?_⟩
    convert hget using 2
    apply Subtype.ext
    simp
  · rintro ⟨hxy, hget⟩
    refine ⟨fun h ↦ hxy (congrArg f h), ?_⟩
    convert hget using 2
    apply Subtype.ext
    simp

/-- If `C` avoids monochromatic cliques of order `k i` in each color `i`, then pulling back `C`
to the `i₀`-neighborhood of any vertex `v` avoids `K_{k i}` for `i ≠ i₀` and avoids
`K_{k i₀ - 1}` for `i₀`. -/
theorem cliqueFree_pullback_neighborSet {V κ : Type*} [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (C : TopEdgeLabeling V κ)
    (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i)) (v : V) (i₀ : κ) :
    ∀ i, ((C.pullback (Function.Embedding.subtype
      (fun x : V ↦ x ∈ (C.labelGraph i₀).neighborSet v))).labelGraph i).CliqueFree
        (Function.update k i₀ (k i₀ - 1) i) := by
  classical
  let emb : (C.labelGraph i₀).neighborSet v ↪ V :=
    Function.Embedding.subtype (fun x : V ↦ x ∈ (C.labelGraph i₀).neighborSet v)
  intro i
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self]
    intro S hS
    let S' : Finset V := S.map emb
    have hv_notMem : v ∉ S' := by
      simp only [S', Finset.mem_map, Subtype.exists, mem_neighborSet]
      rintro ⟨u, hu, _, huv⟩
      exact (C.labelGraph i).ne_of_adj hu (by simpa [emb] using huv.symm)
    have hcard : (insert v S').card = k i := by
      rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_map, hS.card_eq]
      have hki := hk i
      omega
    refine hfree i (insert v S') ⟨?_, hcard⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, S', Finset.mem_map, Subtype.exists,
      mem_neighborSet] at ha hb
    rcases ha with rfl | ⟨x, hx, hxS, rfl⟩
    · rcases hb with rfl | ⟨y, hy, _, rfl⟩
      · exact (hab rfl).elim
      · exact hy
    · rcases hb with rfl | ⟨y, hy, hyS, rfl⟩
      · exact hx.symm
      · have hxy : (⟨x, hx⟩ : (C.labelGraph i).neighborSet v) ≠ ⟨y, hy⟩ := fun h ↦
          hab (congrArg Subtype.val h)
        exact (labelGraph_pullback_adj C emb i _ _).mp (hS.isClique hxS hyS hxy)
  · rw [Function.update_of_ne hi]
    intro S hS
    let S' : Finset V := S.map emb
    refine hfree i S' ⟨?_, by rw [Finset.card_map, hS.card_eq]⟩
    intro a ha b hb hab
    simp only [Finset.mem_coe, S', Finset.mem_map, Subtype.exists, mem_neighborSet] at ha hb
    rcases ha with ⟨x, hx, hxS, rfl⟩
    rcases hb with ⟨y, hy, hyS, rfl⟩
    have hxy : (⟨x, hx⟩ : (C.labelGraph i₀).neighborSet v) ≠ ⟨y, hy⟩ := fun h ↦
      hab (congrArg Subtype.val h)
    exact (labelGraph_pullback_adj C emb i _ _).mp (hS.isClique hxS hyS hxy)

/-- The color-class degrees at any vertex `v` of a `κ`-edge-labeling of `K_V` sum to
`Fintype.card V - 1`. -/
theorem sum_degree_labelGraph {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] (C : TopEdgeLabeling V κ) (v : V) :
    ∑ i : κ, (C.labelGraph i).degree v = Fintype.card V - 1 := by
  have huniv :
      (Finset.univ : Finset κ).biUnion (fun i ↦ (C.labelGraph i).neighborFinset v) =
        Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, mem_neighborFinset, true_and,
      Finset.mem_erase, TopEdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨i, hvu, _⟩
      exact ⟨hvu.symm, trivial⟩
    · rintro ⟨huv, _⟩
      exact ⟨C.get v u huv.symm, huv.symm, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset κ))
      (fun i ↦ (C.labelGraph i).neighborFinset v) := by
    intro i _ j _ hij
    exact disjoint_neighborFinset_of_disjoint (C.labelGraph i) (C.labelGraph j) v
      (EdgeLabeling.pairwise_disjoint_labelGraph hij)
  calc
    ∑ i : κ, (C.labelGraph i).degree v
        = ∑ i : κ, ((C.labelGraph i).neighborFinset v).card := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [card_neighborFinset_eq_degree]
    _ = ((Finset.univ : Finset κ).biUnion (fun i ↦ (C.labelGraph i).neighborFinset v)).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ.erase v).card := by rw [huniv]
    _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- In a `K_{k i}`-free `κ`-edge-labeling `C` of `K_V`, the degree of any vertex `v` in color
`i₀` is at most `multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1`. -/
theorem degree_labelGraph_le {V κ : Type*} [Fintype V] [DecidableEq V]
    [Finite κ] [DecidableEq κ] {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i)
    (C : TopEdgeLabeling V κ) (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i))
    (v : V) (i₀ : κ) :
    (C.labelGraph i₀).degree v ≤
      multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1 := by
  have hlt := lt_multicolorCliqueRamsey_of_cliqueFree
    (C.pullback (Function.Embedding.subtype
      (fun x : V ↦ x ∈ (C.labelGraph i₀).neighborSet v)))
    (cliqueFree_pullback_neighborSet hk C hfree v i₀)
  rw [card_neighborSet_eq_degree] at hlt
  omega

/-- If `Fintype.card V = ramseySumBound k - 1` and `C` avoids `K_{k i}` in every color `i`,
then `C.labelGraph i₀` is regular of degree
`multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1`. -/
theorem degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hV : Fintype.card V = ramseySumBound k - 1)
    (C : TopEdgeLabeling V κ) (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i))
    (v : V) (i₀ : κ) :
    (C.labelGraph i₀).degree v =
      multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1 := by
  have hr_pos : ∀ i : κ,
      1 ≤ multicolorCliqueRamsey (Function.update k i (k i - 1)) := fun i ↦ by
    apply one_le_multicolorCliqueRamsey
    intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; have := hk j; omega
    · simp only [Function.update_of_ne hji]; have := hk j; omega
  have hdeg_le : ∀ i : κ,
      (C.labelGraph i).degree v ≤
        multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1 :=
    fun i ↦ degree_labelGraph_le hk C hfree v i
  have hsum_deg : ∑ i : κ, (C.labelGraph i).degree v = ramseySumBound k - 2 := by
    rw [sum_degree_labelGraph, hV]
    omega
  have hsum_r :
      ∑ i : κ, (multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1) + Fintype.card κ =
        ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) := by
    calc
      ∑ i : κ, (multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1) + Fintype.card κ
          = ∑ i : κ, (multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1) +
              ∑ _i : κ, 1 := by simp
      _ = ∑ i : κ, (multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1 + 1) :=
          Finset.sum_add_distrib.symm
      _ = ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by have := hr_pos i; omega
  have hP := ramseySumBound_add_card_eq hk
  have hP2 := two_le_ramseySumBound hk
  have hsum_eq : ∑ i : κ, (C.labelGraph i).degree v =
      ∑ i : κ, (multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1) := by
    omega
  have h_erase_le : ∑ i ∈ Finset.univ.erase i₀, (C.labelGraph i).degree v ≤
      ∑ i ∈ Finset.univ.erase i₀,
        (multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1) :=
    Finset.sum_le_sum fun i _ ↦ hdeg_le i
  have hsplit_deg := (Finset.add_sum_erase Finset.univ
    (fun i ↦ (C.labelGraph i).degree v) (Finset.mem_univ i₀)).symm
  have hsplit_r := (Finset.add_sum_erase Finset.univ
    (fun i ↦ multicolorCliqueRamsey (Function.update k i (k i - 1)) - 1)
    (Finset.mem_univ i₀)).symm
  have hi₀_le := hdeg_le i₀
  omega

/-- On `Fin n` with `n = ramseySumBound k - 1`, every `K_{k i}`-free `κ`-edge-labeling `C` has
color-`i₀` degree `multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1` at every
vertex. -/
theorem degree_labelGraph_eq_of_eq_ramseySumBound_sub_one
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i)
    {n : ℕ} (hn : n = ramseySumBound k - 1) (C : TopEdgeLabeling (Fin n) κ)
    (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i)) (v : Fin n) (i₀ : κ) :
    (C.labelGraph i₀).degree v =
      multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1 :=
  degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one hk
    (by rw [Fintype.card_fin, hn]) C hfree v i₀

/-- Twice the number of color-`i₀` edges in a `K_{k i}`-free `κ`-edge-labeling on
`ramseySumBound k - 1` vertices equals
`(ramseySumBound k - 1) * (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1)`. -/
theorem two_mul_card_edgeFinset_labelGraph_eq_of_card_eq
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hV : Fintype.card V = ramseySumBound k - 1)
    (C : TopEdgeLabeling V κ) (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i)) (i₀ : κ) :
    2 * (C.labelGraph i₀).edgeFinset.card =
      (ramseySumBound k - 1) *
        (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1) := by
  have hhand := (C.labelGraph i₀).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (C.labelGraph i₀).degree v =
      multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1 :=
    fun v ↦ degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one hk hV C hfree v i₀
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at hhand
  exact hhand.symm

/-- Twice the number of color-`i₀` edges on `Fin n` when `n = ramseySumBound k - 1`. -/
theorem two_mul_card_edgeFinset_labelGraph_eq
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i)
    {n : ℕ} (hn : n = ramseySumBound k - 1) (C : TopEdgeLabeling (Fin n) κ)
    (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i)) (i₀ : κ) :
    2 * (C.labelGraph i₀).edgeFinset.card =
      (ramseySumBound k - 1) *
        (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1) :=
  two_mul_card_edgeFinset_labelGraph_eq_of_card_eq hk
    (by rw [Fintype.card_fin, hn]) C hfree i₀

/-- Exact edge-count formula for color `i₀` in a `K_{k i}`-free `κ`-edge-labeling on
`ramseySumBound k - 1` vertices. -/
theorem card_edgeFinset_labelGraph_eq_div_two_of_card_eq
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hV : Fintype.card V = ramseySumBound k - 1)
    (C : TopEdgeLabeling V κ) (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i)) (i₀ : κ) :
    (C.labelGraph i₀).edgeFinset.card =
      ((ramseySumBound k - 1) *
        (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1)) / 2 := by
  have h := two_mul_card_edgeFinset_labelGraph_eq_of_card_eq hk hV C hfree i₀
  omega

/-- Exact edge-count formula for color `i₀` on `Fin n` when `n = ramseySumBound k - 1`. -/
theorem card_edgeFinset_labelGraph_eq_div_two
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i)
    {n : ℕ} (hn : n = ramseySumBound k - 1) (C : TopEdgeLabeling (Fin n) κ)
    (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i)) (i₀ : κ) :
    (C.labelGraph i₀).edgeFinset.card =
      ((ramseySumBound k - 1) *
        (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1)) / 2 :=
  card_edgeFinset_labelGraph_eq_div_two_of_card_eq hk
    (by rw [Fintype.card_fin, hn]) C hfree i₀

end NeighborhoodAndRegularity

/-! ### 4. Greenwood–Gleason Upper Bound and Parity Refinement -/

section SumAndParityBounds

/-- For every finite color palette `κ` and target clique sizes `k : κ → ℕ` with `2 ≤ k i` for
all `i`, `multicolorCliqueRamsey k ≤ ramseySumBound k`. -/
theorem multicolorCliqueRamsey_le_ramseySumBound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) :
    multicolorCliqueRamsey k ≤ ramseySumBound k := by
  rcases isEmpty_or_nonempty κ with hempty | hne
  · rw [multicolorCliqueRamsey_isEmpty]
    exact two_le_ramseySumBound hk
  · have h1 := multicolorCliqueRamsey_add_card_le hk
    have h2 := ramseySumBound_add_card_eq hk
    omega

/-- If `ramseySumBound k` is even and some decremented summand
`multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1))` is also even, then
`multicolorCliqueRamsey k ≤ ramseySumBound k - 1`. -/
theorem multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_even
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i)
    (heven_P : Even (ramseySumBound k))
    (heven_R : ∃ i₀ : κ, Even (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)))) :
    multicolorCliqueRamsey k ≤ ramseySumBound k - 1 := by
  obtain ⟨i₀, ⟨b, hb⟩⟩ := heven_R
  obtain ⟨a, ha⟩ := heven_P
  have hP2 := two_le_ramseySumBound hk
  have hR_pos : 1 ≤ multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) := by
    apply one_le_multicolorCliqueRamsey
    intro j
    by_cases hji : j = i₀
    · subst hji; simp only [Function.update_self]; have := hk j; omega
    · simp only [Function.update_of_ne hji]; have := hk j; omega
  by_contra hnot
  have hlt : ramseySumBound k - 1 < multicolorCliqueRamsey k := by omega
  rw [lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff] at hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := hlt
  have hfree : ∀ i : κ, (C.labelGraph i).CliqueFree (k i) := fun i ↦ by
    by_contra hnot_free
    rw [not_cliqueFree_iff_top_isContained] at hnot_free
    obtain ⟨f⟩ := hnot_free
    exact (hC i).false f
  have htwo := two_mul_card_edgeFinset_labelGraph_eq hk rfl C hfree i₀
  have hodd_P : Odd (ramseySumBound k - 1) := ⟨a - 1, by omega⟩
  have hodd_R : Odd (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1) :=
    ⟨b - 1, by omega⟩
  have hodd_prod : Odd
      ((ramseySumBound k - 1) *
        (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) - 1)) :=
    hodd_P.mul hodd_R
  rw [← htwo] at hodd_prod
  exact Nat.not_odd_iff_even.mpr (even_two_mul _) hodd_prod

/-- Strict-inequality form of the even-parity refinement: if `ramseySumBound k` is even and
some decremented summand `multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1))` is even,
then `multicolorCliqueRamsey k < ramseySumBound k`. -/
theorem multicolorCliqueRamsey_lt_ramseySumBound_of_even
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i)
    (heven_P : Even (ramseySumBound k))
    (heven_R : ∃ i₀ : κ, Even (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)))) :
    multicolorCliqueRamsey k < ramseySumBound k := by
  have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_even hk heven_P heven_R
  have hP2 := two_le_ramseySumBound hk
  omega

end SumAndParityBounds

end Papers.arxiv_2603_10851
