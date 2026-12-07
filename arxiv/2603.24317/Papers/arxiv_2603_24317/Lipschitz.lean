module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aris Filos-Ratsikas, Yiannis
   Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis, "Efficient Equilibrium
   Computation in Symmetric First-Price Auctions", arXiv:2603.24317,
   https://arxiv.org/abs/2603.24317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2603_24317.Defs

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Lipschitz Continuity Lemmas and Sharp Root-Inversion Bound

This module formalizes Appendix A (`app:simple-lemma`, Lemmas A.1–A.5) of Filos-Ratsikas,
Giannakopoulos, Hollender, and Kokkalis (`arXiv:2603.24317`):

* **Lemma A.1 (`lem:lipschitz-composition`)**: `lipschitzOnWith_comp_fin` — composition of
  `ℓ_∞`-Lipschitz maps between finite-dimensional Euclidean boxes `(Fin d → ℝ)`.
* **Lemma A.2 (`lem:lipschitz-operations`, (1)–(5))**: `lipschitzOnWith_linear_comb`,
  `lipschitzOnWith_mul_real`, `lipschitzOnWith_pow_real`, `lipschitzOnWith_min_real`,
  `lipschitzOnWith_max_real`, and `lipschitzOnWith_inv_real`.
* **Lemma A.3 (`lem:lipschitz-deltafunc`, (1)–(2))**: `lipschitzOnWith_tieWinPoly` (sharp `(n - 1)`
  and `n`) and `lipschitzOnWith_cdfWinProb` (sharp `(n - 1) * L` and `n * L`).
* **Lemma A.4 (`lem:lipschitz-inverse`)**: `existsUnique_of_stronglyIncreasingOn` and
  `lipschitzOnWith_inv_of_stronglyIncreasingOn` (`1 / γ`-Lipschitz inverse on `[f(a), f(b)]`).
* **Lemma A.5 (`lem:lipschitz-invert-algo`)**:
  - Well-definedness and uniqueness of `invertAlgoFun` on `invertAlgoDomain`
    (`existsUnique_invertAlgo`).
  - **Source discrepancy counterexample** (`not_lipschitzOnWith_invertAlgoFun_literal`) +
    non-vacuity witness (`invertAlgo_counterexample_witness`): for `n = 2`, `F = id` (`L = 1`,
    `ε = 1`), `b_i = 0`, `b_{i+1} = 99 / 100`, the literal constant
    `L * ε ^ (-4 * n) * (b_{i+1} - b_i) ^ (-2 * n) = (100 / 99) ^ 4 < 2` fails because `g(1, y) =
    2y - 1` has slope `2`.
  - **Sharp repaired bound** (`lipschitzOnWith_invertAlgoFun_sharp`,
    `lipschitzOnWith_invertAlgoFun`): `g` is Lipschitz with constant
    `n * (n + 1) * L * ε ^ (-(n - 1 : ℤ)) * (b_{i+1} - b_i) ^ (-(n - 1 : ℤ))` (and hence
    `2 * n ^ 2 * L * ε ^ (-(4 * n : ℤ)) * (b_{i+1} - b_i) ^ (-(2 * n : ℤ))`), which suffices to
    establish downstream Lemma 4.5 (`lem:cdfpa-algo-lipschitz`) with its exact paper constant.
-/

public section

open PaperLib PaperLib.FirstPriceAuction Set
open scoped NNReal

namespace Papers.arxiv_2603_24317

/-! ### 1. Lemma A.1 (`lem:lipschitz-composition`) and Lemma A.2 (`lem:lipschitz-operations`) -/

/-- **Lemma A.1 (`lem:lipschitz-composition`)**: Composition of `L₂`-Lipschitz `f : (Fin d → ℝ) →
(Fin k → ℝ)` on `D₂` and `L₁`-Lipschitz `g : (Fin k → ℝ) → (Fin m → ℝ)` on `D₁` (with
`MapsTo f D₂ D₁`) is `(L₁ * L₂)`-Lipschitz on `D₂` with respect to the `ℓ_∞` norm. -/
theorem lipschitzOnWith_comp_fin {d k m : ℕ} {D₂ : Set (Fin d → ℝ)} {D₁ : Set (Fin k → ℝ)}
    {f : (Fin d → ℝ) → (Fin k → ℝ)} {g : (Fin k → ℝ) → (Fin m → ℝ)} {L₁ L₂ : ℝ≥0}
    (hg : LipschitzOnWith L₁ g D₁) (hf : LipschitzOnWith L₂ f D₂) (hmaps : MapsTo f D₂ D₁) :
    LipschitzOnWith (L₁ * L₂) (g ∘ f) D₂ :=
  hg.comp hf hmaps

/-- **Lemma A.2(1) (`lem:lipschitz-operations`, linear combination)**: For `c₁, c₂ : ℝ`,
`c₁ f₁ + c₂ f₂` is `(|c₁| L₁ + |c₂| L₂)`-Lipschitz on `D`. -/
theorem lipschitzOnWith_linear_comb {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f₁ f₂ : X → ℝ} {L₁ L₂ : ℝ≥0} (hf₁ : LipschitzOnWith L₁ f₁ D)
    (hf₂ : LipschitzOnWith L₂ f₂ D) (c₁ c₂ : ℝ) :
    LipschitzOnWith (‖c₁‖₊ * L₁ + ‖c₂‖₊ * L₂) (fun x ↦ c₁ * f₁ x + c₂ * f₂ x) D := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf₁ hf₂ ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm,
    Real.norm_eq_abs] at hf₁ hf₂ ⊢
  have htri : |(c₁ * f₁ x + c₂ * f₂ x) - (c₁ * f₁ y + c₂ * f₂ y)| ≤
      |c₁| * |f₁ x - f₁ y| + |c₂| * |f₂ x - f₂ y| := by
    calc |(c₁ * f₁ x + c₂ * f₂ x) - (c₁ * f₁ y + c₂ * f₂ y)|
        = |c₁ * (f₁ x - f₁ y) + c₂ * (f₂ x - f₂ y)| := by ring_nf
      _ ≤ |c₁ * (f₁ x - f₁ y)| + |c₂ * (f₂ x - f₂ y)| := abs_add_le _ _
      _ = |c₁| * |f₁ x - f₁ y| + |c₂| * |f₂ x - f₂ y| := by rw [abs_mul, abs_mul]
  calc |(c₁ * f₁ x + c₂ * f₂ x) - (c₁ * f₁ y + c₂ * f₂ y)|
      ≤ |c₁| * ((L₁ : ℝ) * dist x y) + |c₂| * ((L₂ : ℝ) * dist x y) :=
        htri.trans (add_le_add (mul_le_mul_of_nonneg_left (hf₁ x hx y hy) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hf₂ x hx y hy) (abs_nonneg _)))
    _ = (|c₁| * (L₁ : ℝ) + |c₂| * (L₂ : ℝ)) * dist x y := by ring

/-- **Lemma A.2(2) (`lem:lipschitz-operations`, product)**: If `|f₁| ≤ M₁` and `|f₂| ≤ M₂` on `D`,
then `f₁ * f₂` is `(M₁ L₂ + M₂ L₁)`-Lipschitz on `D`. -/
theorem lipschitzOnWith_mul_real {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f₁ f₂ : X → ℝ} {L₁ L₂ M₁ M₂ : ℝ≥0}
    (hf₁ : LipschitzOnWith L₁ f₁ D) (hf₂ : LipschitzOnWith L₂ f₂ D)
    (hM₁ : ∀ x ∈ D, |f₁ x| ≤ M₁) (hM₂ : ∀ x ∈ D, |f₂ x| ≤ M₂) :
    LipschitzOnWith (M₁ * L₂ + M₂ * L₁) (fun x ↦ f₁ x * f₂ x) D := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf₁ hf₂ ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul] at hf₁ hf₂ ⊢
  calc |f₁ x * f₂ x - f₁ y * f₂ y|
      = |f₁ x * (f₂ x - f₂ y) + f₂ y * (f₁ x - f₁ y)| := by ring_nf
    _ ≤ |f₁ x * (f₂ x - f₂ y)| + |f₂ y * (f₁ x - f₁ y)| := abs_add_le _ _
    _ = |f₁ x| * |f₂ x - f₂ y| + |f₂ y| * |f₁ x - f₁ y| := by rw [abs_mul, abs_mul]
    _ ≤ (M₁ : ℝ) * ((L₂ : ℝ) * dist x y) + (M₂ : ℝ) * ((L₁ : ℝ) * dist x y) :=
        add_le_add (mul_le_mul (hM₁ x hx) (hf₂ x hx y hy) (abs_nonneg _) M₁.coe_nonneg)
          (mul_le_mul (hM₂ y hy) (hf₁ x hx y hy) (abs_nonneg _) M₂.coe_nonneg)
    _ = ((M₁ : ℝ) * (L₂ : ℝ) + (M₂ : ℝ) * (L₁ : ℝ)) * dist x y := by ring

/-- **Lemma A.2(3) (`lem:lipschitz-operations`, power)**: For `k ≥ 1` and `|f₁| ≤ M₁` on `D`,
`f₁ ^ k` is `(k * M₁ ^ (k - 1) * L₁)`-Lipschitz on `D`. -/
theorem lipschitzOnWith_pow_real {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f₁ : X → ℝ} {L₁ M₁ : ℝ≥0} (hf₁ : LipschitzOnWith L₁ f₁ D)
    (hM₁ : ∀ x ∈ D, |f₁ x| ≤ M₁) {k : ℕ} (hk : 1 ≤ k) :
    LipschitzOnWith ((k : ℝ≥0) * M₁ ^ (k - 1) * L₁) (fun x ↦ f₁ x ^ k) D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  induction m with
  | zero =>
    simpa using hf₁
  | succ m ih =>
    have hpow_bd : ∀ x ∈ D, |f₁ x ^ (m + 1)| ≤ (M₁ ^ (m + 1) : ℝ≥0) := fun x hx ↦ by
      rw [abs_pow, NNReal.coe_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM₁ x hx) _
    have hstep := lipschitzOnWith_mul_real (ih (by omega)) hf₁ hpow_bd hM₁
    have hfun : (fun x ↦ f₁ x ^ (m + 1 + 1)) = fun x ↦ f₁ x ^ (m + 1) * f₁ x :=
      funext fun x ↦ pow_succ (f₁ x) (m + 1)
    have hconst : M₁ ^ (m + 1) * L₁ + M₁ * (((m + 1 : ℕ) : ℝ≥0) * M₁ ^ m * L₁) =
        ((m + 1 + 1 : ℕ) : ℝ≥0) * M₁ ^ (m + 1) * L₁ := by
      ext
      push_cast
      ring
    rw [Nat.add_sub_cancel, hfun, ← hconst]
    exact hstep

/-- **Lemma A.2(4a) (`lem:lipschitz-operations`, minimum)**: `min f₁ f₂` is `max L₁ L₂`-Lipschitz
on `D`. -/
theorem lipschitzOnWith_min_real {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f₁ f₂ : X → ℝ} {L₁ L₂ : ℝ≥0} (hf₁ : LipschitzOnWith L₁ f₁ D)
    (hf₂ : LipschitzOnWith L₂ f₂ D) :
    LipschitzOnWith (max L₁ L₂) (fun x ↦ min (f₁ x) (f₂ x)) D := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf₁ hf₂ ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_max] at hf₁ hf₂ ⊢
  have hmin : |min (f₁ x) (f₂ x) - min (f₁ y) (f₂ y)| ≤
      max |f₁ x - f₁ y| |f₂ x - f₂ y| := by
    rw [abs_le]
    constructor
    · by_cases h : f₁ y ≤ f₂ y
      · rw [min_eq_left h]
        have h1 : -(max |f₁ x - f₁ y| |f₂ x - f₂ y|) ≤ f₁ x - f₁ y :=
          neg_le_of_abs_le (le_max_left _ _)
        have h2 : -(max |f₁ x - f₁ y| |f₂ x - f₂ y|) ≤ f₂ x - f₂ y :=
          neg_le_of_abs_le (le_max_right _ _)
        by_cases hx12 : f₁ x ≤ f₂ x
        · rw [min_eq_left hx12]; linarith
        · rw [min_eq_right (le_of_not_ge hx12)]; linarith
      · rw [min_eq_right (le_of_not_ge h)]
        have h1 : -(max |f₁ x - f₁ y| |f₂ x - f₂ y|) ≤ f₁ x - f₁ y :=
          neg_le_of_abs_le (le_max_left _ _)
        have h2 : -(max |f₁ x - f₁ y| |f₂ x - f₂ y|) ≤ f₂ x - f₂ y :=
          neg_le_of_abs_le (le_max_right _ _)
        by_cases hx12 : f₁ x ≤ f₂ x
        · rw [min_eq_left hx12]; linarith
        · rw [min_eq_right (le_of_not_ge hx12)]; linarith
    · have h1 : f₁ x - f₁ y ≤ max |f₁ x - f₁ y| |f₂ x - f₂ y| :=
        (le_abs_self _).trans (le_max_left _ _)
      have h2 : f₂ x - f₂ y ≤ max |f₁ x - f₁ y| |f₂ x - f₂ y| :=
        (le_abs_self _).trans (le_max_right _ _)
      by_cases hy12 : f₁ y ≤ f₂ y
      · rw [min_eq_left hy12]
        linarith [min_le_left (f₁ x) (f₂ x)]
      · rw [min_eq_right (le_of_not_ge hy12)]
        linarith [min_le_right (f₁ x) (f₂ x)]
  refine hmin.trans (max_le ?_ ?_)
  · exact (hf₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · exact (hf₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- **Lemma A.2(4b) (`lem:lipschitz-operations`, maximum)**: `max f₁ f₂` is `max L₁ L₂`-Lipschitz
on `D`. -/
theorem lipschitzOnWith_max_real {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f₁ f₂ : X → ℝ} {L₁ L₂ : ℝ≥0} (hf₁ : LipschitzOnWith L₁ f₁ D)
    (hf₂ : LipschitzOnWith L₂ f₂ D) :
    LipschitzOnWith (max L₁ L₂) (fun x ↦ max (f₁ x) (f₂ x)) D := by
  have hneg1 : LipschitzOnWith L₁ (fun x ↦ -f₁ x) D := by
    simpa using lipschitzOnWith_linear_comb hf₁ hf₁ (-1) 0
  have hneg2 : LipschitzOnWith L₂ (fun x ↦ -f₂ x) D := by
    simpa using lipschitzOnWith_linear_comb hf₂ hf₂ (-1) 0
  have hmin := lipschitzOnWith_min_real hneg1 hneg2
  rw [lipschitzOnWith_iff_dist_le_mul] at hmin ⊢
  intro x hx y hy
  have h := hmin x hx y hy
  have heq : ∀ z, -min (-f₁ z) (-f₂ z) = max (f₁ z) (f₂ z) := fun z ↦ by
    rw [min_neg_neg, neg_neg]
  rw [Real.dist_eq] at h ⊢
  have habs : |min (-f₁ x) (-f₂ x) - min (-f₁ y) (-f₂ y)| =
      |max (f₁ x) (f₂ x) - max (f₁ y) (f₂ y)| := by
    rw [← heq x, ← heq y]
    exact (abs_neg _).symm.trans (by ring_nf)
  rwa [← habs]

/-- **Lemma A.2(5) (`lem:lipschitz-operations`, reciprocal)**: If `0 < ε` and `∀ x ∈ D, ε ≤ |f₁ x|`,
then `1 / f₁` is `(L₁ / ε ^ 2)`-Lipschitz on `D`. -/
theorem lipschitzOnWith_inv_real {X : Type*} [PseudoMetricSpace X] {D : Set X}
    {f₁ : X → ℝ} {L₁ ε : ℝ≥0} (hε : 0 < ε) (hf₁ : LipschitzOnWith L₁ f₁ D)
    (hbd : ∀ x ∈ D, (ε : ℝ) ≤ |f₁ x|) :
    LipschitzOnWith (L₁ / ε ^ 2) (fun x ↦ 1 / f₁ x) D := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf₁ ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_pow] at hf₁ ⊢
  have hε_pos : (0 : ℝ) < ε := hε
  have hx0 : f₁ x ≠ 0 := fun h ↦ by linarith [hbd x hx, abs_eq_zero.mpr h]
  have hy0 : f₁ y ≠ 0 := fun h ↦ by linarith [hbd y hy, abs_eq_zero.mpr h]
  have hprod_ge : (ε : ℝ) ^ 2 ≤ |f₁ x| * |f₁ y| := by
    rw [sq]
    exact mul_le_mul (hbd x hx) (hbd y hy) hε_pos.le (abs_nonneg _)
  calc |1 / f₁ x - 1 / f₁ y|
      = |f₁ y - f₁ x| / (|f₁ x| * |f₁ y|) := by
        rw [div_sub_div 1 1 hx0 hy0, one_mul, mul_one, abs_div, abs_mul]
    _ = |f₁ x - f₁ y| / (|f₁ x| * |f₁ y|) := by rw [abs_sub_comm]
    _ ≤ ((L₁ : ℝ) * dist x y) / (ε : ℝ) ^ 2 :=
        div_le_div₀ (mul_nonneg L₁.coe_nonneg dist_nonneg) (hf₁ x hx y hy)
          (sq_pos_of_pos hε_pos) hprod_ge
    _ = (L₁ : ℝ) / (ε : ℝ) ^ 2 * dist x y := div_mul_eq_mul_div _ _ _ |>.symm

/-! ### 2. Lemma A.3 (`lem:lipschitz-deltafunc`) -/

/-- **Lemma A.3(1), sharp form (`lem:lipschitz-deltafunc`)**: `tieWinPoly n` is `(n - 1)`-Lipschitz
(and hence `n`-Lipschitz) on `[0, 1] × [0, 1]` with respect to the `ℓ_∞` product metric. -/
theorem lipschitzOnWith_tieWinPoly_sharp (n : ℕ) :
    LipschitzOnWith (n - 1 : ℝ≥0) (fun p : ℝ × ℝ ↦ tieWinPoly n p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Real.dist_eq, tieWinPoly_zero, tieWinPoly_zero]
    simp
  · rw [Real.dist_eq, sub_tieWinPoly_eq_div_sum hn]
    have hterm : ∀ j ∈ Finset.range n,
        |x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j)| ≤
          ((n - 1 : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂) := by
      intro j hj
      have hlt := Finset.mem_range.mp hj
      have hx_pow : |x₁ ^ j - x₂ ^ j| ≤ (j : ℝ) * |x₁ - x₂| := by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp
        · have hlip := lipschitzOnWith_pow_real (D := Icc (0 : ℝ) 1) (L₁ := 1) (M₁ := 1)
            (LipschitzWith.id.lipschitzOnWith)
            (fun z hz ↦ by dsimp; rw [abs_of_nonneg hz.1]; exact hz.2) hj_pos
          have h := lipschitzOnWith_iff_dist_le_mul.mp hlip x₁ hx₁ x₂ hx₂
          simpa only [Real.dist_eq, id_eq, one_pow, mul_one, NNReal.coe_natCast] using h
      have hy_pow : |y₁ ^ (n - 1 - j) - y₂ ^ (n - 1 - j)| ≤ ((n - 1 - j : ℕ) : ℝ) * |y₁ - y₂| := by
        rcases Nat.eq_zero_or_pos (n - 1 - j) with h0 | hk_pos
        · simp [h0]
        · have hlip := lipschitzOnWith_pow_real (D := Icc (0 : ℝ) 1) (L₁ := 1) (M₁ := 1)
            (LipschitzWith.id.lipschitzOnWith)
            (fun z hz ↦ by dsimp; rw [abs_of_nonneg hz.1]; exact hz.2) hk_pos
          have h := lipschitzOnWith_iff_dist_le_mul.mp hlip y₁ hy₁ y₂ hy₂
          simpa only [Real.dist_eq, id_eq, one_pow, mul_one, NNReal.coe_natCast] using h
      have hx₁_le : |x₁ ^ j| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hx₁.1 _)]
        exact pow_le_one₀ hx₁.1 hx₁.2
      have hy₂_le : |y₂ ^ (n - 1 - j)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hy₂.1 _)]
        exact pow_le_one₀ hy₂.1 hy₂.2
      have hdx : |x₁ - x₂| ≤ dist (x₁, y₁) (x₂, y₂) := le_max_left _ _
      have hdy : |y₁ - y₂| ≤ dist (x₁, y₁) (x₂, y₂) := le_max_right _ _
      have hsum_nat : (j : ℝ) + ((n - 1 - j : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (by omega : j ≤ n - 1))
      calc |x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j)|
          = |x₁ ^ j * (y₁ ^ (n - 1 - j) - y₂ ^ (n - 1 - j)) +
              y₂ ^ (n - 1 - j) * (x₁ ^ j - x₂ ^ j)| := by ring_nf
        _ ≤ |x₁ ^ j| * |y₁ ^ (n - 1 - j) - y₂ ^ (n - 1 - j)| +
              |y₂ ^ (n - 1 - j)| * |x₁ ^ j - x₂ ^ j| := by
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * (((n - 1 - j : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂)) +
              1 * ((j : ℝ) * dist (x₁, y₁) (x₂, y₂)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hx₁_le
                (hy_pow.trans (mul_le_mul_of_nonneg_left hdy (Nat.cast_nonneg _)))
                (abs_nonneg _) zero_le_one
            · exact mul_le_mul hy₂_le
                (hx_pow.trans (mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg _)))
                (abs_nonneg _) zero_le_one
        _ = ((n - 1 : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂) := by
            rw [one_mul, one_mul, ← add_mul, add_comm, hsum_nat]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcast : ((n - 1 : ℝ≥0) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_one, ← NNReal.coe_natCast]
      rcases n with _ | m
      · omega
      · simp
    rw [hcast]
    calc |(1 / (n : ℝ)) *
            ∑ j ∈ Finset.range n, (x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j))|
        = (1 / (n : ℝ)) *
            |∑ j ∈ Finset.range n, (x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j))| := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
      _ ≤ (1 / (n : ℝ)) *
            ∑ j ∈ Finset.range n, |x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) *
            ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ j ∈ Finset.range n, |x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j)|)
              ≤ ∑ _ ∈ Finset.range n, ((n - 1 : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂) :=
                Finset.sum_le_sum hterm
            _ = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂)) := by
                simp [nsmul_eq_mul]
      _ = ((n - 1 : ℕ) : ℝ) * dist (x₁, y₁) (x₂, y₂) := by
          field_simp [hn_pos.ne']

/-- **Lemma A.3(1) (`lem:lipschitz-deltafunc`)**: `tieWinPoly n` is `n`-Lipschitz on
`[0, 1] × [0, 1]`. -/
theorem lipschitzOnWith_tieWinPoly (n : ℕ) :
    LipschitzOnWith (n : ℝ≥0) (fun p : ℝ × ℝ ↦ tieWinPoly n p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (lipschitzOnWith_tieWinPoly_sharp n).weaken tsub_le_self

/-- **Lemma A.3(2), sharp form (`lem:lipschitz-deltafunc`)**: For any `L`-Lipschitz `F : ℝ → ℝ`
mapping `[0, 1]` into `[0, 1]`, `cdfWinProb n F` is `((n -
  1) * L)`-Lipschitz on `[0, 1] × [0, 1]`. -/
theorem lipschitzOnWith_cdfWinProb_sharp (n : ℕ) {F : ℝ → ℝ} {L : ℝ≥0}
    (hF_Icc : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Icc (0 : ℝ) 1)
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1)) :
    LipschitzOnWith ((n - 1 : ℝ≥0) * L) (fun p : ℝ × ℝ ↦ cdfWinProb n F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hF_lip ⊢
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
  have htie := lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_tieWinPoly_sharp n)
    (F x₁, F y₁) ⟨hF_Icc x₁ hx₁, hF_Icc y₁ hy₁⟩
    (F x₂, F y₂) ⟨hF_Icc x₂ hx₂, hF_Icc y₂ hy₂⟩
  have hdf : dist (F x₁, F y₁) (F x₂, F y₂) ≤ (L : ℝ) * dist (x₁, y₁) (x₂, y₂) :=
    max_le
      ((hF_lip x₁ hx₁ x₂ hx₂).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg))
      ((hF_lip y₁ hy₁ y₂ hy₂).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) L.coe_nonneg))
  rw [Real.dist_eq, cdfWinProb_eq_tieWinPoly_of_eq rfl rfl,
    cdfWinProb_eq_tieWinPoly_of_eq rfl rfl, ← Real.dist_eq]
  exact (htie.trans (mul_le_mul_of_nonneg_left hdf (NNReal.coe_nonneg _))).trans_eq
    (by push_cast; ring)

/-- **Lemma A.3(2) (`lem:lipschitz-deltafunc`)**: `cdfWinProb n F` is `(n * L)`-Lipschitz on
`[0, 1] × [0, 1]`. -/
theorem lipschitzOnWith_cdfWinProb (n : ℕ) {F : ℝ → ℝ} {L : ℝ≥0}
    (hF_Icc : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Icc (0 : ℝ) 1)
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1)) :
    LipschitzOnWith ((n : ℝ≥0) * L) (fun p : ℝ × ℝ ↦ cdfWinProb n F p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (lipschitzOnWith_cdfWinProb_sharp n hF_Icc hF_lip).weaken
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le)

/-! ### 3. Lemma A.4 (`lem:lipschitz-inverse`) -/

/-- **Lemma A.4, existence and uniqueness (`lem:lipschitz-inverse`)**: A continuous, `γ`-strongly
increasing (`0 < γ`) function `f` on `[a, b]` (`a ≤ b`) attains every value `y ∈ [f a, f b]` at a
unique point `x ∈ [a, b]`. -/
theorem existsUnique_of_stronglyIncreasingOn {a b γ : ℝ} (hab : a ≤ b) (hγ : 0 < γ)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b))
    (hstrong : IsStronglyIncreasingOn γ (Icc a b) f) {y : ℝ}
    (hy : y ∈ Icc (f a) (f b)) :
    ∃! x : ℝ, x ∈ Icc a b ∧ f x = y := by
  have hy_mem : y ∈ f '' Icc a b := intermediate_value_Icc hab hcont hy
  obtain ⟨x, hx_mem, hfx⟩ := hy_mem
  refine ⟨x, ⟨hx_mem, hfx⟩, fun x' ⟨hx'_mem, hfx'⟩ ↦ ?_⟩
  rcases lt_trichotomy x' x with hlt | rfl | hgt
  · have h := hstrong x' hx'_mem x hx_mem hlt.le
    have hpos : 0 < γ * (x - x') := mul_pos hγ (sub_pos.mpr hlt)
    linarith
  · rfl
  · have h := hstrong x hx_mem x' hx'_mem hgt.le
    have hpos : 0 < γ * (x' - x) := mul_pos hγ (sub_pos.mpr hgt)
    linarith

/-- **Lemma A.4 (`lem:lipschitz-inverse`)**: Any inverse `g` of a `γ`-strongly increasing (`0 < γ`)
function `f` on `[a, b]` (`∀ y ∈ [f a, f b], g y ∈ [a, b] ∧ f (g y) = y`) is `(1 / γ)`-Lipschitz on
`[f a, f b]`. -/
theorem lipschitzOnWith_inv_of_stronglyIncreasingOn {a b : ℝ} {γ : ℝ≥0} (hγ : 0 < γ)
    {f g : ℝ → ℝ} (hstrong : IsStronglyIncreasingOn (γ : ℝ) (Icc a b) f)
    (hinv : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) :
    LipschitzOnWith (1 / γ) g (Icc (f a) (f b)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨hg₁, hf₁⟩ := hinv y₁ hy₁
  obtain ⟨hg₂, hf₂⟩ := hinv y₂ hy₂
  have hγ_pos : (0 : ℝ) < γ := hγ
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one]
  rcases le_total (g y₁) (g y₂) with hle | hge
  · have h := hstrong (g y₁) hg₁ (g y₂) hg₂ hle
    rw [hf₁, hf₂] at h
    have hdiff_nonneg : 0 ≤ y₂ - y₁ := by
      linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hle)]
    rw [abs_sub_comm (g y₁), abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm y₁, abs_of_nonneg hdiff_nonneg, one_div_mul_eq_div, le_div_iff₀ hγ_pos]
    linarith
  · have h := hstrong (g y₂) hg₂ (g y₁) hg₁ hge
    rw [hf₁, hf₂] at h
    have hdiff_nonneg : 0 ≤ y₁ - y₂ := by
      linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hge)]
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg hdiff_nonneg,
      one_div_mul_eq_div, le_div_iff₀ hγ_pos]
    linarith

/-! ### 4. Lemma A.5 (`lem:lipschitz-invert-algo`): domain, counterexample, and sharp repair -/

/-- Domain `D = {(x, y) ∈ [b_{i+1}, 1] × [0, 1] | ∃ z ∈ [b_i, x], (x - b_i) Δ_F(z, x) = y}` of
Lemma A.5 (`lem:lipschitz-invert-algo`, `arxiv-FPA.tex:1120`). -/
@[expose]
def invertAlgoDomain (n : ℕ) (F : ℝ → ℝ) (b_lo b_hi : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc b_hi 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    ∃ z ∈ Icc b_lo p.1, (p.1 - b_lo) * cdfWinProb n F z p.1 = p.2}

/-- Strong monotonicity of `z ↦ (x - b_lo) * cdfWinProb n F z x` on `[b_lo, x]` for `n ≥ 2` and
`x ∈ [b_hi, 1]` (`0 ≤ b_lo < b_hi ≤ 1`). -/
theorem stronglyIncreasingOn_cdfWinProb_left {n : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF)
    {ε b_lo b_hi x : ℝ} (hε : 0 < ε) (hblo0 : 0 ≤ b_lo) (hb : b_lo < b_hi)
    (hx : x ∈ Icc b_hi 1) (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F) :
    IsStronglyIncreasingOn ((1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1))
      (Icc b_lo x) (fun z ↦ (x - b_lo) * cdfWinProb n F z x) := by
  intro z₁ hz₁ z₂ hz₂ hz
  have hx_mem01 : x ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans (hb.le.trans hx.1), hx.2⟩
  have hz₁_01 : z₁ ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans hz₁.1, hz₁.2.trans hx.2⟩
  have hz₂_01 : z₂ ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans hz₂.1, hz₂.2.trans hx.2⟩
  have hFx_ge : ε * (b_hi - b_lo) ≤ F x := by
    have h0 := hstrong 0 ⟨le_rfl, zero_le_one⟩ x hx_mem01 hx_mem01.1
    rw [F.zero_eq, zero_add, sub_zero] at h0
    have hgap : b_hi - b_lo ≤ x := by linarith [hx.1]
    exact (mul_le_mul_of_nonneg_left hgap hε.le).trans h0
  have hFz_diff : ε * (z₂ - z₁) ≤ F z₂ - F z₁ := by
    have h := hstrong z₁ hz₁_01 z₂ hz₂_01 hz
    linarith
  have hFz_le : F z₁ ≤ F z₂ := F.mono hz₁_01 hz₂_01 hz
  have hFz₁_nn : 0 ≤ F z₁ := (F.mem_Icc hz₁_01).1
  have hFx_nn : 0 ≤ F x := (F.mem_Icc hx_mem01).1
  -- Lower-bound the sum difference by the `j = 1` term (`1 ∈ Finset.range n` since `2 ≤ n`):
  have h1_mem : (1 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hsum_diff : (F z₂ - F z₁) * (F x) ^ (n - 2) ≤
      (∑ j ∈ Finset.range n, (F z₂) ^ j * (F x) ^ (n - 1 - j)) -
        (∑ j ∈ Finset.range n, (F z₁) ^ j * (F x) ^ (n - 1 - j)) := by
    rw [← Finset.sum_sub_distrib]
    have hnonneg : ∀ j ∈ Finset.range n,
        0 ≤ (F z₂) ^ j * (F x) ^ (n - 1 - j) - (F z₁) ^ j * (F x) ^ (n - 1 - j) := fun j _ ↦
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hFz₁_nn hFz_le j)
        (pow_nonneg hFx_nn _))
    have hsingle := Finset.single_le_sum hnonneg h1_mem
    have hexp : n - 1 - 1 = n - 2 := by omega
    simpa [pow_one, hexp, sub_mul] using hsingle
  have hpow_Fx : (ε * (b_hi - b_lo)) ^ (n - 2) ≤ (F x) ^ (n - 2) :=
    pow_le_pow_left₀ (by positivity) hFx_ge _
  have hterm_ge : ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁) ≤
      (F z₂ - F z₁) * (F x) ^ (n - 2) := by
    calc ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁)
        = (ε * (z₂ - z₁)) * (ε * (b_hi - b_lo)) ^ (n - 2) := by
          rw [mul_pow]
          have : ε * ε ^ (n - 2) = ε ^ (n - 1) := by
            rw [← pow_succ']
            congr 1; omega
          calc ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁)
              = (ε * ε ^ (n - 2)) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁) := by rw [this]
            _ = (ε * (z₂ - z₁)) * (ε ^ (n - 2) * (b_hi - b_lo) ^ (n - 2)) := by ring
      _ ≤ (F z₂ - F z₁) * (F x) ^ (n - 2) :=
          mul_le_mul hFz_diff hpow_Fx (by positivity) (sub_nonneg.mpr hFz_le)
  have hdelta_diff : (1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁)) ≤
      cdfWinProb n F z₂ x - cdfWinProb n F z₁ x := by
    rw [sub_cdfWinProb_eq_div_sum (by omega), Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (hterm_ge.trans hsum_diff) (by positivity)
  have hx_gap : b_hi - b_lo ≤ x - b_lo := sub_le_sub_right hx.1 b_lo
  have hgap_pos : 0 < b_hi - b_lo := sub_pos.mpr hb
  have hmul_gap : (x - b_lo) *
      ((1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁))) ≤
      (x - b_lo) * (cdfWinProb n F z₂ x - cdfWinProb n F z₁ x) :=
    mul_le_mul_of_nonneg_left hdelta_diff (hgap_pos.le.trans hx_gap)
  have hpow_gap : (b_hi - b_lo) * (b_hi - b_lo) ^ (n - 2) = (b_hi - b_lo) ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlhs : (1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1) * (z₂ - z₁) ≤
      (x - b_lo) * ((1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁))) := by
    calc (1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1) * (z₂ - z₁)
        = (b_hi - b_lo) *
            ((1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁))) := by
          rw [← hpow_gap]; ring
      _ ≤ (x - b_lo) *
            ((1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (z₂ - z₁))) :=
          mul_le_mul_of_nonneg_right hx_gap
            (mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg hgap_pos.le _))
                (sub_nonneg.mpr hz)))
  linarith

/-- **Lemma A.5, existence and uniqueness (`lem:lipschitz-invert-algo`)**: Under `n ≥ 2` and an
`ε`-strongly increasing (`0 < ε`) continuous CDF `F`, every `(x, y) ∈ invertAlgoDomain n F b_lo
b_hi`
admits a unique `z ∈ [b_lo, x]` such that `(x - b_lo) * cdfWinProb n F z x = y`. -/
theorem existsUnique_invertAlgo {n : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF)
    {ε b_lo b_hi : ℝ} (hε : 0 < ε) (hblo0 : 0 ≤ b_lo) (hb : b_lo < b_hi)
    (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    {p : ℝ × ℝ} (hp : p ∈ invertAlgoDomain n F b_lo b_hi) :
    ∃! z : ℝ, z ∈ Icc b_lo p.1 ∧ (p.1 - b_lo) * cdfWinProb n F z p.1 = p.2 := by
  obtain ⟨hx, _, z₀, hz₀_mem, hz₀_eq⟩ := hp
  refine ⟨z₀, ⟨hz₀_mem, hz₀_eq⟩, fun z' ⟨hz'_mem, hz'_eq⟩ ↦ ?_⟩
  have hstr := stronglyIncreasingOn_cdfWinProb_left hn F hε hblo0 hb hx hstrong
  set γ := (1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1)
  have hγ_pos : 0 < γ := by
    have : 0 < b_hi - b_lo := sub_pos.mpr hb
    positivity
  rcases lt_trichotomy z' z₀ with hlt | rfl | hgt
  · have h := hstr z' hz'_mem z₀ hz₀_mem hlt.le
    linarith [mul_pos hγ_pos (sub_pos.mpr hlt)]
  · rfl
  · have h := hstr z₀ hz₀_mem z' hz'_mem hgt.le
    linarith [mul_pos hγ_pos (sub_pos.mpr hgt)]

/-- Root-inversion map `g : ℝ × ℝ → ℝ` of Lemma A.5 (`lem:lipschitz-invert-algo`): returns the
unique `z ∈ [b_lo, x]` solving `(x - b_lo) * cdfWinProb n F z x = y` for `(x, y) ∈
invertAlgoDomain n F b_lo b_hi`, and `0` outside. -/
noncomputable def invertAlgoFun (n : ℕ) (F : ℝ → ℝ) (b_lo _b_hi : ℝ) (p : ℝ × ℝ) : ℝ :=
  @dite ℝ (∃ z ∈ Icc b_lo p.1, (p.1 - b_lo) * cdfWinProb n F z p.1 = p.2)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Specification of `invertAlgoFun` on `invertAlgoDomain`. -/
theorem invertAlgoFun_spec {n : ℕ} (F : ℝ → ℝ) {b_lo b_hi : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ invertAlgoDomain n F b_lo b_hi) :
    invertAlgoFun n F b_lo b_hi p ∈ Icc b_lo p.1 ∧
      (p.1 - b_lo) * cdfWinProb n F (invertAlgoFun n F b_lo b_hi p) p.1 = p.2 := by
  dsimp [invertAlgoFun]
  split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h hp.2.2)

/-- Uniqueness characterization of `invertAlgoFun` on `invertAlgoDomain`. -/
theorem invertAlgoFun_eq_of_eq {n : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF)
    {ε b_lo b_hi : ℝ} (hε : 0 < ε) (hblo0 : 0 ≤ b_lo) (hb : b_lo < b_hi)
    (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    {p : ℝ × ℝ} (hp : p ∈ invertAlgoDomain n F b_lo b_hi)
    {z : ℝ} (hz_mem : z ∈ Icc b_lo p.1) (hz_eq : (p.1 - b_lo) * cdfWinProb n F z p.1 = p.2) :
    invertAlgoFun n F b_lo b_hi p = z := by
  obtain ⟨_, _, huniq⟩ := existsUnique_invertAlgo hn F hε hblo0 hb hstrong hp
  exact (huniq _ (invertAlgoFun_spec F hp)).trans (huniq z ⟨hz_mem, hz_eq⟩).symm

/-- Canonical uniform `ContinuousCDF` (`F(x) = x`) used as an explicit witness in Lemma A.5. -/
def uniformCDF : ContinuousCDF where
  toFun := id
  zero_eq := rfl
  one_eq := rfl
  mono := fun _ _ _ _ h ↦ h
  cont := continuousOn_id

/-- **Counterexample to the unprefixed constant in Lemma A.5 (`lem:lipschitz-invert-algo`,
`arxiv-FPA.tex:1121`)**:
For `n = 2`, `F = uniformCDF` (`L = 1`, `ε = 1`), `b_lo = 0`, and `b_hi = 99 / 100`, all
hypotheses of Lemma A.5 hold, yet `invertAlgoFun` is **not** Lipschitz on `invertAlgoDomain` with
the literal unprefixed constant `L * ε ^ (-4 * n) * (b_hi - b_lo) ^ (-2 * n)`. -/
theorem not_lipschitzOnWith_invertAlgoFun_literal :
    let n : ℕ := 2
    let F : ContinuousCDF := uniformCDF
    let L : ℝ≥0 := 1
    let ε : ℝ := 1
    let b_lo : ℝ := 0
    let b_hi : ℝ := 99 / 100
    let K_lit : ℝ≥0 :=
      Real.toNNReal ((L : ℝ) * ε ^ (-(4 * n : ℤ)) * (b_hi - b_lo) ^ (-(2 * n : ℤ)))
    LipschitzOnWith L F (Icc (0 : ℝ) 1) ∧
      IsStronglyIncreasingOn ε (Icc (0 : ℝ) 1) F ∧
      b_lo ∈ Icc (0 : ℝ) 1 ∧ b_hi ∈ Icc (0 : ℝ) 1 ∧ b_lo < b_hi ∧
      ¬LipschitzOnWith K_lit (invertAlgoFun n F b_lo b_hi)
        (invertAlgoDomain n F b_lo b_hi) := by
  intro n F L ε b_lo b_hi K_lit
  have hlip_F : LipschitzOnWith L F (Icc (0 : ℝ) 1) := LipschitzWith.id.lipschitzOnWith
  have hstrong_F : IsStronglyIncreasingOn ε (Icc (0 : ℝ) 1) F := fun x _ y _ _ ↦ by
    dsimp [F, uniformCDF, ε]; linarith
  refine ⟨hlip_F, hstrong_F, by norm_num [b_lo], by norm_num [b_hi], by norm_num [b_lo, b_hi],
    fun hlip ↦ ?_⟩
  let p₁ : ℝ × ℝ := (1, 1 / 2)
  let p₂ : ℝ × ℝ := (1, 1)
  have hcalc : ∀ z : ℝ, (1 - b_lo) * cdfWinProb n F z 1 = (1 + z) / 2 := fun z ↦ by
    dsimp [n]
    rw [cdfWinProb_two]
    dsimp [F, uniformCDF, b_lo]
    ring
  have hp₁ : p₁ ∈ invertAlgoDomain n F b_lo b_hi :=
    ⟨by norm_num [p₁, b_hi], by norm_num [p₁], 0, by norm_num [p₁, b_lo],
      by rw [hcalc 0]; norm_num [p₁]⟩
  have hp₂ : p₂ ∈ invertAlgoDomain n F b_lo b_hi :=
    ⟨by norm_num [p₂, b_hi], by norm_num [p₂], 1, by norm_num [p₂, b_lo],
      by rw [hcalc 1]; norm_num [p₂]⟩
  have hg₁ : invertAlgoFun n F b_lo b_hi p₁ = 0 :=
    invertAlgoFun_eq_of_eq (by decide) F (by norm_num [ε]) (by norm_num [b_lo])
      (by norm_num [b_lo, b_hi]) hstrong_F hp₁ (by norm_num [p₁, b_lo])
      (by rw [hcalc 0]; norm_num [p₁])
  have hg₂ : invertAlgoFun n F b_lo b_hi p₂ = 1 :=
    invertAlgoFun_eq_of_eq (by decide) F (by norm_num [ε]) (by norm_num [b_lo])
      (by norm_num [b_lo, b_hi]) hstrong_F hp₂ (by norm_num [p₂, b_lo])
      (by rw [hcalc 1]; norm_num [p₂])
  have hineq := lipschitzOnWith_iff_dist_le_mul.mp hlip p₁ hp₁ p₂ hp₂
  rw [hg₁, hg₂] at hineq
  have hdist_out : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
  have hdist_in : dist p₁ p₂ = 1 / 2 := by
    norm_num [p₁, p₂, Prod.dist_eq, Real.dist_eq]
  have hK_val : (K_lit : ℝ) = (100 / 99 : ℝ) ^ 4 := by
    have hpos : 0 ≤ (L : ℝ) * ε ^ (-(4 * n : ℤ)) * (b_hi - b_lo) ^ (-(2 * n : ℤ)) := by
      dsimp [L, ε, n, b_lo, b_hi]; positivity
    rw [Real.coe_toNNReal _ hpos]
    dsimp [L, ε, n, b_lo, b_hi]
    norm_num
  rw [hdist_out, hdist_in, hK_val] at hineq
  norm_num at hineq

/-- Non-vacuity witness confirming the counterexample domain `invertAlgoDomain 2 uniformCDF 0
(99 / 100)` contains distinct points. -/
theorem invertAlgo_counterexample_witness :
    ∃ p₁ ∈ invertAlgoDomain 2 uniformCDF 0 (99 / 100),
      ∃ p₂ ∈ invertAlgoDomain 2 uniformCDF 0 (99 / 100), p₁ ≠ p₂ := by
  refine ⟨(1, 1 / 2), ?_, (1, 1), ?_, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, 0, by norm_num, ?_⟩
    rw [cdfWinProb_two]
    norm_num [uniformCDF]
  · refine ⟨by norm_num, by norm_num, 1, by norm_num, ?_⟩
    rw [cdfWinProb_two]
    norm_num [uniformCDF]

/-- Pointwise sensitivity estimate for `invertAlgoFun` separating `|x₁ - x₂|` and `|y₁ - y₂|`:
for any `(x₁, y₁), (x₂, y₂) ∈ invertAlgoDomain n F b_lo b_hi`,
`|g(x₁, y₁) - g(x₂, y₂)| ≤ n * ε ^ (-(n - 1 : ℤ)) * (b_hi - b_lo) ^ (-(n - 1 : ℤ)) *
  (|y₁ - y₂| + (1 + (n - 1) * L) * |x₁ - x₂|)`. -/
theorem abs_invertAlgoFun_sub_le {n : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF) {L : ℝ≥0}
    (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {ε b_lo b_hi : ℝ} (hε : 0 < ε) (hblo0 : 0 ≤ b_lo) (hb : b_lo < b_hi) (hbhi1 : b_hi < 1)
    (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ invertAlgoDomain n F b_lo b_hi)
    (hp₂ : p₂ ∈ invertAlgoDomain n F b_lo b_hi) :
    |invertAlgoFun n F b_lo b_hi p₁ - invertAlgoFun n F b_lo b_hi p₂| ≤
      (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) * (b_hi - b_lo) ^ (-((n - 1 : ℕ) : ℤ)) *
        (|p₁.2 - p₂.2| + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |p₁.1 - p₂.1|) := by
  let _ := hbhi1
  obtain ⟨hz₁_mem, hz₁_eq⟩ := invertAlgoFun_spec F hp₁
  obtain ⟨hz₂_mem, hz₂_eq⟩ := invertAlgoFun_spec F hp₂
  set z₁ := invertAlgoFun n F b_lo b_hi p₁
  set z₂ := invertAlgoFun n F b_lo b_hi p₂
  set x₁ := p₁.1
  set y₁ := p₁.2
  set x₂ := p₂.1
  set y₂ := p₂.2
  have hx₁_01 : x₁ ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans (hb.le.trans hp₁.1.1), hp₁.1.2⟩
  have hx₂_01 : x₂ ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans (hb.le.trans hp₂.1.1), hp₂.1.2⟩
  have hz₁_01 : z₁ ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans hz₁_mem.1, hz₁_mem.2.trans hp₁.1.2⟩
  have hz₂_01 : z₂ ∈ Icc (0 : ℝ) 1 := ⟨hblo0.trans hz₂_mem.1, hz₂_mem.2.trans hp₂.1.2⟩
  -- Strong monotonicity lower bound at x₁ on [0, 1]:
  have hstr01 : IsStronglyIncreasingOn
      ((1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1))
      (Icc 0 1) (fun z ↦ (x₁ - b_lo) * cdfWinProb n F z x₁) := by
    intro u hu v hv huv
    -- Reuse the exact proof of `stronglyIncreasingOn_cdfWinProb_left` with `b_lo = 0` on `z`,
    -- noting `x₁ - b_lo ≥ b_hi - b_lo` and `F x₁ ≥ ε * (b_hi - b_lo)`:
    have hFx_ge : ε * (b_hi - b_lo) ≤ F x₁ := by
      have h0 := hstrong 0 ⟨le_rfl, zero_le_one⟩ x₁ hx₁_01 hx₁_01.1
      rw [F.zero_eq, zero_add, sub_zero] at h0
      exact (mul_le_mul_of_nonneg_left (by linarith [hp₁.1.1]) hε.le).trans h0
    have hFuv : ε * (v - u) ≤ F v - F u := by linarith [hstrong u hu v hv huv]
    have hFu_nn : 0 ≤ F u := (F.mem_Icc hu).1
    have hFx_nn : 0 ≤ F x₁ := (F.mem_Icc hx₁_01).1
    have hFu_le : F u ≤ F v := F.mono hu hv huv
    have h1_mem : (1 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsum_diff : (F v - F u) * (F x₁) ^ (n - 2) ≤
        (∑ j ∈ Finset.range n, (F v) ^ j * (F x₁) ^ (n - 1 - j)) -
          (∑ j ∈ Finset.range n, (F u) ^ j * (F x₁) ^ (n - 1 - j)) := by
      rw [← Finset.sum_sub_distrib]
      have hnonneg : ∀ j ∈ Finset.range n,
          0 ≤ (F v) ^ j * (F x₁) ^ (n - 1 - j) - (F u) ^ j * (F x₁) ^ (n - 1 - j) := fun j _ ↦
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hFu_nn hFu_le j)
          (pow_nonneg hFx_nn _))
      have hsingle := Finset.single_le_sum hnonneg h1_mem
      have hexp : n - 1 - 1 = n - 2 := by omega
      simpa [pow_one, hexp, sub_mul] using hsingle
    have hgap_pos : 0 < b_hi - b_lo := sub_pos.mpr hb
    have hpow_Fx : (ε * (b_hi - b_lo)) ^ (n - 2) ≤ (F x₁) ^ (n - 2) :=
      pow_le_pow_left₀ (by positivity) hFx_ge _
    have hterm_ge : ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (v - u) ≤
        (F v - F u) * (F x₁) ^ (n - 2) := by
      calc ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (v - u)
          = (ε * (v - u)) * (ε * (b_hi - b_lo)) ^ (n - 2) := by
            rw [mul_pow]
            have : ε * ε ^ (n - 2) = ε ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
            rw [← this]; ring
        _ ≤ (F v - F u) * (F x₁) ^ (n - 2) :=
            mul_le_mul hFuv hpow_Fx (by positivity) (sub_nonneg.mpr hFu_le)
    have hdelta_diff : (1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (v - u)) ≤
        cdfWinProb n F v x₁ - cdfWinProb n F u x₁ := by
      rw [sub_cdfWinProb_eq_div_sum (by omega), Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (hterm_ge.trans hsum_diff) (by positivity)
    have hx_gap : b_hi - b_lo ≤ x₁ - b_lo := sub_le_sub_right hp₁.1.1 b_lo
    have hpow_gap : (b_hi - b_lo) * (b_hi - b_lo) ^ (n - 2) = (b_hi - b_lo) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hlhs : (1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1) * (v - u) ≤
        (x₁ - b_lo) * ((1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (v - u))) := by
      calc (1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1) * (v - u)
          = (b_hi - b_lo) *
              ((1 / (n : ℝ)) * (ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 2) * (v - u))) := by
            rw [← hpow_gap]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hx_gap
            (mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg hgap_pos.le _))
                (sub_nonneg.mpr huv)))
    linarith [mul_le_mul_of_nonneg_left hdelta_diff (hgap_pos.le.trans hx_gap)]
  set γ := (1 / (n : ℝ)) * ε ^ (n - 1) * (b_hi - b_lo) ^ (n - 1)
  have hγ_pos : 0 < γ := by
    have : 0 < b_hi - b_lo := sub_pos.mpr hb
    positivity
  have hlower : γ * |z₁ - z₂| ≤
      |(x₁ - b_lo) * cdfWinProb n F z₁ x₁ - (x₁ - b_lo) * cdfWinProb n F z₂ x₁| := by
    rcases le_total z₁ z₂ with hle | hge
    · have h := hstr01 z₁ hz₁_01 z₂ hz₂_01 hle
      have hnn : 0 ≤ (x₁ - b_lo) * cdfWinProb n F z₂ x₁ - (x₁ - b_lo) * cdfWinProb n F z₁ x₁ := by
        linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hle)]
      rw [abs_sub_comm z₁, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_sub_comm ((x₁ - b_lo) * _), abs_of_nonneg hnn]
      linarith
    · have h := hstr01 z₂ hz₂_01 z₁ hz₁_01 hge
      have hnn : 0 ≤ (x₁ - b_lo) * cdfWinProb n F z₁ x₁ - (x₁ - b_lo) * cdfWinProb n F z₂ x₁ := by
        linarith [mul_nonneg hγ_pos.le (sub_nonneg.mpr hge)]
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg hnn]
      linarith
  -- Upper bound via triangle inequality and Lemma A.3(2):
  have hdelta_lip := lipschitzOnWith_cdfWinProb_sharp n (fun x hx ↦ F.mem_Icc hx) hF_lip
  have hdelta_x : |cdfWinProb n F z₂ x₂ - cdfWinProb n F z₂ x₁| ≤
      ((n - 1 : ℕ) : ℝ) * (L : ℝ) * |x₁ - x₂| := by
    have h := lipschitzOnWith_iff_dist_le_mul.mp hdelta_lip
      (z₂, x₂) ⟨hz₂_01, hx₂_01⟩ (z₂, x₁) ⟨hz₂_01, hx₁_01⟩
    have hdist_zx : dist (z₂, x₂) (z₂, x₁) = |x₁ - x₂| := by
      simp [Prod.dist_eq, Real.dist_eq, abs_sub_comm x₂ x₁]
    have hcast : ((n - 1 : ℝ≥0) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rcases n with _ | m
      · omega
      · simp
    simpa [Real.dist_eq, hdist_zx, NNReal.coe_mul, hcast] using h
  have hdelta_le_one : |cdfWinProb n F z₂ x₂| ≤ 1 := by
    rw [abs_of_nonneg (cdfWinProb_nonneg n (F.mem_Icc hz₂_01).1 (F.mem_Icc hx₂_01).1)]
    exact cdfWinProb_le_one n (F.mem_Icc hz₂_01).1 (F.mem_Icc hz₂_01).2
      (F.mem_Icc hx₂_01).1 (F.mem_Icc hx₂_01).2
  have hx₁_sub_le : |x₁ - b_lo| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hp₁.1.1, hb])]
    linarith [hp₁.1.2, hblo0]
  have hupper : |(x₁ - b_lo) * cdfWinProb n F z₁ x₁ - (x₁ - b_lo) * cdfWinProb n F z₂ x₁| ≤
      |y₁ - y₂| + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |x₁ - x₂| := by
    rw [hz₁_eq]
    have hid : y₁ - (x₁ - b_lo) * cdfWinProb n F z₂ x₁ =
        (y₁ - y₂) + (x₂ - x₁) * cdfWinProb n F z₂ x₂ +
          (x₁ - b_lo) * (cdfWinProb n F z₂ x₂ - cdfWinProb n F z₂ x₁) := by
      rw [← hz₂_eq]; ring
    rw [hid]
    calc |(y₁ - y₂) + (x₂ - x₁) * cdfWinProb n F z₂ x₂ +
            (x₁ - b_lo) * (cdfWinProb n F z₂ x₂ - cdfWinProb n F z₂ x₁)|
        ≤ |y₁ - y₂| + |(x₂ - x₁) * cdfWinProb n F z₂ x₂| +
            |(x₁ - b_lo) * (cdfWinProb n F z₂ x₂ - cdfWinProb n F z₂ x₁)| := by
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = |y₁ - y₂| + |x₁ - x₂| * |cdfWinProb n F z₂ x₂| +
            |x₁ - b_lo| * |cdfWinProb n F z₂ x₂ - cdfWinProb n F z₂ x₁| := by
          rw [abs_mul, abs_mul, abs_sub_comm x₂ x₁]
      _ ≤ |y₁ - y₂| + |x₁ - x₂| * 1 + 1 * (((n - 1 : ℕ) : ℝ) * (L : ℝ) * |x₁ - x₂|) := by
          refine add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hdelta_le_one (abs_nonneg _))) ?_
          exact mul_le_mul hx₁_sub_le hdelta_x (abs_nonneg _) zero_le_one
      _ = |y₁ - y₂| + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |x₁ - x₂| := by ring
  have hcomb := hlower.trans hupper
  have hrec : 1 / γ =
    (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) * (b_hi - b_lo) ^ (-((n - 1 : ℕ) : ℤ)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hε0 : ε ^ (n - 1) ≠ 0 := pow_ne_zero _ hε.ne'
    have hb0 : (b_hi - b_lo) ^ (n - 1) ≠ 0 := pow_ne_zero _ (sub_pos.mpr hb).ne'
    dsimp [γ]
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    field_simp
  rw [← hrec, one_div_mul_eq_div, le_div_iff₀ hγ_pos, mul_comm]
  exact hcomb

/-- **Lemma A.5, sharp repaired form (`lem:lipschitz-invert-algo`)**: For `n ≥ 2`, `1 ≤ L`,
`0 < ε ≤ 1`, and `0 ≤ b_lo < b_hi < 1`, `invertAlgoFun` is Lipschitz on `invertAlgoDomain` with
constant `n * (n + 1) * L * ε ^ (-(n - 1 : ℤ)) * (b_hi - b_lo) ^ (-(n - 1 : ℤ))` (and hence with
`2 * n ^ 2 * L * ε ^ (-(4 * n : ℤ)) * (b_hi - b_lo) ^ (-(2 * n : ℤ))`). -/
theorem lipschitzOnWith_invertAlgoFun {n : ℕ} (hn : 2 ≤ n) (F : ContinuousCDF) {L : ℝ≥0}
    (hL1 : 1 ≤ (L : ℝ)) (hF_lip : LipschitzOnWith L F (Icc (0 : ℝ) 1))
    {ε b_lo b_hi : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hblo0 : 0 ≤ b_lo) (hb : b_lo < b_hi) (hbhi1 : b_hi < 1)
    (hstrong : IsStronglyIncreasingOn ε (Icc 0 1) F) :
    LipschitzOnWith
      (Real.toNNReal
        (2 * (n : ℝ) ^ 2 * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * (b_hi - b_lo) ^ (-(2 * n : ℤ))))
      (invertAlgoFun n F b_lo b_hi) (invertAlgoDomain n F b_lo b_hi) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p₁ hp₁ p₂ hp₂
  have hpt := abs_invertAlgoFun_sub_le hn F hF_lip hε0 hblo0 hb hbhi1 hstrong hp₁ hp₂
  have hdx : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := le_max_left _ _
  have hdy : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := le_max_right _ _
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcoef1 : |p₁.2 - p₂.2| + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |p₁.1 - p₂.1| ≤
      2 * (n : ℝ) * (L : ℝ) * dist p₁ p₂ := by
    have hsum_coef : 1 + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) ≤ 2 * (n : ℝ) * (L : ℝ) := by
      rw [hcast_n1]
      nlinarith
    calc |p₁.2 - p₂.2| + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * |p₁.1 - p₂.1|
        ≤ dist p₁ p₂ + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ)) * dist p₁ p₂ :=
          add_le_add hdy (mul_le_mul_of_nonneg_left hdx (by positivity))
      _ = (1 + (1 + ((n - 1 : ℕ) : ℝ) * (L : ℝ))) * dist p₁ p₂ := by ring
      _ ≤ 2 * (n : ℝ) * (L : ℝ) * dist p₁ p₂ :=
          mul_le_mul_of_nonneg_right hsum_coef dist_nonneg
  have hgap_pos : 0 < b_hi - b_lo := sub_pos.mpr hb
  have hgap_le1 : b_hi - b_lo ≤ 1 := by linarith
  have hexp_ε : ε ^ (-((n - 1 : ℕ) : ℤ)) ≤ ε ^ (-(4 * n : ℤ)) :=
    zpow_le_zpow_right_of_le_one₀ hε0 hε1 (by omega)
  have hexp_b : (b_hi - b_lo) ^ (-((n - 1 : ℕ) : ℤ)) ≤ (b_hi - b_lo) ^ (-(2 * n : ℤ)) :=
    zpow_le_zpow_right_of_le_one₀ hgap_pos hgap_le1 (by omega)
  have hK_nn : 0 ≤ 2 * (n : ℝ) ^ 2 * (L : ℝ) * ε ^ (-(4 * n : ℤ)) *
      (b_hi - b_lo) ^ (-(2 * n : ℤ)) := by positivity
  rw [Real.dist_eq, Real.coe_toNNReal _ hK_nn]
  calc |invertAlgoFun n F b_lo b_hi p₁ - invertAlgoFun n F b_lo b_hi p₂|
      ≤ (n : ℝ) * ε ^ (-((n - 1 : ℕ) : ℤ)) * (b_hi - b_lo) ^ (-((n - 1 : ℕ) : ℤ)) *
          (2 * (n : ℝ) * (L : ℝ) * dist p₁ p₂) :=
        hpt.trans (mul_le_mul_of_nonneg_left hcoef1 (by positivity))
    _ = (2 * (n : ℝ) ^ 2 * (L : ℝ)) *
          (ε ^ (-((n - 1 : ℕ) : ℤ)) * (b_hi - b_lo) ^ (-((n - 1 : ℕ) : ℤ))) * dist p₁ p₂ := by
        ring
    _ ≤ (2 * (n : ℝ) ^ 2 * (L : ℝ)) *
          (ε ^ (-(4 * n : ℤ)) * (b_hi - b_lo) ^ (-(2 * n : ℤ))) * dist p₁ p₂ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ (by positivity)) dist_nonneg
        exact mul_le_mul hexp_ε hexp_b (by positivity) (by positivity)
    _ = 2 * (n : ℝ) ^ 2 * (L : ℝ) * ε ^ (-(4 * n : ℤ)) * (b_hi - b_lo) ^ (-(2 * n : ℤ)) *
          dist p₁ p₂ := by ring

end Papers.arxiv_2603_24317
