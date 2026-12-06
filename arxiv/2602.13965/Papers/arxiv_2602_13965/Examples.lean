module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13965.Corollaries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Illustrative Examples and Quadratic Non-Symmetry Counterexample

This module formalizes Examples 1.1(i), 1.1(ii), 3.7(i), and 3.7(ii) of Tien-Son
Pham, *"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`, in Lean with
standard axioms on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Example 1.1(i) (lines 93–101)**:
  - `Papers.arxiv_2602_13965.example1_1_i`, `Papers.arxiv_2602_13965.example1_1_i_iff_even`:
    for `r ≥ 1` and `f(x) = x ^ r + Real.cauchyFlatExp x` on `EuclideanSpace ℝ (Fin 1)`,
    `IsLocalMin f 0 ↔ IsLocalMin (taylorPoly r f 0) 0` (and both hold iff `Even r`).
- **Example 1.1(ii) (lines 103–104)**:
  - `Papers.arxiv_2602_13965.quadForm`: quadratic form `(1 / 2) * ∑ i j, A i j * x i * x j`.
  - `Papers.arxiv_2602_13965.exists_counterexample_example1_1_ii_nonsymmetric`: counterexample on
    `EuclideanSpace ℝ (Fin 2)` with nonsingular skew-symmetric `A = !![0, 1; -1, 0]` and
    `R(x) = -(x 0) ^ 4` showing that nonsingularity of `A` without nonsingularity of `A + Aᵀ`
    fails Taylor determinacy.
  - `Papers.arxiv_2602_13965.example1_1_ii_of_isUnit_add_transpose`,
    `Papers.arxiv_2602_13965.example1_1_ii_of_isSymm`: sharp repaired equivalence
    `IsLocalMin f 0 ↔ IsLocalMin (taylorPoly 2 f 0) 0` when `IsUnit (A + Aᵀ)` (in particular when
    `A.IsSymm` and `IsUnit A`).
- **Example 3.7(i) (lines 550–563)**:
  - `Papers.arxiv_2602_13965.coordZeroSet2`, `Papers.arxiv_2602_13965.ex37iFun`,
    `Papers.arxiv_2602_13965.example3_7_i_hasGradientLojasiewicz`,
    `Papers.arxiv_2602_13965.example3_7_i_taylorPoly_const_on_sigma`,
    `Papers.arxiv_2602_13965.example3_7_i`: non-isolated singular locus `Σ = {p | p 0 = 0}` in
    `ℝ^2` with `f(p) = (p 0) ^ r + (p 0) ^ (r + 1) * Real.cauchyFlatExp (p 1)`, verifying
    `HasGradientLojasiewicz Σ r f 0`, constancy of `taylorPoly r f` on `Σ`, and
    `IsLocalMin f 0 ↔ IsLocalMin (taylorPoly r f 0) 0`.
- **Example 3.7(ii) (lines 565–570)**:
  - `Papers.arxiv_2602_13965.ex37iiFun`,
    `Papers.arxiv_2602_13965.example3_7_ii_gradient_bound`,
    `Papers.arxiv_2602_13965.example3_7_ii_taylorPoly`,
    `Papers.arxiv_2602_13965.example3_7_ii_not_isLocalMin`: degenerate 2-variable function
    `f(p) = (p 0) ^ 3 - 3 * (p 0) * (p 1) ^ k + t * Real.cauchyFlatExp (p 1)` (`3 ≤ k`) satisfying
    `c * ‖p‖ ^ (3 * k / 2 - 1) ≤ ‖gradient f p‖` near `0`, `taylorPoly r f 0 = x^3 - 3 x y^k`
    for `r ≥ k + 1`, and `¬ IsLocalMin f 0` via Corollary 3.5.

## Source correspondence

- Section 1, Example 1.1(i) (lines 93–101): `example1_1_i`,
  `example1_1_i_iff_even`.
- Section 1, Example 1.1(ii) (lines 103–104):
  `exists_counterexample_example1_1_ii_nonsymmetric`, `example1_1_ii_of_isUnit_add_transpose`,
  `example1_1_ii_of_isSymm`.
- Section 3, Example 3.7(i) (lines 550–563): `example3_7_i_hasGradientLojasiewicz`,
  `example3_7_i_taylorPoly_const_on_sigma`, `example3_7_i`.
- Section 3, Example 3.7(ii) (lines 565–570): `example3_7_ii_gradient_bound`,
  `example3_7_ii_taylorPoly`, `example3_7_ii_not_isLocalMin`.

## Formalization Notes

- **Example 1.1(ii) (lines 103–104, `arXiv:2602.13965v1`)**: The statement
  assumes only that the square matrix `A` is nonsingular (`IsUnit A`) rather than symmetric
  nonsingular (or `IsUnit (A + Aᵀ)`). For the nonsingular skew-symmetric matrix
  `A = !![0, 1; -1, 0]` on `ℝ^2`, `⟨Ax, x⟩ = 0` identically, so `T^2 f(0) ≡ 0` has a local
  minimum at `0` while `f(x) = (1/2)⟨Ax, x⟩ - x₁^4 = -x₁^4` does not
  (`exists_counterexample_example1_1_ii_nonsymmetric`). Requiring `IsUnit (A + Aᵀ)` (in particular
  `A.IsSymm` and `IsUnit A`) restores the equivalence (`example1_1_ii_of_isUnit_add_transpose`,
  `example1_1_ii_of_isSymm`).
-/

public section

open Filter Set Asymptotics Metric Matrix
open scoped Topology NNReal ContDiff InnerProductSpace Pointwise Gradient

namespace Papers.arxiv_2602_13965

/-! ### Private Helpers -/

private lemma nat_le_infty (r : ℕ) : (r : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

private noncomputable def vec1E (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

@[simp]
private lemma vec1E_apply (t : ℝ) (i : Fin 1) : vec1E t i = t := rfl

private lemma norm_vec1E (t : ℝ) : ‖vec1E t‖ = |t| := by
  have h := congrArg Real.sqrt (show ‖vec1E t‖ ^ 2 = t ^ 2 by simp [EuclideanSpace.norm_sq_eq])
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h

private noncomputable def vec2E (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

@[simp]
private lemma vec2E_zero (a b : ℝ) : vec2E a b 0 = a := rfl

@[simp]
private lemma vec2E_one (a b : ℝ) : vec2E a b 1 = b := rfl

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (b - a)]

private lemma norm_vec2E_le (a b : ℝ) : ‖vec2E a b‖ ≤ |a| + |b| := by
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  have h1 : ‖vec2E a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vec2E]
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

private lemma hasGradientAt_coord_pow {n : ℕ} (i : Fin n) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ m)
      (((m : ℝ) * (x i) ^ (m - 1)) • EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasDerivAt_pow m (x i)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma hasGradientAt_cauchyFlatExp_coord {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cauchyFlatExp (y i))
      ((deriv Real.cauchyFlatExp (x i)) • EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((contDiff_cauchyFlatExp.contDiffAt (x := x i)).differentiableAt
    (by simp)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma poly_1d_coeff_eq_zero_of_isLittleO {r : ℕ} (a : ℕ → ℝ)
    (ho : (fun t : ℝ ↦ ∑ j ∈ Finset.range (r + 1), a j * t ^ j) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ r)) :
    ∀ k ≤ r, a k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hak
    have hε_pos : 0 < |a k| / 2 := half_pos (abs_pos.mpr hak)
    have hev := (Asymptotics.isLittleO_iff.mp ho hε_pos).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    let rem : ℝ → ℝ := fun t ↦ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ k < j),
      a j * t ^ (j - k)
    have hrem_cont : Continuous rem := by dsimp only [rem]; fun_prop
    have hrem0 : rem 0 = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hkj : j - k ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
      rw [zero_pow hkj, mul_zero]
    have hrem_small : ∀ᶠ t in 𝓝[Set.Ioo (0 : ℝ) 1] 0, |rem t| < |a k| / 2 := by
      have hlim : Tendsto (fun t ↦ |rem t|) (𝓝 0) (𝓝 0) := by
        simpa [hrem0] using hrem_cont.abs.tendsto 0
      exact (hlim.eventually (Iio_mem_nhds hε_pos)).filter_mono nhdsWithin_le_nhds
    have hne_bot : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨t, ⟨ht_bd, ht_rem⟩, ht_Ioo⟩ := ((hev.and hrem_small).and self_mem_nhdsWithin).exists
    have ht_pos : 0 < t := ht_Ioo.1
    have ht_lt1 : t < 1 := ht_Ioo.2
    have hsplit : (∑ j ∈ Finset.range (r + 1), a j * t ^ j) = (a k + rem t) * t ^ k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun j ↦ k < j)]
      have hlow_zero : ∀ j ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ k < j),
          a j * t ^ j = if j = k then a k * t ^ k else 0 := fun j hj ↦ by
        have hj_le : j ≤ k := not_lt.mp (Finset.mem_filter.mp hj).2
        rcases eq_or_lt_of_le hj_le with rfl | hj_lt
        · simp
        · rw [ih j hj_lt (hj_lt.le.trans hk), zero_mul, ite_eq_right hj_lt.ne]
      have hsecond : (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ k < j), a j * t ^ j) =
          a k * t ^ k := by
        have hk_mem : k ∈ (Finset.range (r + 1)).filter (fun j ↦ ¬ k < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), lt_irrefl k⟩
        rw [Finset.sum_congr rfl hlow_zero, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun hnot ↦ (hnot hk_mem).elim]
      have hfirst : (∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ k < j), a j * t ^ j) =
          rem t * t ^ k := by
        dsimp [rem]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_filter.mp hj).2.le]
      rw [hfirst, hsecond]; ring
    simp only [Real.norm_eq_abs, abs_pow, abs_abs] at ht_bd
    rw [hsplit, abs_mul, abs_pow, abs_of_pos ht_pos] at ht_bd
    have hmul_le : |a k + rem t| * t ^ k ≤ (|a k| / 2) * t ^ k :=
      ht_bd.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht_pos.le ht_lt1.le hk) hε_pos.le)
    have habs_le : |a k + rem t| ≤ |a k| / 2 :=
      le_of_mul_le_mul_right hmul_le (pow_pos ht_pos k)
    have htri : |a k| ≤ |a k + rem t| + |rem t| := by simpa using abs_sub (a k + rem t) (rem t)
    linarith

private lemma taylorPoly_eq_of_ray_poly {n r : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    {z x : EuclideanSpace ℝ (Fin n)} (hP : ContDiffAt ℝ r P z)
    (b : ℕ → ℝ)
    (hray : ∀ s : ℝ, P (z + s • (x - z)) = ∑ j ∈ Finset.range (r + 1), b j * s ^ j) :
    taylorPoly r P z x = P x := by
  let v : EuclideanSpace ℝ (Fin n) := x - z
  let c : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j P z (fun _ ↦ v) - b j
  have hpoly_ray : ∀ s : ℝ,
      taylorPoly r P z (z + s • v) - P (z + s • v) =
        ∑ j ∈ Finset.range (r + 1), c j * s ^ j := fun s ↦ by
    rw [taylorPoly_def, hray s]
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_cancel_left]
    have hsmul : iteratedFDeriv ℝ j P z (fun _ ↦ s • v) =
        s ^ j * iteratedFDeriv ℝ j P z (fun _ ↦ v) := by
      simpa [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ j P z).map_smul_univ (fun _ : Fin j ↦ s) (fun _ : Fin j ↦ v)
    rw [hsmul]; ring
  have hrem_o : (fun q : EuclideanSpace ℝ (Fin n) ↦ taylorPoly r P z q - P q) =o[𝓝 z]
      (fun q ↦ ‖q - z‖ ^ r) := by
    simpa using (taylorPoly_isLittleO_remainder hP).neg_left
  have hray_cont : Continuous (fun s : ℝ ↦ z + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray_lim : Tendsto (fun s : ℝ ↦ z + s • v) (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa using hray_cont.tendsto (0 : ℝ)
  have hrhs_O : (fun s : ℝ ↦ ‖(z + s • v) - z‖ ^ r) =O[𝓝 (0 : ℝ)] (fun s : ℝ ↦ |s| ^ r) := by
    refine Asymptotics.isBigO_iff.2 ⟨‖v‖ ^ r, Filter.Eventually.of_forall fun s ↦ ?_⟩
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg v)) r),
      Real.norm_of_nonneg (pow_nonneg (abs_nonneg s) r), Real.norm_eq_abs, mul_pow, mul_comm]
  have h1d_o : (fun s : ℝ ↦ ∑ j ∈ Finset.range (r + 1), c j * s ^ j) =o[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ |s| ^ r) :=
    ((hrem_o.comp_tendsto hray_lim).congr' (Filter.Eventually.of_forall hpoly_ray)
      (Filter.Eventually.of_forall fun _ ↦ rfl)).trans_isBigO hrhs_O
  have hc0 : ∀ j ≤ r, c j = 0 := poly_1d_coeff_eq_zero_of_isLittleO c h1d_o
  have h1 := hpoly_ray 1
  have hx_eq : z + (1 : ℝ) • v = x := by simp [v]
  rw [hx_eq] at h1
  have hsum0 : (∑ j ∈ Finset.range (r + 1), c j * (1 : ℝ) ^ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hc0 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), zero_mul]
  linarith

private lemma taylorPoly_coord_pow_self_eq {n r : ℕ} (i : Fin n)
    (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i - z i) ^ r) z x =
      (x i - z i) ^ r := by
  have hcd : ContDiffAt ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i - z i) ^ r) z :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow r).of_le
      (nat_le_infty r)).contDiffAt
  refine taylorPoly_eq_of_ray_poly hcd
    (fun j ↦ if j = r then (x i - z i) ^ r else 0) fun s ↦ ?_
  have hr_mem : r ∈ Finset.range (r + 1) := Finset.mem_range.2 (Nat.lt_succ_self r)
  rw [Finset.sum_eq_single r]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ↓reduceIte]
    rw [add_sub_cancel_left, mul_pow, mul_comm]
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h hr_mem)

private lemma taylorPoly_coord_pow_zero_eq {n r : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ r) 0 x = (x i) ^ r := by
  simpa using taylorPoly_coord_pow_self_eq (r := r) i 0 x

private lemma taylorPoly_coord_pow_pred_zero {n q : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly q (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (q + 1)) 0 x = 0 := by
  have hcd : ContDiffAt ℝ q (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i) ^ (q + 1)) 0 :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow (q + 1)).of_le
      (nat_le_infty q)).contDiffAt)
  refine taylorPoly_eq_zero_of_isLittleO hcd ?_ x
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i|) (𝓝 0) (𝓝 0) := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
      (x := (0 : EuclideanSpace ℝ (Fin n))).abs).tendsto
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with y hy
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
  have hcoord : |y i| ≤ ‖y - 0‖ := by
    rw [sub_zero]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  calc |(y i) ^ (q + 1)|
      = |y i| * |y i| ^ q := by rw [pow_succ', abs_mul, abs_pow]
    _ ≤ |y i| * ‖y - 0‖ ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcoord q) (abs_nonneg _)
    _ ≤ ε * ‖y - 0‖ ^ q := mul_le_mul_of_nonneg_right hy.le (pow_nonneg (norm_nonneg _) q)

private lemma isLocalMin_coord_pow_iff_even {r : ℕ} (hr : 1 ≤ r) :
    IsLocalMin (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ r) 0 ↔ Even r := by
  constructor
  · intro hmin
    by_contra hodd
    have hodd' : Odd r := Nat.not_even_iff_odd.1 hodd
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmin
    have hmem : vec1E (-(δ / 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_vec1E, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hle : ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ r ≤ (vec1E (-(δ / 2)) 0) ^ r := hball hmem
    rw [PiLp.zero_apply, zero_pow (Nat.ne_of_gt hr), vec1E_apply, hodd'.neg_pow] at hle
    linarith [pow_pos (half_pos hδ) r]
  · intro heven
    obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 heven
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ (2 * k) ≤ (x 0) ^ (2 * k)
    rw [PiLp.zero_apply, zero_pow (by omega), show 2 * k = k * 2 by ring, pow_mul]
    exact sq_nonneg _

/-! ### Example 1.1(i) -/

/-- **Example 1.1(i) (lines 93–101)**: for every `r ≥ 1` and
`f(x) = x ^ r + Real.cauchyFlatExp x` on `EuclideanSpace ℝ (Fin 1)`, `f` has a local minimum at
`0` if and only if `taylorPoly r f 0` has a local minimum at `0`. -/
theorem example1_1_i (r : ℕ) (hr : 1 ≤ r) :
    IsLocalMin (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ r + Real.cauchyFlatExp (x 0)) 0 ↔
      IsLocalMin (taylorPoly r
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ r + Real.cauchyFlatExp (x 0)) 0) 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ r + Real.cauchyFlatExp (x 0)
  have hf_cd : ContDiff ℝ ∞ f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow r).add
      (contDiff_cauchyFlatExp_comp_coord (0 : Fin 1))
  have hpow_cd : ContDiffAt ℝ r (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ r) 0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow r).of_le
      (nat_le_infty r)).contDiffAt
  have hflat_cd : ContDiffAt ℝ r
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (x 0)) 0 :=
    ((contDiff_cauchyFlatExp_comp_coord (0 : Fin 1)).of_le (nat_le_infty r)).contDiffAt
  have hT_eq : ∀ x, taylorPoly r f 0 x = (x 0) ^ r := fun x ↦ by
    dsimp [f]
    rw [taylorPoly_add hpow_cd hflat_cd x,
      taylorPoly_coord_pow_zero_eq 0 x,
      taylorPoly_cauchyFlatExp_comp_coord_eq_zero 0 rfl x, add_zero]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · constructor
    · intro hmin
      exfalso
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmin
      set t : ℝ := min (1 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
      have hmem : vec1E (-t) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_vec1E, abs_neg, abs_of_pos ht_pos]
        exact ht_lt_δ
      have hle : f 0 ≤ f (vec1E (-t)) := hball hmem
      have hf0 : f 0 = 0 := by simp [f]
      have hflat_le : Real.cauchyFlatExp (-t) ≤ (-t) ^ 2 := by
        simpa using Real.cauchyFlatExp_le_factorial_mul_pow 1 (-t)
      have hft_neg : f (vec1E (-t)) < 0 := by
        change (-t) ^ 1 + Real.cauchyFlatExp (-t) < 0
        rw [pow_one]
        nlinarith [ht_pos, ht_le_half, show (-t) ^ 2 = t ^ 2 by ring]
      rw [hf0] at hle
      exact not_lt_of_ge hle hft_neg
    · intro hminT
      exfalso
      have hmin_pow : IsLocalMin (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 1) 0 :=
        hminT.congr (Filter.Eventually.of_forall hT_eq)
      have hev : Even 1 := (isLocalMin_coord_pow_iff_even le_rfl).1 hmin_pow
      norm_num at hev
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hpow_q : ContDiffAt ℝ q (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ (q + 1)) 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow (q + 1)).of_le
        (nat_le_infty q)).contDiffAt
    have hflat_q : ContDiffAt ℝ q
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (x 0)) 0 :=
      ((contDiff_cauchyFlatExp_comp_coord (0 : Fin 1)).of_le (nat_le_infty q)).contDiffAt
    have hlow : ∀ x, taylorPoly q f 0 x = f 0 := fun x ↦ by
      dsimp [f]
      rw [taylorPoly_add hpow_q hflat_q x,
        taylorPoly_coord_pow_pred_zero 0 x,
        taylorPoly_cauchyFlatExp_comp_coord_eq_zero 0 rfl x]
      simp [zero_pow (Nat.succ_ne_zero q)]
    have hiso : ∀ x, gradient (taylorPoly (q + 1) f 0) x = 0 ↔ x = 0 := fun x ↦ by
      have hgrad_T : gradient (taylorPoly (q + 1) f 0) x =
          (((q + 1 : ℕ) : ℝ) * (x 0) ^ q) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        rw [show taylorPoly (q + 1) f 0 = fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ (q + 1) from
          funext hT_eq, (hasGradientAt_coord_pow (0 : Fin 1) (q + 1) x).gradient]
        simp
      rw [hgrad_T]
      constructor
      · intro h0
        have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
        simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
          PiLp.zero_apply, mul_eq_zero] at hcomp
        have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero (hcomp.resolve_left hq_ne)
        ext i; fin_cases i; exact hx0
      · rintro rfl
        simp [zero_pow (by omega : q ≠ 0)]
    exact isLocalMin_iff_isLocalMin_taylorPoly_of_taylorPoly_isolated hr2
      ((hf_cd.of_le (nat_le_infty (q + 1))).contDiffAt) hlow hiso

/-- Parity characterization in Example 1.1(i): `x ↦ x ^ r + Real.cauchyFlatExp x` (`r ≥ 1`)
has a local minimum at `0` if and only if `r` is even. -/
theorem example1_1_i_iff_even (r : ℕ) (hr : 1 ≤ r) :
    IsLocalMin (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ r + Real.cauchyFlatExp (x 0)) 0 ↔
      Even r := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ r + Real.cauchyFlatExp (x 0)
  have hpow_cd : ContDiffAt ℝ r (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ r) 0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow r).of_le
      (nat_le_infty r)).contDiffAt
  have hflat_cd : ContDiffAt ℝ r
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cauchyFlatExp (x 0)) 0 :=
    ((contDiff_cauchyFlatExp_comp_coord (0 : Fin 1)).of_le (nat_le_infty r)).contDiffAt
  have hT_eq : ∀ x, taylorPoly r f 0 x = (x 0) ^ r := fun x ↦ by
    dsimp [f]
    rw [taylorPoly_add hpow_cd hflat_cd x,
      taylorPoly_coord_pow_zero_eq 0 x,
      taylorPoly_cauchyFlatExp_comp_coord_eq_zero 0 rfl x, add_zero]
  rw [example1_1_i r hr]
  exact (Filter.eventuallyEq_iff_exists_mem.2
    ⟨Set.univ, univ_mem, fun x _ ↦ hT_eq x⟩).isLocalMin_iff.trans
    (isLocalMin_coord_pow_iff_even hr)

/-! ### Example 1.1(ii): Quadratic Forms and Non-Symmetry Erratum -/

/-- The quadratic form `(1 / 2) * ∑ i j, A i j * x i * x j = (1 / 2) * ⟨Ax, x⟩` associated to a
real `n × n` matrix `A` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm A x = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := rfl

private lemma contDiff_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadForm A) := by
  unfold quadForm
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma taylorPoly_quadForm_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly 2 (quadForm A) 0 x = quadForm A x := by
  have hcd : ContDiffAt ℝ 2 (quadForm A) 0 :=
    ((contDiff_quadForm A).of_le (nat_le_infty 2)).contDiffAt
  refine taylorPoly_eq_of_ray_poly hcd (fun j ↦ if j = 2 then quadForm A x else 0) fun s ↦ ?_
  have h2_mem : 2 ∈ Finset.range 3 := Finset.mem_range.2 (by norm_num)
  rw [Finset.sum_eq_single 2]
  · simp only [zero_add, sub_zero, ↓reduceIte]
    rw [quadForm_def, quadForm_def]
    change (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (s * x i) * (s * x j) =
      ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) * s ^ 2
    calc (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (s * x i) * (s * x j)
        = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (A i j * x i * x j) * s ^ 2 := by
          refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) * s ^ 2 := by
          simp_rw [← Finset.sum_mul]; ring
  · intro j _ hj; simp only [hj, ↓reduceIte, zero_mul]
  · intro h; exact False.elim (h h2_mem)

private lemma taylorPoly_quadForm_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly 1 (quadForm A) 0 x = 0 := by
  have hcd : ContDiffAt ℝ 1 (quadForm A) 0 :=
    ((contDiff_quadForm A).of_le (nat_le_infty 1)).contDiffAt
  refine taylorPoly_eq_zero_of_isLittleO hcd ?_ x
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |A i j|
  have hC_nn : 0 ≤ C := by positivity
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ C * ‖y - 0‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ C * ‖y - 0‖) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with y hy
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 1), pow_one]
  have hquad_le : |quadForm A y| ≤ C * ‖y - 0‖ ^ 2 := by
    dsimp [quadForm, C]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_zero]
    have hsum_le : |∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j| ≤
        (∑ i : Fin n, ∑ j : Fin n, |A i j|) * ‖y‖ ^ 2 := by
      calc |∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, A i j * y i * y j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * y i * y j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * ‖y‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, mul_assoc]
            have h1 : |y i| ≤ ‖y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
            have h2 : |y j| ≤ ‖y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
            have hprod : |y i| * |y j| ≤ ‖y‖ ^ 2 := by
              rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = (∑ i : Fin n, ∑ j : Fin n, |A i j|) * ‖y‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
    calc (1 / 2 : ℝ) * |∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j|
        ≤ (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, |A i j|) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, |A i j|) * ‖y‖ ^ 2 := by ring
  calc |quadForm A y|
      ≤ C * ‖y - 0‖ ^ 2 := hquad_le
    _ = (C * ‖y - 0‖) * ‖y - 0‖ := by ring
    _ ≤ ε * ‖y - 0‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

private lemma gradient_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadForm A) x =
      WithLp.toLp 2 (fun i : Fin n ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (A i j + A j i) * x j) := by
  suffices h : HasGradientAt (quadForm A)
      (WithLp.toLp 2 (fun i : Fin n ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (A i j + A j i) * x j)) x from
    h.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ (i j : Fin n),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ A i j * y i * y j)
        ((A i j * x j) • EuclideanSpace.proj (𝕜 := ℝ) i +
          (A i j * x i) • EuclideanSpace.proj (𝕜 := ℝ) j) x := fun i j ↦ by
    have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).const_mul (A i j)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x))
    refine h1.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    change A i j * x.ofLp i * v.ofLp j + x.ofLp j * (A i j * v.ofLp i) =
      A i j * x.ofLp j * v.ofLp i + A i j * x.ofLp i * v.ofLp j
    ring
  have hsum_inner : HasFDerivAt
      (∑ i : Fin n, ∑ j : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦ A i j * y i * y j)
      (∑ i : Fin n, ∑ j : Fin n,
        ((A i j * x j) • EuclideanSpace.proj (𝕜 := ℝ) i +
          (A i j * x i) • EuclideanSpace.proj (𝕜 := ℝ) j)) x :=
    HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm i j
  have hsum_raw : HasFDerivAt (quadForm A)
      ((1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        ((A i j * x j) • EuclideanSpace.proj (𝕜 := ℝ) i +
          (A i j * x i) • EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    have hfun : quadForm A = (1 / 2 : ℝ) •
        ∑ i : Fin n, ∑ j : Fin n, fun y : EuclideanSpace ℝ (Fin n) ↦ A i j * y i * y j := by
      ext y
      rw [quadForm_def]
      simp [Finset.sum_apply]
    rw [hfun]
    exact hsum_inner.const_mul (1 / 2 : ℝ)
  refine hsum_raw.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  change (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      (A i j * x j * v i + A i j * x i * v j) =
    ∑ i : Fin n, v i * ((1 / 2 : ℝ) * ∑ j : Fin n, (A i j + A j i) * x j)
  have hswap : (∑ i : Fin n, ∑ j : Fin n, A i j * x i * v j) =
      ∑ i : Fin n, ∑ j : Fin n, A j i * x j * v i :=
    Finset.sum_comm
  have hsum_add : (∑ i : Fin n, ∑ j : Fin n, (A i j * x j * v i + A i j * x i * v j)) =
      ∑ i : Fin n, ∑ j : Fin n, (A i j + A j i) * x j * v i := by
    simp_rw [Finset.sum_add_distrib]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (A i j * x j * v i + A i j * x i * v j)
      = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (A i j + A j i) * x j * v i :=
        congrArg ((1 / 2 : ℝ) * ·) hsum_add
    _ = ∑ i : Fin n, v i * ((1 / 2 : ℝ) * ∑ j : Fin n, (A i j + A j i) * x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Counterexample for Example 1.1(ii) (lines 103–104)**: without symmetry (or
nonsingularity of `A + Aᵀ`), nonsingularity of `A` alone does not ensure that `T^2 f(0)` determines
local minimality of `f(x) = (1/2)⟨Ax, x⟩ + R(x)`. On `EuclideanSpace ℝ (Fin 2)` with
`A = !![0, 1; -1, 0]` (`det A = 1 ≠ 0`) and `R(x) = -(x 0) ^ 4` (`T^2 R(0) ≡ 0`), `T^2 f(0) ≡ 0`
has a local minimum at `0`, whereas `f(x) = -(x 0) ^ 4` does not. -/
theorem exists_counterexample_example1_1_ii_nonsymmetric :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (R : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsUnit A ∧ ContDiff ℝ ∞ R ∧ (∀ x, taylorPoly 2 R 0 x = 0) ∧
      IsLocalMin (taylorPoly 2 (fun x ↦ quadForm A x + R x) 0) 0 ∧
      ¬ IsLocalMin (fun x ↦ quadForm A x + R x) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0) ^ 4
  have hA_det : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (by rw [hA_det]; exact isUnit_one)
  have hR_cd : ContDiff ℝ ∞ R :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 4).neg
  have hR_flat : ∀ x, taylorPoly 2 R 0 x = 0 := fun x ↦ by
    have hfun : R = fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (2 + 1) * (-y 0) := by
      ext y; dsimp [R]; ring
    rw [hfun]
    exact taylorPoly_coord_pow_succ_mul_eq_zero (r := 2) (0 : Fin 2)
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.of_le
        (nat_le_infty 2)).contDiffAt) rfl x
  have hquad0 : ∀ x, quadForm A x = 0 := fun x ↦ by
    simp [quadForm, A, Fin.sum_univ_two]
    ring
  have hf_eq : (fun x ↦ quadForm A x + R x) = R := by
    ext x; rw [hquad0 x, zero_add]
  have hT0 : ∀ x, taylorPoly 2 (fun y ↦ quadForm A y + R y) 0 x = 0 := fun x ↦ by
    rw [hf_eq, hR_flat x]
  refine ⟨A, R, hA_unit, hR_cd, hR_flat, ?_, ?_⟩
  · exact (Filter.eventuallyEq_iff_exists_mem.2
      ⟨Set.univ, univ_mem, fun x _ ↦ hT0 x⟩).isLocalMin_iff.2
      (Filter.Eventually.of_forall fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0))
  · rw [hf_eq]
    intro hmin
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmin
    have hmem : vec2E (δ / 2) 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      refine (norm_vec2E_le (δ / 2) 0).trans_lt ?_
      rw [abs_of_pos (half_pos hδ), abs_zero, add_zero]
      exact half_lt_self hδ
    have hle : R 0 ≤ R (vec2E (δ / 2) 0) := hball hmem
    change -((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 4 ≤ -(vec2E (δ / 2) 0 0) ^ 4 at hle
    simp only [PiLp.zero_apply, vec2E_zero] at hle
    linarith [pow_pos (half_pos hδ) 4]

/-- **Sharp repaired Example 1.1(ii) (lines 103–104)**: for any `n × n` real
matrix `A` whose symmetric part `A + Aᵀ` is nonsingular (`IsUnit (A + Aᵀ)`) and any `C^2`
remainder `R` at `0` with `taylorPoly 2 R 0 = 0`, `f(x) = quadForm A x + R x` has a local minimum
at `0` if and only if `taylorPoly 2 f 0` has a local minimum at `0`. -/
theorem example1_1_ii_of_isUnit_add_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit (A + Aᵀ)) {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR_cd : ContDiffAt ℝ 2 R 0) (hR_flat : ∀ x, taylorPoly 2 R 0 x = 0) :
    IsLocalMin (fun x ↦ quadForm A x + R x) 0 ↔
      IsLocalMin (taylorPoly 2 (fun x ↦ quadForm A x + R x) 0) 0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ quadForm A x + R x
  have hQ2 : ContDiffAt ℝ 2 (quadForm A) 0 :=
    ((contDiff_quadForm A).of_le (nat_le_infty 2)).contDiffAt
  have hf_cd : ContDiffAt ℝ 2 f 0 := hQ2.add hR_cd
  have hT2 : ∀ x, taylorPoly 2 f 0 x = quadForm A x := fun x ↦ by
    dsimp [f]
    rw [taylorPoly_add hQ2 hR_cd x, taylorPoly_quadForm_two A x, hR_flat x, add_zero]
  have hT1 : ∀ x, taylorPoly 1 f 0 x = f 0 := fun x ↦ by
    have hR1 : taylorPoly 1 R 0 x = 0 := by
      have hall := (taylorPoly_eq_zero_iff_of_contDiffAt hR_cd).1 hR_flat
      exact (taylorPoly_eq_zero_iff_of_contDiffAt (hR_cd.of_le (by norm_num))).2
        (fun j hj ↦ hall j (le_trans hj (by norm_num))) x
    have hf0 : f 0 = 0 := by
      have hR0 : R 0 = 0 := by simpa using hR_flat 0
      simp [f, quadForm, hR0]
    rw [hf0]
    dsimp [f]
    rw [taylorPoly_add (((contDiff_quadForm A).of_le (nat_le_infty 1)).contDiffAt)
      (hR_cd.of_le (by norm_num)) x, taylorPoly_quadForm_one A x, hR1, add_zero]
  have hiso : ∀ x, gradient (taylorPoly 2 f 0) x = 0 ↔ x = 0 := fun x ↦ by
    rw [show taylorPoly 2 f 0 = quadForm A from funext hT2, gradient_quadForm A x]
    constructor
    · intro h0
      have hmul : (A + Aᵀ).mulVec x.ofLp = 0 := by
        ext i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0
        simp only [PiLp.zero_apply, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
          false_or] at hi
        simpa [Matrix.mulVec, dotProduct, add_mul] using hi
      have hx_ofLp : x.ofLp = 0 := by
        obtain ⟨U, hU⟩ := hA
        have h1 : (U : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp = 0 := by rwa [hU]
        have hUinv : (U⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          exact_mod_cast U.inv_mul
        have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec x.ofLp) hUinv
        rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, Matrix.one_mulVec] at h2
        exact h2.symm
      ext i
      exact congrFun hx_ofLp i
    · rintro rfl
      ext i
      simp
  exact isLocalMin_iff_isLocalMin_taylorPoly_of_taylorPoly_isolated le_rfl hf_cd hT1 hiso

/-- **Symmetric case of Example 1.1(ii) (lines 103–104)**: for any symmetric
nonsingular `n × n` real matrix `A` (`A.IsSymm` and `IsUnit A`) and any `C^2` remainder `R` at `0`
with `taylorPoly 2 R 0 = 0`, `f(x) = quadForm A x + R x` has a local minimum at `0` if and only
if `taylorPoly 2 f 0` has a local minimum at `0`. -/
theorem example1_1_ii_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) (hA : IsUnit A) {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (hR_cd : ContDiffAt ℝ 2 R 0) (hR_flat : ∀ x, taylorPoly 2 R 0 x = 0) :
    IsLocalMin (fun x ↦ quadForm A x + R x) 0 ↔
      IsLocalMin (taylorPoly 2 (fun x ↦ quadForm A x + R x) 0) 0 := by
  have h2 : A + Aᵀ = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * A := by
    rw [hSymm.eq, ← two_smul ℝ A, smul_mul_assoc, one_mul]
  have h2_unit : IsUnit ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    refine ⟨⟨(2 : ℝ) • 1, (2⁻¹ : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    · ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
  have hunit2 : IsUnit (A + Aᵀ) := by
    rw [h2]
    exact h2_unit.mul hA
  exact example1_1_ii_of_isUnit_add_transpose hunit2 hR_cd hR_flat

/-! ### Example 3.7(i) (Lines 550–563) -/

/-- The coordinate hyperplane `Σ = {(x, y) ∈ ℝ^2 | x = 0}` used in Example 3.7(i). -/
@[expose, nolint defsWithUnderscore]
def coordZeroSet2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = 0}

/-- Definitional unfolding of `coordZeroSet2`. -/
theorem coordZeroSet2_def :
    coordZeroSet2 = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0} := rfl

private lemma infDist_coordZeroSet2 (p : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist p coordZeroSet2 = |p 0| := by
  have hne : coordZeroSet2.Nonempty := ⟨0, by simp [coordZeroSet2]⟩
  refine le_antisymm ?_ ?_
  · have hmem : vec2E 0 (p 1) ∈ coordZeroSet2 := rfl
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_eq_norm]
    have hsub : p - vec2E 0 (p 1) = vec2E (p 0) 0 := by
      ext i; fin_cases i <;> simp [vec2E]
    rw [hsub]
    refine (norm_vec2E_le (p 0) 0).trans_eq ?_
    simp
  · refine (Metric.le_infDist hne).2 fun q hq ↦ ?_
    have hq0 : q 0 = 0 := hq
    rw [dist_eq_norm]
    have h1 := PiLp.norm_apply_le (p - q) (0 : Fin 2)
    simpa [hq0, Real.norm_eq_abs] using h1

/-- Objective function `f(x, y) = x ^ r + x ^ (r + 1) * Real.cauchyFlatExp y` on `ℝ^2` from
Example 3.7(i). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex37iFun (r : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ r + (p 0) ^ (r + 1) * Real.cauchyFlatExp (p 1)

/-- Definitional unfolding of `ex37iFun`. -/
theorem ex37iFun_def (r : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ex37iFun r p = (p 0) ^ r + (p 0) ^ (r + 1) * Real.cauchyFlatExp (p 1) := rfl

private lemma gradient_ex37iFun_zero (r : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (gradient (ex37iFun r) p) 0 =
      (r : ℝ) * (p 0) ^ (r - 1) +
        ((r + 1 : ℕ) : ℝ) * (p 0) ^ r * Real.cauchyFlatExp (p 1) := by
  have hd1 := (hasGradientAt_coord_pow (0 : Fin 2) r p).hasFDerivAt
  have hd2 := (hasGradientAt_coord_pow (0 : Fin 2) (r + 1) p).hasFDerivAt
  have hd3 := (hasGradientAt_cauchyFlatExp_coord (1 : Fin 2) p).hasFDerivAt
  have hsum := hd1.add (hd2.mul hd3)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ r) +
      ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (r + 1)) *
        fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cauchyFlatExp (y 1)) = ex37iFun r := rfl
  rw [hfun] at hsum
  have hgrad : HasGradientAt (ex37iFun r)
      ((((r : ℝ) * (p 0) ^ (r - 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (((p 0) ^ (r + 1) * deriv Real.cauchyFlatExp (p 1)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          (Real.cauchyFlatExp (p 1) * ((r + 1 : ℕ) : ℝ) * (p 0) ^ r) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hsum.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
      inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      Nat.add_sub_cancel]
    ring
  rw [hgrad.gradient]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.reduceEq, ↓reduceIte,
    smul_eq_mul, mul_one, mul_zero]
  ring

/-- **Example 3.7(i) (gradient Łojasiewicz bound, lines 558–562)**: for `r ≥ 1`,
`f(x, y) = x ^ r + x ^ (r + 1) * Real.cauchyFlatExp y`, and `Σ = {(x, y) | x = 0}`, there exists
`c > 0` such that `c * Metric.infDist p Σ ^ (r - 1) ≤ ‖gradient f p‖` near `0 ∈ ℝ^2`. -/
theorem example3_7_i_hasGradientLojasiewicz (r : ℕ) (hr : 1 ≤ r) :
    HasGradientLojasiewicz coordZeroSet2 r (ex37iFun r) 0 := by
  refine ⟨(r : ℝ) / 2, by positivity, 1 / (2 * ((r + 1 : ℕ) : ℝ)), by positivity, fun p hp ↦ ?_⟩
  rw [infDist_coordZeroSet2]
  have hp_norm : ‖p‖ ≤ 1 / (2 * ((r + 1 : ℕ) : ℝ)) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp0_le : |p 0| ≤ 1 / (2 * ((r + 1 : ℕ) : ℝ)) :=
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)) hp_norm
  have hflat_le1 : Real.cauchyFlatExp (p 1) ≤ 1 := by
    have h := Real.cauchyFlatExp_le_factorial_mul_pow 0 (p 1)
    simpa using h
  have hflat_nn : 0 ≤ Real.cauchyFlatExp (p 1) := Real.cauchyFlatExp_nonneg (p 1)
  have hgrad0 := gradient_ex37iFun_zero r p
  have hterm2_le : |((r + 1 : ℕ) : ℝ) * (p 0) ^ r * Real.cauchyFlatExp (p 1)| ≤
      ((r : ℝ) / 2) * |p 0| ^ (r - 1) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)),
      abs_pow, abs_of_nonneg hflat_nn]
    have hpow_eq : |p 0| ^ r = |p 0| * |p 0| ^ (r - 1) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      rw [Nat.succ_sub_one, pow_succ']
    rw [hpow_eq]
    have hcoeff : ((r + 1 : ℕ) : ℝ) * |p 0| * Real.cauchyFlatExp (p 1) ≤ (r : ℝ) / 2 := by
      have h1 : ((r + 1 : ℕ) : ℝ) * |p 0| ≤ 1 / 2 := by
        rw [le_div_iff₀ two_pos]
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ))).1 hp0_le
        linarith
      calc ((r + 1 : ℕ) : ℝ) * |p 0| * Real.cauchyFlatExp (p 1)
          ≤ (1 / 2) * 1 := mul_le_mul h1 hflat_le1 hflat_nn (by norm_num)
        _ = 1 / 2 := mul_one _
        _ ≤ (r : ℝ) / 2 := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
    calc ((r + 1 : ℕ) : ℝ) * (|p 0| * |p 0| ^ (r - 1)) * Real.cauchyFlatExp (p 1)
        = (((r + 1 : ℕ) : ℝ) * |p 0| * Real.cauchyFlatExp (p 1)) * |p 0| ^ (r - 1) := by ring
      _ ≤ ((r : ℝ) / 2) * |p 0| ^ (r - 1) :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg _) _)
  have habs_grad0 : ((r : ℝ) / 2) * |p 0| ^ (r - 1) ≤ |(gradient (ex37iFun r) p) 0| := by
    have hterm1 : |(r : ℝ) * (p 0) ^ (r - 1)| = (r : ℝ) * |p 0| ^ (r - 1) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ)), abs_pow]
    have htri : |(r : ℝ) * (p 0) ^ (r - 1)| ≤
        |(gradient (ex37iFun r) p) 0| +
          |((r + 1 : ℕ) : ℝ) * (p 0) ^ r * Real.cauchyFlatExp (p 1)| := by
      have h1 := abs_add_le ((gradient (ex37iFun r) p) 0)
        (-(((r + 1 : ℕ) : ℝ) * (p 0) ^ r * Real.cauchyFlatExp (p 1)))
      have h2 : (gradient (ex37iFun r) p) 0 +
          -(((r + 1 : ℕ) : ℝ) * (p 0) ^ r * Real.cauchyFlatExp (p 1)) =
          (r : ℝ) * (p 0) ^ (r - 1) := by
        rw [hgrad0]; ring
      rwa [h2, abs_neg] at h1
    linarith
  exact habs_grad0.trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (ex37iFun r) p) 0)

/-- **Example 3.7(i) (constancy of `T^r f` along `Σ = {x = 0}`, line 562)**: for every
`z ∈ coordZeroSet2`, `taylorPoly r (ex37iFun r) z p = (p 0) ^ r`. -/
theorem example3_7_i_taylorPoly_const_on_sigma (r : ℕ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ coordZeroSet2) (p : EuclideanSpace ℝ (Fin 2)) :
    taylorPoly r (ex37iFun r) z p = (p 0) ^ r := by
  have hz0 : z 0 = 0 := hz
  have h1_cd : ContDiffAt ℝ r (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ r) z :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow r).of_le
      (nat_le_infty r)).contDiffAt
  have h2_cd : ContDiffAt ℝ r
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (r + 1) * Real.cauchyFlatExp (y 1)) z :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow (r + 1)).mul
      (contDiff_cauchyFlatExp_comp_coord (1 : Fin 2))).of_le (nat_le_infty r)).contDiffAt
  have hex37i : ex37iFun r = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (y 0) ^ r + (y 0) ^ (r + 1) * Real.cauchyFlatExp (y 1) := rfl
  rw [hex37i, taylorPoly_add h1_cd h2_cd p,
    taylorPoly_coord_pow_succ_mul_eq_zero (r := r) (0 : Fin 2)
      ((contDiff_cauchyFlatExp_comp_coord (1 : Fin 2)).of_le
        (nat_le_infty r)).contDiffAt hz0 p, add_zero]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ r) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - z 0) ^ r := by
    ext y; simp [hz0]
  rw [hfun, taylorPoly_coord_pow_self_eq (r := r) (0 : Fin 2) z p, hz0, sub_zero]

/-- **Example 3.7(i) (local-minimum equivalence, line 563)**: for `r ≥ 1`,
`f(x, y) = x ^ r + x ^ (r + 1) * Real.cauchyFlatExp y` has a local minimum at `(0, 0)` if and only
if `taylorPoly r f (0, 0)` has a local minimum at `(0, 0)`. -/
theorem example3_7_i (r : ℕ) (hr : 1 ≤ r) :
    IsLocalMin (ex37iFun r) 0 ↔ IsLocalMin (taylorPoly r (ex37iFun r) 0) 0 := by
  have hf_cd : ContDiff ℝ ∞ (ex37iFun r) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow r).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow (r + 1)).mul
        (contDiff_cauchyFlatExp_comp_coord (1 : Fin 2)))
  obtain ⟨c, hc, δ, hδ, hgrad⟩ := example3_7_i_hasGradientLojasiewicz r hr
  let V := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ
  have hcrit : {p ∈ V | gradient (ex37iFun r) p = 0} ⊆ coordZeroSet2 := by
    rintro p ⟨hpV, hp_grad⟩
    have hle := hgrad p (Metric.ball_subset_closedBall hpV)
    rw [hp_grad, norm_zero, infDist_coordZeroSet2] at hle
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [Nat.sub_self, pow_zero, mul_one] at hle
      linarith
    · have hp0_pow : |p 0| ^ (r - 1) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hc) (pow_nonneg (abs_nonneg _) _)
      exact abs_eq_zero.1 (eq_zero_of_pow_eq_zero hp0_pow)
  refine isLocalMin_iff_isLocalMin_taylorPoly_of_hasHornLojasiewicz hr Metric.isOpen_ball
    (Metric.mem_ball_self hδ) ((hf_cd.of_le (nat_le_infty r)).contDiffOn) hcrit
    (HasGradientLojasiewicz.hasHornLojasiewicz ⟨c, hc, δ, hδ, hgrad⟩)
    one_pos fun z hz p ↦ ?_
  rw [example3_7_i_taylorPoly_const_on_sigma r hz.1 p,
    example3_7_i_taylorPoly_const_on_sigma r (by simp [coordZeroSet2]) p]

/-! ### Example 3.7(ii) (Lines 565–570) -/

/-- Objective function `f(x, y) = x^3 - 3 x y^k + t Real.cauchyFlatExp y` on `ℝ^2` from
Example 3.7(ii). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ex37iiFun (t : ℝ) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 3 - 3 * (p 0) * (p 1) ^ k + t * Real.cauchyFlatExp (p 1)

/-- Definitional unfolding of `ex37iiFun`. -/
theorem ex37iiFun_def (t : ℝ) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ex37iiFun t k p = (p 0) ^ 3 - 3 * (p 0) * (p 1) ^ k + t * Real.cauchyFlatExp (p 1) := rfl

private lemma contDiff_ex37iiFun (t : ℝ) (k : ℕ) : ContDiff ℝ ∞ (ex37iiFun t k) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 3).sub
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow k))).add
    (contDiff_const.mul (contDiff_cauchyFlatExp_comp_coord (1 : Fin 2)))

/-- **Example 3.7(ii) (Taylor polynomial stabilization, line 569)**: for `k ≥ 3` and every
`r ≥ k + 1`, the `r`-th Taylor polynomial of `f(x, y) = x^3 - 3 x y^k + t R(y)` at `(0, 0)` is
`(x, y) ↦ x^3 - 3 x y^k`. -/
theorem example3_7_ii_taylorPoly (t : ℝ) {k r : ℕ} (hk : 3 ≤ k) (hr : k + 1 ≤ r)
    (p : EuclideanSpace ℝ (Fin 2)) :
    taylorPoly r (ex37iiFun t k) 0 p = (p 0) ^ 3 - 3 * (p 0) * (p 1) ^ k := by
  let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (q 0) ^ 3 - 3 * (q 0) * (q 1) ^ k
  have hP_cd : ContDiff ℝ ∞ P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 3).sub
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow k))
  have hflat_cd : ContDiffAt ℝ r
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cauchyFlatExp (q 1)) 0 :=
    ((contDiff_cauchyFlatExp_comp_coord (1 : Fin 2)).of_le (nat_le_infty r)).contDiffAt
  have hflat_part :
      taylorPoly r (fun q : EuclideanSpace ℝ (Fin 2) ↦ t * Real.cauchyFlatExp (q 1)) 0 p = 0 := by
    rw [taylorPoly_const_smul hflat_cd t p,
      taylorPoly_cauchyFlatExp_comp_coord_eq_zero (1 : Fin 2) rfl p, mul_zero]
  have hP_eq : taylorPoly r P 0 p = P p := by
    refine taylorPoly_eq_of_ray_poly ((hP_cd.of_le (nat_le_infty r)).contDiffAt)
      (fun j ↦ (if j = 3 then (p 0) ^ 3 else 0) -
        (if j = k + 1 then 3 * (p 0) * (p 1) ^ k else 0)) fun s ↦ ?_
    have h3_mem : 3 ∈ Finset.range (r + 1) := Finset.mem_range.2 (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (r + 1) := Finset.mem_range.2 (by omega)
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hterm1 : (∑ j ∈ Finset.range (r + 1), (if j = 3 then (p 0) ^ 3 else 0) * s ^ j) =
        (p 0) ^ 3 * s ^ 3 := by
      rw [Finset.sum_eq_single 3]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h h3_mem)
    have hterm2 : (∑ j ∈ Finset.range (r + 1),
        (if j = k + 1 then 3 * (p 0) * (p 1) ^ k else 0) * s ^ j) =
        3 * (p 0) * (p 1) ^ k * s ^ (k + 1) := by
      rw [Finset.sum_eq_single (k + 1)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h hk1_mem)
    rw [hterm1, hterm2]
    dsimp [P]
    simp [mul_pow, pow_succ']
    ring
  have hex37 : ex37iiFun t k = fun q ↦ P q + t * Real.cauchyFlatExp (q 1) := rfl
  rw [hex37, taylorPoly_add ((hP_cd.of_le (nat_le_infty r)).contDiffAt)
    (((contDiff_const.mul (contDiff_cauchyFlatExp_comp_coord (1 : Fin 2))).of_le
      (nat_le_infty r)).contDiffAt) p,
    hP_eq, hflat_part, add_zero]

private lemma abs_deriv_cauchyFlatExp_le_pow (m : ℕ) :
    ∃ δ > (0 : ℝ), ∀ y : ℝ, |y| ≤ δ → |deriv Real.cauchyFlatExp y| ≤ |y| ^ m := by
  let B : ℝ := 2 * ((m + 2).factorial : ℝ)
  have hB_pos : 0 < B := by positivity
  refine ⟨min 1 (1 / B), lt_min one_pos (div_pos one_pos hB_pos), fun y hy ↦ ?_⟩
  have hy_le1 : |y| ≤ 1 := hy.trans (min_le_left _ _)
  have hy_le_invB : |y| ≤ 1 / B := hy.trans (min_le_right _ _)
  by_cases hy0 : y = 0
  · subst hy0
    have hd0 : deriv Real.cauchyFlatExp 0 = 0 := by
      simp
    rw [hd0, abs_zero]
    positivity
  · have hderiv_eq : deriv Real.cauchyFlatExp y =
        (2 * y⁻¹ ^ 3) * Real.cauchyFlatExp y := by
      have hev : Real.cauchyFlatExp =ᶠ[𝓝 y] fun z : ℝ ↦ Real.exp (-(z ^ 2)⁻¹) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hy0) fun z hz ↦
          Real.cauchyFlatExp_of_ne_zero hz
      have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
        convert hasDerivAt_pow 2 y using 1; ring
      have hinv : HasDerivAt (fun z : ℝ ↦ (z ^ 2)⁻¹) (-(2 * y) / (y ^ 2) ^ 2) y :=
        HasDerivAt.inv hsq (pow_ne_zero 2 hy0)
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 2)⁻¹))
          (Real.exp (-(y ^ 2)⁻¹) * (-(-(2 * y) / (y ^ 2) ^ 2))) y :=
        hinv.neg.exp
      rw [hev.deriv_eq, hexp.deriv, ← Real.cauchyFlatExp_of_ne_zero hy0]
      field_simp [hy0]
    have hflat_bd := Real.cauchyFlatExp_le_factorial_mul_pow (m + 2) y
    have heven : y ^ (2 * (m + 2)) = |y| ^ (2 * (m + 2)) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [heven] at hflat_bd
    have hy_pos : 0 < |y| := abs_pos.2 hy0
    have hB_mul : B * |y| ≤ 1 := by
      calc B * |y| ≤ B * (1 / B) := mul_le_mul_of_nonneg_left hy_le_invB hB_pos.le
        _ = 1 := mul_one_div_cancel hB_pos.ne'
    calc |deriv Real.cauchyFlatExp y|
        = |(2 * y⁻¹ ^ 3) * Real.cauchyFlatExp y| := by rw [hderiv_eq]
      _ = (2 * |y|⁻¹ ^ 3) * Real.cauchyFlatExp y := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, abs_inv,
            abs_of_nonneg (Real.cauchyFlatExp_nonneg y)]
      _ ≤ (2 * |y|⁻¹ ^ 3) * (((m + 2).factorial : ℝ) * |y| ^ (2 * (m + 2))) :=
          mul_le_mul_of_nonneg_left hflat_bd (by positivity)
      _ = (B * |y|) * |y| ^ (2 * m) := by
          have hexp : 2 * (m + 2) = 3 + (1 + 2 * m) := by omega
          dsimp [B]
          rw [hexp, pow_add, pow_add, pow_one, inv_pow]
          field_simp [hy_pos.ne']
      _ ≤ 1 * |y| ^ (2 * m) := mul_le_mul_of_nonneg_right hB_mul (pow_nonneg (abs_nonneg y) _)
      _ = |y| ^ (2 * m) := one_mul _
      _ ≤ |y| ^ m := pow_le_pow_of_le_one (abs_nonneg y) hy_le1 (by omega)

private lemma gradient_ex37iiFun_comps (t : ℝ) (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (gradient (ex37iiFun t k) p) 0 = 3 * ((p 0) ^ 2 - (p 1) ^ k) ∧
      (gradient (ex37iiFun t k) p) 1 =
        -3 * (k : ℝ) * (p 0) * (p 1) ^ (k - 1) + t * deriv Real.cauchyFlatExp (p 1) := by
  have hd_x := (hasGradientAt_coord_pow (0 : Fin 2) 1 p).hasFDerivAt
  have hd_x3 := (hasGradientAt_coord_pow (0 : Fin 2) 3 p).hasFDerivAt
  have hd_yk := (hasGradientAt_coord_pow (1 : Fin 2) k p).hasFDerivAt
  have hd_flat := (hasGradientAt_cauchyFlatExp_coord (1 : Fin 2) p).hasFDerivAt
  have hall := (hd_x3.sub ((hd_x.const_mul (3 : ℝ)).mul hd_yk)).add (hd_flat.const_mul t)
  have hfun : ((fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0) ^ 3) -
      ((fun q ↦ (3 : ℝ) * (q 0) ^ 1) * fun q ↦ (q 1) ^ k)) +
      (fun q ↦ t * Real.cauchyFlatExp (q 1)) = ex37iiFun t k := by
    ext q; dsimp [ex37iiFun]; ring
  rw [hfun] at hall
  have hgrad : HasGradientAt (ex37iiFun t k)
      ((((3 : ℝ) * (p 0) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        ((3 * (p 0)) • (((k : ℝ) * (p 1) ^ (k - 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
          ((p 1) ^ k) • ((3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) +
        (t * deriv Real.cauchyFlatExp (p 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hall.congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_sub_left, inner_smul_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, pow_one]
    ring
  rw [hgrad.gradient]
  constructor
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_sub]
    ring

/-- **Example 3.7(ii) (gradient Łojasiewicz bound, lines 566–568)**: for any `t : ℝ` and `k ≥ 3`,
the function `f(x, y) = x^3 - 3 x y^k + t R(y)` satisfies
`c * ‖p‖ ^ (3 * k / 2 - 1) ≤ ‖gradient f p‖` near `(0, 0) ∈ ℝ^2` for some `c > 0`. -/
theorem example3_7_ii_gradient_bound (t : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ,
        c * ‖p‖ ^ ((3 * (k : ℝ)) / 2 - 1) ≤ ‖gradient (ex37iiFun t k) p‖ := by
  let α : ℝ := (3 * (k : ℝ)) / 2 - 1
  have hk_cast : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_ge2 : (2 : ℝ) ≤ α := by dsimp [α]; linarith
  have hα_gek : (k : ℝ) ≤ α := by dsimp [α]; linarith
  obtain ⟨δ₁, hδ₁, hderiv_bd⟩ := abs_deriv_cauchyFlatExp_le_pow (2 * k)
  let M : ℝ := max 1 |t|
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (min (1 / 2) δ₁) (1 / M)
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) hδ₁) (div_pos one_pos hM)
  let c : ℝ := min ((1 / 2 : ℝ) / (3 : ℝ) ^ α) ((3 / 2 : ℝ) / (2 : ℝ) ^ α)
  have hc : 0 < c := lt_min (div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α))
    (div_pos (by norm_num) (Real.rpow_pos_of_pos two_pos α))
  refine ⟨c, hc, δ, hδ, fun p hp ↦ ?_⟩
  have hp_norm : ‖p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  let x : ℝ := p 0
  let y : ℝ := p 1
  have hx_abs : |x| ≤ δ :=
    le_trans (by simpa [x, Real.norm_eq_abs] using PiLp.norm_apply_le p 0) hp_norm
  have hy_abs : |y| ≤ δ :=
    le_trans (by simpa [y, Real.norm_eq_abs] using PiLp.norm_apply_le p 1) hp_norm
  have hx_le_half : |x| ≤ 1 / 2 := hx_abs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy_le_half : |y| ≤ 1 / 2 := hy_abs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy_le_δ₁ : |y| ≤ δ₁ := hy_abs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy_le_invM : |y| ≤ 1 / M := hy_abs.trans (min_le_right _ _)
  have hp_le_sum : ‖p‖ ≤ |x| + |y| := by
    have hp_eq : p = vec2E x y := by ext i; fin_cases i <;> rfl
    rw [hp_eq]; exact norm_vec2E_le x y
  obtain ⟨hgrad0_eq, hgrad1_eq⟩ := gradient_ex37iiFun_comps t k p
  have hrem_y : |t * deriv Real.cauchyFlatExp y| ≤ |y| ^ (2 * k - 1) := by
    rw [abs_mul]
    have h1 := hderiv_bd y hy_le_δ₁
    have h2 : |t| * |y| ≤ 1 := by
      have hM_le : |t| ≤ M := le_max_right _ _
      calc |t| * |y| ≤ M * (1 / M) := mul_le_mul hM_le hy_le_invM (abs_nonneg y) hM.le
        _ = 1 := mul_one_div_cancel hM.ne'
    have hpow_split : |y| ^ (2 * k) = |y| * |y| ^ (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = 1 + (2 * k - 1) by omega]
      rw [pow_add, pow_one]
    calc |t| * |deriv Real.cauchyFlatExp y|
        ≤ |t| * |y| ^ (2 * k) := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      _ = (|t| * |y|) * |y| ^ (2 * k - 1) := by rw [hpow_split]; ring
      _ ≤ 1 * |y| ^ (2 * k - 1) := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg y) _)
      _ = |y| ^ (2 * k - 1) := one_mul _
  by_cases hnear : |x ^ 2 - y ^ k| < (1 / 2 : ℝ) * max (x ^ 2) (|y| ^ k)
  · have hnear_bounds :
        (1 / 2 : ℝ) * x ^ 2 < y ^ k ∧ x ^ 2 < 2 * |y| ^ k ∧ |y| ^ k ≤ 4 * x ^ 2 := by
      rcases le_total (|y| ^ k) (x ^ 2) with hmax_le | hmax_lt
      · rw [max_eq_left hmax_le] at hnear
        have h1 : x ^ 2 - y ^ k ≤ |x ^ 2 - y ^ k| := le_abs_self _
        have h2 : (1 / 2 : ℝ) * x ^ 2 < y ^ k := by linarith
        have h3 : (1 / 2 : ℝ) * x ^ 2 < |y| ^ k :=
          h2.trans_le (by rw [← abs_pow]; exact le_abs_self _)
        refine ⟨h2, ?_, by nlinarith [sq_nonneg x]⟩
        calc x ^ 2 = 2 * ((1 / 2 : ℝ) * x ^ 2) := by ring
          _ < 2 * |y| ^ k := by linarith
      · rw [max_eq_right hmax_lt] at hnear
        have hdiff1 : x ^ 2 - y ^ k ≤ |x ^ 2 - y ^ k| := le_abs_self _
        have hdiff2 : y ^ k - x ^ 2 ≤ |x ^ 2 - y ^ k| := by rw [abs_sub_comm]; exact le_abs_self _
        have hyk_pos : 0 < y ^ k := by
          by_contra hyk_np; push Not at hyk_np
          have habs_eq : |y| ^ k = -y ^ k := by rw [← abs_pow, abs_of_nonpos hyk_np]
          linarith [sq_nonneg x, pow_nonneg (abs_nonneg y) k]
        have habs_eq : |y| ^ k = y ^ k := by rw [← abs_pow, abs_of_pos hyk_pos]
        exact ⟨by linarith, by linarith, by linarith [sq_nonneg x]⟩
    obtain ⟨hyk_gt, hx2_lt, hyk_le_4x2⟩ := hnear_bounds
    have hx_le_2y : |x| ≤ 2 * |y| := by
      refine le_of_sq_le_sq_nonneg (by positivity) ?_
      have hy_le1 : |y| ≤ 1 := hy_le_half.trans (by norm_num)
      have hyk_le : |y| ^ k ≤ |y| ^ 2 := pow_le_pow_of_le_one (abs_nonneg y) hy_le1 (by omega)
      rw [sq_abs]
      nlinarith [sq_nonneg |y|]
    have hp_le_3y : ‖p‖ ≤ 3 * |y| := by linarith
    have hyk_pos : 0 < y ^ k := lt_of_le_of_lt (by positivity) hyk_gt
    have hy_ne0 : y ≠ 0 := fun hy0 ↦ by simp [hy0, zero_pow (by omega : k ≠ 0)] at hyk_pos
    have hy_abs_pos : 0 < |y| := abs_pos.2 hy_ne0
    have hy_le_2x : |y| ^ ((k : ℝ) / 2) ≤ 2 * |x| := by
      have hyk_rpow : |y| ^ (k : ℝ) ≤ (2 * |x|) ^ (2 : ℝ) := by
        rw [Real.rpow_natCast, show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
        calc |y| ^ k ≤ 4 * x ^ 2 := hyk_le_4x2
          _ = (2 * |x|) ^ 2 := by rw [← sq_abs]; ring
      have hhalf := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg y) _) hyk_rpow
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (abs_nonneg y),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * |x|)] at hhalf
      have he1 : (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) / 2 := by ring
      have he2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [he1, he2, Real.rpow_one] at hhalf
      exact hhalf
    have hy_alpha_le : |y| ^ α ≤ 2 * |x| * |y| ^ (k - 1) := by
      have hα_split : α = (k : ℝ) / 2 + ((k - 1 : ℕ) : ℝ) := by
        dsimp [α]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hα_split, Real.rpow_add hy_abs_pos, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right hy_le_2x (pow_nonneg (abs_nonneg y) _)
    have hy_2k1_le : |y| ^ (2 * k - 1) ≤ |y| ^ α := by
      have hy_le1 : |y| ≤ 1 := hy_le_half.trans (by norm_num)
      have hα_le : α ≤ ((2 * k - 1 : ℕ) : ℝ) := by
        dsimp [α]; rw [Nat.cast_sub (by omega)]; push_cast; linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg y) hy_le1 hα_pos.le hα_le
    have hgrad1_ge : (1 / 2 : ℝ) * |y| ^ α ≤ |(gradient (ex37iiFun t k) p) 1| := by
      have htri : |-3 * (k : ℝ) * x * y ^ (k - 1)| ≤
          |(gradient (ex37iiFun t k) p) 1| + |t * deriv Real.cauchyFlatExp y| := by
        have h1 := abs_add_le ((gradient (ex37iiFun t k) p) 1)
          (-(t * deriv Real.cauchyFlatExp y))
        have h2 : (gradient (ex37iiFun t k) p) 1 + -(t * deriv Real.cauchyFlatExp y) =
            -3 * (k : ℝ) * x * y ^ (k - 1) := by
          change (gradient (ex37iiFun t k) p) 1 + -(t * deriv Real.cauchyFlatExp (p 1)) =
            -3 * (k : ℝ) * (p 0) * (p 1) ^ (k - 1)
          rw [hgrad1_eq]; ring
        rwa [h2, abs_neg] at h1
      have hmain : |-3 * (k : ℝ) * x * y ^ (k - 1)| = 3 * (k : ℝ) * |x| * |y| ^ (k - 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)), abs_pow]
      have h3k : (3 / 2 : ℝ) * |y| ^ α ≤ 3 * (k : ℝ) * |x| * |y| ^ (k - 1) := by
        have hxy_nn : 0 ≤ |x| * |y| ^ (k - 1) :=
          mul_nonneg (abs_nonneg x) (pow_nonneg (abs_nonneg y) (k - 1))
        calc (3 / 2 : ℝ) * |y| ^ α
            ≤ (3 / 2 : ℝ) * (2 * |x| * |y| ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hy_alpha_le (by norm_num)
          _ = 3 * (|x| * |y| ^ (k - 1)) := by ring
          _ ≤ (k : ℝ) * (|x| * |y| ^ (k - 1)) := mul_le_mul_of_nonneg_right hk_cast hxy_nn
          _ ≤ 3 * (k : ℝ) * |x| * |y| ^ (k - 1) := by nlinarith
      linarith
    have hp_rpow : ‖p‖ ^ α ≤ (3 : ℝ) ^ α * |y| ^ α := by
      calc ‖p‖ ^ α ≤ (3 * |y|) ^ α := Real.rpow_le_rpow (norm_nonneg p) hp_le_3y hα_pos.le
        _ = (3 : ℝ) ^ α * |y| ^ α := Real.mul_rpow (by norm_num) (abs_nonneg y)
    have hc_le : c ≤ (1 / 2 : ℝ) / (3 : ℝ) ^ α := min_le_left _ _
    calc c * ‖p‖ ^ α
        ≤ ((1 / 2 : ℝ) / (3 : ℝ) ^ α) * ((3 : ℝ) ^ α * |y| ^ α) :=
          mul_le_mul hc_le hp_rpow (Real.rpow_nonneg (norm_nonneg p) α) (by positivity)
      _ = (1 / 2 : ℝ) * |y| ^ α := by
          field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α).ne']
      _ ≤ |(gradient (ex37iiFun t k) p) 1| := hgrad1_ge
      _ ≤ ‖gradient (ex37iiFun t k) p‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (ex37iiFun t k) p) 1
  · push Not at hnear
    have hgrad0 : (3 / 2 : ℝ) * max (x ^ 2) (|y| ^ k) ≤ ‖gradient (ex37iiFun t k) p‖ := by
      have h1 : (3 / 2 : ℝ) * max (x ^ 2) (|y| ^ k) ≤ |(gradient (ex37iiFun t k) p) 0| := by
        change (3 / 2 : ℝ) * max ((p 0) ^ 2) (|p 1| ^ k) ≤ |(gradient (ex37iiFun t k) p) 0|
        rw [hgrad0_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      exact h1.trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (ex37iiFun t k) p) 0)
    by_cases hxy : x ^ 2 ≤ |y| ^ k
    · have hmax : max (x ^ 2) (|y| ^ k) = |y| ^ k := max_eq_right hxy
      have hx_le_y : |x| ≤ |y| := by
        refine le_of_sq_le_sq_nonneg (abs_nonneg y) ?_
        have hy_le1 : |y| ≤ 1 := hy_le_half.trans (by norm_num)
        rw [sq_abs]
        exact hxy.trans (pow_le_pow_of_le_one (abs_nonneg y) hy_le1 (by omega))
      have hp_le_2y : ‖p‖ ≤ 2 * |y| := by linarith
      have hy_le1 : |y| ≤ 1 := hy_le_half.trans (by norm_num)
      have hp_rpow : ‖p‖ ^ α ≤ (2 : ℝ) ^ α * |y| ^ k := by
        calc ‖p‖ ^ α ≤ (2 * |y|) ^ α := Real.rpow_le_rpow (norm_nonneg p) hp_le_2y hα_pos.le
          _ = (2 : ℝ) ^ α * |y| ^ α := Real.mul_rpow two_pos.le (abs_nonneg y)
          _ ≤ (2 : ℝ) ^ α * |y| ^ (k : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg y) hy_le1 (by positivity) hα_gek)
                (Real.rpow_nonneg two_pos.le α)
          _ = (2 : ℝ) ^ α * |y| ^ k := by rw [Real.rpow_natCast]
      have hc_le : c ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ α := min_le_right _ _
      rw [hmax] at hgrad0
      calc c * ‖p‖ ^ α
          ≤ ((3 / 2 : ℝ) / (2 : ℝ) ^ α) * ((2 : ℝ) ^ α * |y| ^ k) :=
            mul_le_mul hc_le hp_rpow (Real.rpow_nonneg (norm_nonneg p) α) (by positivity)
        _ = (3 / 2 : ℝ) * |y| ^ k := by
            field_simp [(Real.rpow_pos_of_pos two_pos α).ne']
        _ ≤ ‖gradient (ex37iiFun t k) p‖ := hgrad0
    · push Not at hxy
      have hmax : max (x ^ 2) (|y| ^ k) = x ^ 2 := max_eq_left hxy.le
      have hx_le1 : |x| ≤ 1 := hx_le_half.trans (by norm_num)
      have hy_le_xrpow : |y| ≤ |x| ^ (2 / (k : ℝ)) := by
        have hyk_rpow : |y| ^ (k : ℝ) ≤ |x| ^ (2 : ℝ) := by
          rw [Real.rpow_natCast, show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]
          exact hxy.le
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg y) _) hyk_rpow
          (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rw [← Real.rpow_mul (abs_nonneg y), ← Real.rpow_mul (abs_nonneg x)] at hroot
        have he1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel (by positivity)
        have he2 : (2 : ℝ) * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
        rw [he1, he2, Real.rpow_one] at hroot
        exact hroot
      have hx_le_xrpow : |x| ≤ |x| ^ (2 / (k : ℝ)) := by
        have h2k_le1 : 2 / (k : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        calc |x| = |x| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |x| ^ (2 / (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx_le1 (by positivity) h2k_le1
      have hp_le_2xrpow : ‖p‖ ≤ 2 * |x| ^ (2 / (k : ℝ)) := by linarith
      have hp_rpow : ‖p‖ ^ α ≤ (2 : ℝ) ^ α * x ^ 2 := by
        have hexp_ge2 : (2 : ℝ) ≤ (2 / (k : ℝ)) * α := by
          have h1 : (2 / (k : ℝ)) * α = 3 - 2 / (k : ℝ) := by
            dsimp [α]; field_simp [(by positivity : (k : ℝ) ≠ 0)]
          have h2 : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        calc ‖p‖ ^ α
            ≤ (2 * |x| ^ (2 / (k : ℝ))) ^ α :=
              Real.rpow_le_rpow (norm_nonneg p) hp_le_2xrpow hα_pos.le
          _ = (2 : ℝ) ^ α * (|x| ^ (2 / (k : ℝ))) ^ α :=
              Real.mul_rpow two_pos.le (Real.rpow_nonneg (abs_nonneg x) _)
          _ = (2 : ℝ) ^ α * |x| ^ ((2 / (k : ℝ)) * α) := by
              rw [← Real.rpow_mul (abs_nonneg x)]
          _ ≤ (2 : ℝ) ^ α * |x| ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx_le1 (by norm_num) hexp_ge2)
                (Real.rpow_nonneg two_pos.le α)
          _ = (2 : ℝ) ^ α * x ^ 2 := by
              rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, sq_abs]
      have hc_le : c ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ α := min_le_right _ _
      rw [hmax] at hgrad0
      calc c * ‖p‖ ^ α
          ≤ ((3 / 2 : ℝ) / (2 : ℝ) ^ α) * ((2 : ℝ) ^ α * x ^ 2) :=
            mul_le_mul hc_le hp_rpow (Real.rpow_nonneg (norm_nonneg p) α) (by positivity)
        _ = (3 / 2 : ℝ) * x ^ 2 := by
            field_simp [(Real.rpow_pos_of_pos two_pos α).ne']
        _ ≤ ‖gradient (ex37iiFun t k) p‖ := hgrad0

/-- **Example 3.7(ii) (non-minimality via Corollary 3.5, lines 569–570)**: for every `t : ℝ` and
`k ≥ 3`, `f(x, y) = x^3 - 3 x y^k + t R(y)` does not have a local minimum at `(0, 0)`. -/
theorem example3_7_ii_not_isLocalMin (t : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsLocalMin (ex37iiFun t k) 0 := by
  let r : ℕ := 2 * k
  have hr : k + 1 ≤ r := by omega
  have hT_not_min : ¬ IsLocalMin (taylorPoly r (ex37iiFun t k) 0) 0 := by
    intro hminT
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hminT
    set s : ℝ := min (1 / 2) (δ / 4)
    have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
    have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let p : EuclideanSpace ℝ (Fin 2) := vec2E (s ^ k) (s ^ 2)
    have hp_mem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsk : s ^ k ≤ s :=
        (pow_le_pow_of_le_one hs_pos.le hs_lt1.le (by omega : 1 ≤ k)).trans_eq (pow_one s)
      have hs2 : s ^ 2 ≤ s :=
        (pow_le_pow_of_le_one hs_pos.le hs_lt1.le (by norm_num : 1 ≤ 2)).trans_eq (pow_one s)
      calc ‖p‖ ≤ |s ^ k| + |s ^ 2| := norm_vec2E_le _ _
        _ = s ^ k + s ^ 2 := by
            rw [abs_of_pos (pow_pos hs_pos k), abs_of_pos (pow_pos hs_pos 2)]
        _ ≤ s + s := add_le_add hsk hs2
        _ ≤ δ / 4 + δ / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ < δ := by linarith
    have hle : taylorPoly r (ex37iiFun t k) 0 0 ≤ taylorPoly r (ex37iiFun t k) 0 p := hball hp_mem
    rw [example3_7_ii_taylorPoly t hk hr 0, example3_7_ii_taylorPoly t hk hr p] at hle
    change (0 : ℝ) ^ 3 - 3 * 0 * (0 : ℝ) ^ k ≤ (s ^ k) ^ 3 - 3 * (s ^ k) * (s ^ 2) ^ k at hle
    have h0 : (0 : ℝ) ^ 3 - 3 * 0 * (0 : ℝ) ^ k = 0 := by norm_num
    have hpow1 : (s ^ k) ^ 3 = s ^ (3 * k) := by rw [← pow_mul, mul_comm]
    have hpow2 : 3 * s ^ k * (s ^ 2) ^ k = 3 * s ^ (3 * k) := by
      rw [← pow_mul, mul_assoc, ← pow_add, show k + 2 * k = 3 * k by ring]
    rw [h0, hpow1, hpow2] at hle
    linarith [pow_pos hs_pos (3 * k)]
  obtain ⟨c, hc, δ, hδ, hgrad⟩ := example3_7_ii_gradient_bound t hk
  have hiff := isLocalMin_iff_isLocalMin_taylorPoly_singleton (xBar := 0) (by omega : 1 ≤ r)
    (((contDiff_ex37iiFun t k).of_le (nat_le_infty r)).contDiffAt)
    ⟨c, hc, min δ 1, lt_min hδ one_pos, 1, one_pos, fun p hp _ ↦ ?_⟩
  · exact fun hmin ↦ hT_not_min (hiff.1 hmin)
  · have hp_δ : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hp
    have hp_le1 : ‖p‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        Metric.closedBall_subset_closedBall (min_le_right _ _) hp
    have hexp_le : ((r - 1 : ℕ) : ℝ) ≥ (3 * (k : ℝ)) / 2 - 1 := by
      have hk_cast : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr_cast : ((r - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        dsimp [r]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have hpow_le : ‖p‖ ^ (r - 1) ≤ ‖p‖ ^ ((3 * (k : ℝ)) / 2 - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg p) hp_le1
        (by have hk_cast : (3 : ℝ) ≤ (k : ℝ) := mod_cast hk; linarith) hexp_le
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left hpow_le hc.le).trans (hgrad p hp_δ)

end Papers.arxiv_2602_13965
