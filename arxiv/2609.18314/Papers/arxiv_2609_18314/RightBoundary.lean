module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_18314.RescaledDynamics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Right Phase Boundary: Stein Contraction, Local Attraction, and Spike Cessation

Formalization of the Stein Lyapunov norm, nonlinear Taylor remainder bound, perturbed contraction
transfer, local fixed-point attraction, eventual Edge-of-Stability spike cessation, and the
small-`δ` boundary-curve expansion from *Beyond Quadratic Loss: The Stability Phase Diagram of
Adam* (`arXiv:2609.18314v2`).

## Main declarations

- `Papers.arxiv_2609_18314.steinQuadNorm`,
  `Papers.arxiv_2609_18314.steinQuadNorm_nonneg`,
  `Papers.arxiv_2609_18314.steinQuadNorm_add_le`,
  `Papers.arxiv_2609_18314.exists_steinQuadNorm_data`.
- `Papers.arxiv_2609_18314.abs_powerLawCubic_taylor_error`,
  `Papers.arxiv_2609_18314.geometric_convolution_tendsto_zero`,
  `Papers.arxiv_2609_18314.linear_recurrence_bound`.
- `Papers.arxiv_2609_18314.adam_rightBoundary_spike_cessation_of_tendsto`,
  `Papers.arxiv_2609_18314.adam_rightBoundary_local_attraction_and_spike_cessation`.
- `Papers.arxiv_2609_18314.rightBoundaryCurve_eq_iff`,
  `Papers.arxiv_2609_18314.rightBoundaryCurve_taylor_isBigO`,
  `Papers.arxiv_2609_18314.witness_rightBoundary_rational_stable_and_unstable`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{thm:right-boundary}` and `\label{proof:right-boundary}`:
  `adam_rightBoundary_local_attraction_and_spike_cessation`,
  `adam_rightBoundary_spike_cessation_of_tendsto`,
  `exists_steinQuadNorm_data`, `abs_powerLawCubic_taylor_error`.
- Phase-boundary curve `γ_R(δ, n) = 1 - (1 - δ)^{2(n-2)/n} = (2(n-2)/n) δ + O(δ^2)` (Eq. (184)):
  `rightBoundaryCurve_eq_iff`, `rightBoundaryCurve_taylor_isBigO`,
  `witness_rightBoundary_rational_stable_and_unstable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Asymptotics Filter Topology
open scoped Matrix

/-! ### Stein Lyapunov quadratic norm and nonlinear Taylor error bound -/

/-- Quadratic vector norm `√(zᵀ P z)` associated with a `2 × 2` real matrix `P`. -/
noncomputable def steinQuadNorm (P : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (z ⬝ᵥ (P *ᵥ z))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.steinQuadNorm`. -/
theorem steinQuadNorm_def (P : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    steinQuadNorm P z = Real.sqrt (z ⬝ᵥ (P *ᵥ z)) := by rfl

/-- Nonnegativity of `steinQuadNorm P z`. -/
theorem steinQuadNorm_nonneg (P : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    0 ≤ steinQuadNorm P z := by
  rw [steinQuadNorm_def]
  exact Real.sqrt_nonneg _

private lemma dotProduct_mulVec_cauchy {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (u v : Fin 2 → ℝ) :
    u ⬝ᵥ (P *ᵥ v) ≤ steinQuadNorm P u * steinQuadNorm P v := by
  have hsymm : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hsymm_dot : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := by
    calc v ⬝ᵥ (P *ᵥ u) = (v ᵥ* P) ⬝ᵥ u := Matrix.dotProduct_mulVec v P u
      _ = (Pᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ v) ⬝ᵥ u := by rw [hsymm]
      _ = u ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
  have hpoly : ∀ t : ℝ,
      0 ≤ t ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * t * (u ⬝ᵥ (P *ᵥ v)) + v ⬝ᵥ (P *ᵥ v) := by
    intro t
    have hnn : 0 ≤ (t • u + v) ⬝ᵥ (P *ᵥ (t • u + v)) :=
      hP.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    have hexp : (t • u + v) ⬝ᵥ (P *ᵥ (t • u + v)) =
        t ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * t * (u ⬝ᵥ (P *ᵥ v)) + v ⬝ᵥ (P *ᵥ v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hsymm_dot]
      simp only [smul_eq_mul]; ring
    linarith
  have hdisc : (u ⬝ᵥ (P *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (P *ᵥ u)) * (v ⬝ᵥ (P *ᵥ v)) := by
    by_cases hu0 : u ⬝ᵥ (P *ᵥ u) = 0
    · by_contra! hgt
      have huv_ne : u ⬝ᵥ (P *ᵥ v) ≠ 0 := by
        intro h0; rw [h0, hu0] at hgt; norm_num at hgt
      have hbad := hpoly (-(v ⬝ᵥ (P *ᵥ v) + 1) / (2 * (u ⬝ᵥ (P *ᵥ v))))
      rw [hu0] at hbad
      have hcalc : (-(v ⬝ᵥ (P *ᵥ v) + 1) / (2 * (u ⬝ᵥ (P *ᵥ v)))) ^ 2 * 0 +
          2 * (-(v ⬝ᵥ (P *ᵥ v) + 1) / (2 * (u ⬝ᵥ (P *ᵥ v)))) * (u ⬝ᵥ (P *ᵥ v)) +
          v ⬝ᵥ (P *ᵥ v) = -1 := by field_simp [huv_ne]; ring
      linarith
    · have hu_pos : 0 < u ⬝ᵥ (P *ᵥ u) :=
        lt_of_le_of_ne (hP.posSemidef.dotProduct_mulVec_nonneg u) (Ne.symm hu0)
      have hbad := hpoly (-(u ⬝ᵥ (P *ᵥ v)) / (u ⬝ᵥ (P *ᵥ u)))
      have hmul := mul_le_mul_of_nonneg_left hbad hu_pos.le
      have hcalc : (u ⬝ᵥ (P *ᵥ u)) * ((-(u ⬝ᵥ (P *ᵥ v)) / (u ⬝ᵥ (P *ᵥ u))) ^ 2 *
          (u ⬝ᵥ (P *ᵥ u)) + 2 * (-(u ⬝ᵥ (P *ᵥ v)) / (u ⬝ᵥ (P *ᵥ u))) * (u ⬝ᵥ (P *ᵥ v)) +
          v ⬝ᵥ (P *ᵥ v)) =
          (u ⬝ᵥ (P *ᵥ u)) * (v ⬝ᵥ (P *ᵥ v)) - (u ⬝ᵥ (P *ᵥ v)) ^ 2 := by
        field_simp [hu_pos.ne']; ring
      linarith
  rw [steinQuadNorm_def, steinQuadNorm_def]
  calc u ⬝ᵥ (P *ᵥ v) ≤ |u ⬝ᵥ (P *ᵥ v)| := le_abs_self _
    _ = Real.sqrt ((u ⬝ᵥ (P *ᵥ v)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((u ⬝ᵥ (P *ᵥ u)) * (v ⬝ᵥ (P *ᵥ v))) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) :=
        Real.sqrt_mul (hP.posSemidef.dotProduct_mulVec_nonneg u) _

/-- Triangle inequality for `steinQuadNorm P` when `P` is symmetric positive definite. -/
theorem steinQuadNorm_add_le {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (u v : Fin 2 → ℝ) :
    steinQuadNorm P (u + v) ≤ steinQuadNorm P u + steinQuadNorm P v := by
  have hsymm : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hsymm_dot : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := by
    calc v ⬝ᵥ (P *ᵥ u) = (v ᵥ* P) ⬝ᵥ u := Matrix.dotProduct_mulVec v P u
      _ = (Pᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ v) ⬝ᵥ u := by rw [hsymm]
      _ = u ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
  have hsq_le : (u + v) ⬝ᵥ (P *ᵥ (u + v)) ≤ (steinQuadNorm P u + steinQuadNorm P v) ^ 2 := by
    have hexp : (u + v) ⬝ᵥ (P *ᵥ (u + v)) =
        u ⬝ᵥ (P *ᵥ u) + 2 * (u ⬝ᵥ (P *ᵥ v)) + v ⬝ᵥ (P *ᵥ v) := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsymm_dot]; ring
    have hcauchy := dotProduct_mulVec_cauchy hP u v
    have hsu : steinQuadNorm P u ^ 2 = u ⬝ᵥ (P *ᵥ u) := by
      rw [steinQuadNorm_def]; exact Real.sq_sqrt (hP.posSemidef.dotProduct_mulVec_nonneg u)
    have hsv : steinQuadNorm P v ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
      rw [steinQuadNorm_def]; exact Real.sq_sqrt (hP.posSemidef.dotProduct_mulVec_nonneg v)
    nlinarith
  rw [steinQuadNorm_def]
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (steinQuadNorm_nonneg P u) (steinQuadNorm_nonneg P v), hsq_le⟩

/-- Existence of a symmetric positive-definite Stein matrix `P`, norm-equivalence bounds
`0 < α ≤ β`, and strict contraction factor `ρ₀ ∈ [0, 1)` for any Schur-stable `2 × 2` real
matrix `A`. -/
theorem exists_steinQuadNorm_data {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSchurStable) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (α β ρ₀ : ℝ),
      P.PosDef ∧ 0 < α ∧ α ≤ β ∧ 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧
      (∀ z : Fin 2 → ℝ, Real.sqrt α * Real.sqrt (z ⬝ᵥ z) ≤ steinQuadNorm P z ∧
        steinQuadNorm P z ≤ Real.sqrt β * Real.sqrt (z ⬝ᵥ z)) ∧
      (∀ z : Fin 2 → ℝ, steinQuadNorm P (A *ᵥ z) ≤ ρ₀ * steinQuadNorm P z) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.steinSeries A 1
  have hP : P.PosDef := hA.posDef_steinSeries Matrix.PosDef.one
  have hPQ : Matrix.steinLinearMap A P = 1 := hA.steinLinearMap_steinSeries 1
  have hnorm_sq : ∀ z : Fin 2 → ℝ,
      ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = z ⬝ᵥ z := fun z ↦ by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)
  obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  have hα : ∀ z : Fin 2 → ℝ, α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := fun z ↦ by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 z)).1
  have hβ : ∀ z : Fin 2 → ℝ, z ⬝ᵥ (P *ᵥ z) ≤ β * (z ⬝ᵥ z) := fun z ↦ by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 z)).2
  have hαβ : α ≤ β := by
    have h1 := hα (fun _ ↦ 1); have h2 := hβ (fun _ ↦ 1)
    have hdot : (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by simp [dotProduct]
    rw [hdot] at h1 h2; linarith
  let r : ℝ := 1 - β⁻¹
  have hr_nn : 0 ≤ r := by
    let e : Fin 2 → ℝ := Pi.single 0 1
    have hdiff := Matrix.dotProduct_steinLinearMap_mulVec A P e
    rw [hPQ, Matrix.one_mulVec] at hdiff
    have h0 : 0 ≤ (A *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ e)) :=
      hP.posSemidef.dotProduct_mulVec_nonneg (A *ᵥ e)
    have he_dot : e ⬝ᵥ e = 1 := by simp [e, dotProduct]
    have hle := hβ e; rw [he_dot, mul_one] at hle
    dsimp [r]; rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)
  have hr_lt : r < 1 := sub_lt_self 1 (inv_pos.mpr hβ_pos)
  refine ⟨P, α, β, Real.sqrt r, hP, hα_pos, hαβ, Real.sqrt_nonneg r,
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr_lt), fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [steinQuadNorm_def]
    exact ⟨by rw [← Real.sqrt_mul hα_pos.le]; exact Real.sqrt_le_sqrt (hα z),
      by rw [← Real.sqrt_mul hβ_pos.le]; exact Real.sqrt_le_sqrt (hβ z)⟩
  · have hdiff := Matrix.dotProduct_steinLinearMap_mulVec A P z
    rw [hPQ, Matrix.one_mulVec] at hdiff
    have hmz : β⁻¹ * (z ⬝ᵥ (P *ᵥ z)) ≤ z ⬝ᵥ z := by
      have h1 := mul_le_mul_of_nonneg_left (hβ z) (inv_nonneg.mpr hβ_pos.le)
      have hcancel : β⁻¹ * (β * (z ⬝ᵥ z)) = z ⬝ᵥ z := by field_simp [hβ_pos.ne']
      linarith
    have hstep : (A *ᵥ z) ⬝ᵥ (P *ᵥ (A *ᵥ z)) ≤ r * (z ⬝ᵥ (P *ᵥ z)) := by dsimp [r]; linarith
    rw [steinQuadNorm_def, steinQuadNorm_def, ← Real.sqrt_mul hr_nn]
    exact Real.sqrt_le_sqrt hstep

/-- Quadratic Taylor remainder bound for `u ↦ |u|^{n-2} u` (`2 < n`) on the ball
`|y - yStar| ≤ |yStar| / 2` around any `yStar ≠ 0`. -/
theorem abs_powerLawCubic_taylor_error {n yStar y : ℝ} (hn : 2 < n)
    (hyStar : yStar ≠ 0) (hy : |y - yStar| ≤ |yStar| / 2) :
    |(|y| ^ (n - 2) * y - |yStar| ^ (n - 2) * yStar -
        (n - 1) * |yStar| ^ (n - 2) * (y - yStar))| ≤
      (n - 1) * (n - 2) * max ((|yStar| / 2) ^ (n - 3)) ((2 * |yStar|) ^ (n - 3)) *
        (y - yStar) ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ |u| ^ (n - 2) * u
  let df : ℝ → ℝ := fun u ↦ (n - 1) * |u| ^ (n - 2)
  let K : ℝ := max ((|yStar| / 2) ^ (n - 3)) ((2 * |yStar|) ^ (n - 3))
  have hK_nn : 0 ≤ K := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hdf : ∀ u : ℝ, u ≠ 0 → HasDerivAt f (df u) u := by
    intro u hu
    rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
    · have hpow := (Real.hasDerivAt_rpow_const (x := -u) (p := n - 1)
        (Or.inr (by linarith))).comp u (hasDerivAt_neg u)
      have hderiv_eq : (n - 1) * (-u) ^ (n - 1 - 1) * (-1) = -df u := by
        dsimp [df]; rw [abs_of_neg hu_neg]; ring_nf
      rw [hderiv_eq] at hpow
      have hneg := hpow.neg; simp only [neg_neg] at hneg
      refine hneg.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hu_neg] with w hw
      dsimp [f]; rw [abs_of_neg hw]
      have hw1 : (-w) ^ (n - 1) = (-w) ^ (n - 2) * (-w) := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hw), Real.rpow_one]
      change (-w) ^ (n - 2) * w = -((-w) ^ (n - 1))
      linear_combination hw1
    · have hpow := Real.hasDerivAt_rpow_const (x := u) (p := n - 1) (Or.inr (by linarith))
      have hderiv_eq : (n - 1) * u ^ (n - 1 - 1) = df u := by
        dsimp [df]; rw [abs_of_pos hu_pos]; ring_nf
      rw [hderiv_eq] at hpow
      refine hpow.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hu_pos] with w hw
      dsimp [f]; rw [abs_of_pos hw]
      have hw1 : w ^ (n - 1) = w ^ (n - 2) * w := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hw, Real.rpow_one]
      exact hw1.symm
  by_cases hy_eq : y = yStar
  · subst hy_eq
    simp only [sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, le_refl]
  · have hseg_ne : ∀ ξ ∈ Set.uIcc yStar y, ξ ≠ 0 := by
      intro ξ hξ h0; rw [h0] at hξ
      have hdist : |yStar| ≤ |y - yStar| := by
        rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos h1, abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg h2, abs_of_nonpos (by linarith)]; linarith
      linarith [abs_pos.mpr hyStar]
    have hcont1 : ContinuousOn f (Set.uIcc yStar y) := fun ξ hξ ↦
      (hdf ξ (hseg_ne ξ hξ)).continuousAt.continuousWithinAt
    have hderiv1 : ∀ ξ ∈ Set.Ioo (min yStar y) (max yStar y), HasDerivAt f (df ξ) ξ :=
      fun ξ hξ ↦ hdf ξ (hseg_ne ξ (Set.Ioo_subset_Icc_self hξ))
    have hmin_lt : min yStar y < max yStar y := by
      rcases lt_or_gt_of_ne hy_eq with hlt | hgt
      · rwa [min_eq_right hlt.le, max_eq_left hlt.le]
      · rwa [min_eq_left hgt.le, max_eq_right hgt.le]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f df hmin_lt hcont1 hderiv1
    have hsub1 : f y - f yStar = df ξ * (y - yStar) := by
      rcases lt_or_gt_of_ne hy_eq with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ_eq
        linarith [(eq_div_iff (sub_ne_zero.mpr (Ne.symm hy_eq))).mp hξ_eq]
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hξ_eq
        linarith [(eq_div_iff (sub_ne_zero.mpr hy_eq)).mp hξ_eq]
    have hderiv2 : ∀ ζ : ℝ, ζ ≠ 0 →
        HasDerivAt df ((n - 1) * (n - 2) * |ζ| ^ (n - 3) * (if 0 < ζ then 1 else -1)) ζ := by
      intro ζ hζ
      rcases lt_or_gt_of_ne hζ with hζ_neg | hζ_pos
      · have hpow := ((Real.hasDerivAt_rpow_const (x := -ζ) (p := n - 2)
          (Or.inl (neg_ne_zero.mpr hζ))).comp ζ (hasDerivAt_neg ζ)).const_mul (n - 1)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hζ_neg.le), abs_of_neg hζ_neg]
        have hdeq : (n - 1) * ((n - 2) * (-ζ) ^ (n - 2 - 1) * (-1)) =
            (n - 1) * (n - 2) * (-ζ) ^ (n - 3) * -1 := by ring_nf
        rw [hdeq] at hpow
        refine hpow.congr_of_eventuallyEq ?_
        filter_upwards [eventually_lt_nhds hζ_neg] with w hw
        dsimp [df]; rw [abs_of_neg hw]
      · have hpow := (Real.hasDerivAt_rpow_const (x := ζ) (p := n - 2)
          (Or.inl hζ)).const_mul (n - 1)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hζ_pos h, abs_of_pos hζ_pos]
        have hdeq : (n - 1) * ((n - 2) * ζ ^ (n - 2 - 1)) =
            (n - 1) * (n - 2) * ζ ^ (n - 3) * 1 := by ring_nf
        rw [hdeq] at hpow
        refine hpow.congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hζ_pos] with w hw
        dsimp [df]; rw [abs_of_pos hw]
    have hξ_dist : |ξ - yStar| ≤ |y - yStar| := by
      rcases hξ_mem with ⟨hlo, hhi⟩; rw [abs_le]
      rcases le_total yStar y with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; exact ⟨by linarith, by linarith⟩
    have hbound_df : |df ξ - df yStar| ≤ (n - 1) * (n - 2) * K * |y - yStar| := by
      by_cases hξy : ξ = yStar
      · subst hξy; simp only [sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hK_nn)
          (abs_nonneg _)
      · have hseg2 : ∀ ζ ∈ Set.uIcc yStar ξ, ζ ≠ 0 := fun ζ hζ ↦
          hseg_ne ζ (Set.uIcc_subset_uIcc_left (Set.Ioo_subset_Icc_self hξ_mem) hζ)
        have hcont2 : ContinuousOn df (Set.uIcc yStar ξ) := fun ζ hζ ↦
          (hderiv2 ζ (hseg2 ζ hζ)).continuousAt.continuousWithinAt
        have hmin2_lt : min yStar ξ < max yStar ξ := by
          rcases lt_or_gt_of_ne hξy with hlt | hgt
          · rwa [min_eq_right hlt.le, max_eq_left hlt.le]
          · rwa [min_eq_left hgt.le, max_eq_right hgt.le]
        obtain ⟨ζ, hζ_mem, hζ_eq⟩ := exists_hasDerivAt_eq_slope df
          (fun ζ ↦ (n - 1) * (n - 2) * |ζ| ^ (n - 3) * (if 0 < ζ then 1 else -1))
          hmin2_lt hcont2 (fun ζ hζ ↦ hderiv2 ζ (hseg2 ζ (Set.Ioo_subset_Icc_self hζ)))
        have hsub2 : df ξ - df yStar =
            (n - 1) * (n - 2) * |ζ| ^ (n - 3) * (if 0 < ζ then 1 else -1) * (ξ - yStar) := by
          rcases lt_or_gt_of_ne hξy with hlt | hgt
          · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hζ_eq
            linarith [(eq_div_iff (sub_ne_zero.mpr (Ne.symm hξy))).mp hζ_eq]
          · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hζ_eq
            linarith [(eq_div_iff (sub_ne_zero.mpr hξy)).mp hζ_eq]
        have hζ_dist : |ζ - yStar| ≤ |ξ - yStar| := by
          rcases hζ_mem with ⟨hlo, hhi⟩; rw [abs_le]
          rcases le_total yStar ξ with hle | hle
          · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨by linarith, by linarith⟩
          · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]; exact ⟨by linarith, by linarith⟩
        have hζ_abs_hi : |ζ| ≤ 2 * |yStar| := by
          have htri : |ζ| ≤ |ζ - yStar| + |yStar| := by simpa using abs_add_le (ζ - yStar) yStar
          linarith [abs_pos.mpr hyStar]
        have hζ_abs_lo : |yStar| / 2 ≤ |ζ| := by
          have h1 := abs_add_le ζ (yStar - ζ)
          rw [add_sub_cancel, abs_sub_comm] at h1; linarith
        have hrpow_le : |ζ| ^ (n - 3) ≤ K := by
          rcases le_or_gt 3 n with hn3 | hn3
          · exact (Real.rpow_le_rpow (abs_nonneg _) hζ_abs_hi (by linarith)).trans
              (le_max_right _ _)
          · have hζ_pos : 0 < |ζ| := abs_pos.mpr (hseg2 ζ (Set.Ioo_subset_Icc_self hζ_mem))
            have hhalf_pos : 0 < |yStar| / 2 := half_pos (abs_pos.mpr hyStar)
            have hinv : (|yStar| / 2) ^ (3 - n) ≤ |ζ| ^ (3 - n) :=
              Real.rpow_le_rpow hhalf_pos.le hζ_abs_lo (by linarith)
            have h3n_a : (|yStar| / 2) ^ (3 - n) = ((|yStar| / 2) ^ (n - 3))⁻¹ := by
              rw [← Real.rpow_neg hhalf_pos.le]; congr 1; ring
            have h3n_b : |ζ| ^ (3 - n) = (|ζ| ^ (n - 3))⁻¹ := by
              rw [← Real.rpow_neg hζ_pos.le]; congr 1; ring
            rw [h3n_a, h3n_b] at hinv
            exact ((inv_le_inv₀ (Real.rpow_pos_of_pos hhalf_pos _)
              (Real.rpow_pos_of_pos hζ_pos _)).mp hinv).trans (le_max_left _ _)
        have hsign_abs : |(if 0 < ζ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hsub2, abs_mul, abs_mul, abs_mul, abs_mul, hsign_abs, mul_one,
          abs_of_pos (by linarith : 0 < n - 1), abs_of_pos (by linarith : 0 < n - 2),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hc12 : 0 ≤ (n - 1) * (n - 2) := mul_nonneg (by linarith) (by linarith)
        calc (n - 1) * (n - 2) * |ζ| ^ (n - 3) * |ξ - yStar|
            ≤ (n - 1) * (n - 2) * K * |ξ - yStar| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hc12) (abs_nonneg _)
          _ ≤ (n - 1) * (n - 2) * K * |y - yStar| :=
              mul_le_mul_of_nonneg_left hξ_dist (mul_nonneg hc12 hK_nn)
    have hrem : f y - f yStar - df yStar * (y - yStar) = (df ξ - df yStar) * (y - yStar) := by
      rw [hsub1]; ring
    change |f y - f yStar - df yStar * (y - yStar)| ≤ (n - 1) * (n - 2) * K * (y - yStar) ^ 2
    rw [hrem, abs_mul, ← sq_abs]
    calc |df ξ - df yStar| * |y - yStar|
        ≤ ((n - 1) * (n - 2) * K * |y - yStar|) * |y - yStar| :=
          mul_le_mul_of_nonneg_right hbound_df (abs_nonneg _)
      _ = (n - 1) * (n - 2) * K * |y - yStar| ^ 2 := by ring

/-- Decay to zero of the discrete geometric convolution `∑_{s < t} ρ^{t - 1 - s} r^{T + s}` for
`0 ≤ ρ < 1` and `0 ≤ r < 1`. -/
theorem geometric_convolution_tendsto_zero {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (C : ℝ) (T : ℕ) :
    Tendsto (fun t : ℕ ↦ C * ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * r ^ (T + s))
      atTop (𝓝 0) := by
  let θ : ℝ := max ρ r
  have hθ0 : 0 ≤ θ := le_trans hρ0 (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt hρ1 hr1
  have hρ_le : ρ ≤ θ := le_max_left _ _
  have hr_le : r ≤ θ := le_max_right _ _
  have hnorm_tend : Tendsto (fun t : ℕ ↦ |C| * ((t : ℝ) * θ ^ (t - 1))) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * θ ^ t) atTop (𝓝 0) := by
      have h1 := tendsto_self_mul_const_pow_of_lt_one hθ0 hθ1
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_zero] using h1.add h2
    have hshift : Tendsto (fun t : ℕ ↦ (t : ℝ) * θ ^ (t - 1)) atTop (𝓝 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      simpa using ht0
    simpa [mul_zero] using hshift.const_mul |C|
  refine squeeze_zero_norm' (a := fun t : ℕ ↦ |C| * ((t : ℝ) * θ ^ (t - 1))) ?_ hnorm_tend
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * r ^ (T + s) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg hr0 _)
  rw [abs_of_nonneg hsum_nn]
  have hsum_le : ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * r ^ (T + s) ≤
      (t : ℝ) * θ ^ (t - 1) := by
    have hterm : ∀ s ∈ Finset.range t, ρ ^ (t - 1 - s) * r ^ (T + s) ≤ θ ^ (t - 1) := by
      intro s hs
      have hs_lt : s < t := Finset.mem_range.mp hs
      have hr_pow : r ^ (T + s) ≤ θ ^ s := by
        rw [pow_add]
        calc r ^ T * r ^ s ≤ 1 * r ^ s :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) (pow_nonneg hr0 _)
          _ = r ^ s := one_mul _
          _ ≤ θ ^ s := pow_le_pow_left₀ hr0 hr_le s
      have hρ_pow : ρ ^ (t - 1 - s) ≤ θ ^ (t - 1 - s) := pow_le_pow_left₀ hρ0 hρ_le _
      calc ρ ^ (t - 1 - s) * r ^ (T + s)
          ≤ θ ^ (t - 1 - s) * θ ^ s :=
            mul_le_mul hρ_pow hr_pow (pow_nonneg hr0 _) (pow_nonneg hθ0 _)
        _ = θ ^ (t - 1 - s + s) := (pow_add θ _ _).symm
        _ = θ ^ (t - 1) := by congr 1; omega
    calc ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * r ^ (T + s)
        ≤ ∑ _s ∈ Finset.range t, θ ^ (t - 1) := Finset.sum_le_sum hterm
      _ = (t : ℝ) * θ ^ (t - 1) := by simp
  exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg C)

/-- Iterated upper bound for any scalar sequence satisfying a linear contraction inequality
`e (T + k + 1) ≤ ρ * e (T + k) + C * r ^ (T + k)` with `0 ≤ ρ`. -/
theorem linear_recurrence_bound {ρ r C : ℝ} {e : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (T : ℕ)
    (hstep : ∀ k : ℕ, e (T + k + 1) ≤ ρ * e (T + k) + C * r ^ (T + k)) :
    ∀ k : ℕ,
      e (T + k) ≤ ρ ^ k * e T + C * ∑ s ∈ Finset.range k, ρ ^ (k - 1 - s) * r ^ (T + s) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hstep k
    have h2 : ρ * e (T + k) ≤ ρ * (ρ ^ k * e T +
        C * ∑ s ∈ Finset.range k, ρ ^ (k - 1 - s) * r ^ (T + s)) :=
      mul_le_mul_of_nonneg_left ih hρ0
    have hsum : ρ * (∑ s ∈ Finset.range k, ρ ^ (k - 1 - s) * r ^ (T + s)) + r ^ (T + k) =
        ∑ s ∈ Finset.range (k + 1), ρ ^ (k - s) * r ^ (T + s) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < k := Finset.mem_range.mp hs
      have hidx : k - s = (k - 1 - s) + 1 := by omega
      rw [hidx, pow_succ']
      ring
    have hrhs : ρ * (ρ ^ k * e T +
        C * ∑ s ∈ Finset.range k, ρ ^ (k - 1 - s) * r ^ (T + s)) + C * r ^ (T + k) =
        ρ ^ (k + 1) * e T + C * ∑ s ∈ Finset.range (k + 1), ρ ^ (k - s) * r ^ (T + s) := by
      rw [pow_succ']
      linear_combination C * hsum
    simpa only [Nat.add_sub_cancel, add_assoc] using h1.trans (by linarith [h2, hrhs])

/-! ### Spike cessation from convergence and local attraction -/

/-- **Spike cessation along trajectories converging to a rescaled fixed point**:
Whenever `y_t = x_t / q^t → y_*` and `V_t = β₂^{-t} v_t → V_∞ > 0` under `1/2 < β₁ < 1`,
`0 < β₂ < 1`, `0 < k`, `2 < n`, `0 < η`, and `powerLawRightBoundary β₁ β₂ n < 1`, the
late-training EoS stability ratio satisfies `S_t → S_* < 1` and eventually stays strictly below
`1` (`∃ T_stop, ∀ t ≥ T_stop, S_t < 1`). -/
theorem adam_rightBoundary_spike_cessation_of_tendsto
    {β₁ β₂ k n η V_inf sgn : ℝ} {x v : ℕ → ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η) (hV_pos : 0 < V_inf)
    (hb_lt : powerLawRightBoundary β₁ β₂ n < 1)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hy_tend : Tendsto (fun t : ℕ ↦ x t / (rescaledDecayScale β₂ n) ^ t) atTop
      (𝓝 (rescaledFixedPoint β₁ β₂ k n η V_inf sgn)))
    (hV_tend : Tendsto (fun t : ℕ ↦ β₂⁻¹ ^ t * v t) atTop (𝓝 V_inf)) :
    Tendsto (fun t : ℕ ↦ powerLawStabilityRatio β₁ k n η (v t) (x t)) atTop
      (𝓝 (limitStabilityRatio β₁ β₂ n)) ∧
    ∃ T_stop : ℕ, ∀ t ≥ T_stop, powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 := by
  set q := rescaledDecayScale β₂ n
  set y : ℕ → ℝ := fun t ↦ x t / q ^ t
  set V : ℕ → ℝ := fun t ↦ β₂⁻¹ ^ t * v t
  set yStar := rescaledFixedPoint β₁ β₂ k n η V_inf sgn
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hbq_lt : powerLawRightBoundary β₁ β₂ n * q < 1 := by
    calc powerLawRightBoundary β₁ β₂ n * q < 1 * q := mul_lt_mul_of_pos_right hb_lt hq_pos
      _ = q := one_mul q
      _ < 1 := hq_lt
  have hS_at : powerLawStabilityRatio β₁ k n η V_inf yStar = limitStabilityRatio β₁ β₂ n :=
    stabilityRatio_at_fixedPoint (by linarith) hβ1_1 hβ2_0 hβ2_1 hk hn hη hV_pos hbq_lt hsgn
  have hS_lt1 : limitStabilityRatio β₁ β₂ n < 1 :=
    (limitStabilityRatio_lt_log_two_div_six hβ1_half hβ1_1 hβ2_0 hβ2_1 hn hbq_lt).2
  have hS_eq : ∀ t : ℕ,
      powerLawStabilityRatio β₁ k n η (v t) (x t) =
        powerLawStabilityRatio β₁ k n η (V t) (y t) := by
    intro t
    have hxt : x t = q ^ t * y t := by
      dsimp [y]
      field_simp [(pow_pos hq_pos t).ne']
    have hvt : v t = β₂ ^ t * V t := by
      dsimp [V]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2_0.ne', one_pow, one_mul]
    have hq_pow : (q ^ t) ^ (n - 2) = β₂ ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_natCast q t, ← Real.rpow_mul hq_pos.le, mul_comm (t : ℝ),
        Real.rpow_mul hq_pos.le, rescaledDecayScale_pow_sub_two hβ2_0 hn.ne',
        ← Real.rpow_mul hβ2_0.le]
      ring_nf
    have hsqrt_vt : Real.sqrt (v t) = β₂ ^ ((t : ℝ) / 2) * Real.sqrt (V t) := by
      rw [hvt, Real.sqrt_mul (pow_nonneg hβ2_0.le t)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast β₂ t, ← Real.rpow_mul hβ2_0.le]
      ring_nf
    have habs_xt : |x t| ^ (n - 2) = β₂ ^ ((t : ℝ) / 2) * |y t| ^ (n - 2) := by
      rw [hxt, abs_mul, abs_of_pos (pow_pos hq_pos t),
        Real.mul_rpow (pow_nonneg hq_pos.le t) (abs_nonneg _), hq_pow]
    rw [powerLawStabilityRatio_def, powerLawStabilityRatio_def, powerLawCurvature_def,
      powerLawCurvature_def, habs_xt, hsqrt_vt]
    have hβt_ne : β₂ ^ ((t : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ2_0 _).ne'
    have hnum : (1 - β₁) * (k * n * (n - 1) * (β₂ ^ ((t : ℝ) / 2) * |y t| ^ (n - 2))) * η =
        β₂ ^ ((t : ℝ) / 2) * ((1 - β₁) * (k * n * (n - 1) * |y t| ^ (n - 2)) * η) := by ring
    have hden : 2 * (1 + β₁) * (β₂ ^ ((t : ℝ) / 2) * Real.sqrt (V t)) =
        β₂ ^ ((t : ℝ) / 2) * (2 * (1 + β₁) * Real.sqrt (V t)) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hβt_ne]
  have hS_tend : Tendsto (fun t : ℕ ↦ powerLawStabilityRatio β₁ k n η (v t) (x t)) atTop
      (𝓝 (limitStabilityRatio β₁ β₂ n)) := by
    rw [← hS_at]
    have h_abs_y : Tendsto (fun t : ℕ ↦ |y t| ^ (n - 2)) atTop (𝓝 (|yStar| ^ (n - 2))) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (n - 2)) |yStar| :=
        Real.continuousAt_rpow_const |yStar| (n - 2) (Or.inr (by linarith))
      exact hcont.tendsto.comp hy_tend.abs
    have h_sqrt_V : Tendsto (fun t : ℕ ↦ Real.sqrt (V t)) atTop (𝓝 (Real.sqrt V_inf)) :=
      (Real.continuous_sqrt.tendsto V_inf).comp hV_tend
    have hden_ne : 2 * (1 + β₁) * Real.sqrt V_inf ≠ 0 :=
      (mul_pos (by linarith) (Real.sqrt_pos.mpr hV_pos)).ne'
    have hratio : Tendsto (fun t : ℕ ↦ powerLawStabilityRatio β₁ k n η (V t) (y t)) atTop
        (𝓝 (powerLawStabilityRatio β₁ k n η V_inf yStar)) := by
      simp only [powerLawStabilityRatio_def, powerLawCurvature_def]
      refine (((h_abs_y.const_mul (k * n * (n - 1))).const_mul (1 - β₁)).mul_const η).div
        (h_sqrt_V.const_mul (2 * (1 + β₁))) hden_ne
    exact hratio.congr fun t ↦ (hS_eq t).symm
  have h_ev : ∀ᶠ t : ℕ in atTop, powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 :=
    hS_tend.eventually (gt_mem_nhds hS_lt1)
  obtain ⟨T_stop, hT_stop⟩ := eventually_atTop.mp h_ev
  exact ⟨hS_tend, T_stop, hT_stop⟩

/-- **Right Phase Boundary for Superquadratic Power-Law Models**:
Consider late-training unstabilized, bias-uncorrected Adam on `L(x) = k |x|^n` with `1/2 < β₁ < 1`,
`0 < β₂ < 1`, `0 < k`, `2 < n`, `0 < η`, `0 < v 0`, and bounded rescaled iterates
`∃ M, ∀ t, |x t / q^t| ≤ M` (so `V_t = β₂^{-t} v_t → V_∞ > 0` by `second_moment_self_decay`).
When `b = β₁ β₂^{-n/[2(n-2)]} < 1`, the Jacobian at either nonzero rescaled fixed point `y_*` is
Schur stable, so there exist `δ > 0` and `T₀ : ℕ` such that whenever `T ≥ T₀`, `|y_T - y_*| < δ`,
and `|y_{T+1} - y_*| < δ`, the trajectory satisfies:
1. `y_t → y_*` and `x_t → 0`,
2. `S_t = η_{eff,t} / η_{crit,t} → S_* = limitStabilityRatio β₁ β₂ n < 1`, and
3. `∃ T_stop, ∀ t ≥ T_stop, S_t < 1` (eventual cessation of EoS threshold crossings). -/
theorem adam_rightBoundary_local_attraction_and_spike_cessation
    {β₁ β₂ k n η sgn : ℝ} {x m v : ℕ → ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η)
    (hb_lt : powerLawRightBoundary β₁ β₂ n < 1)
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv0 : 0 < v 0)
    (hy_bdd : ∃ M : ℝ, ∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ M)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let q := rescaledDecayScale β₂ n
    let y : ℕ → ℝ := fun t ↦ x t / q ^ t
    let V : ℕ → ℝ := fun t ↦ β₂⁻¹ ^ t * v t
    ∃ V_inf : ℝ,
      0 < V_inf ∧
      Tendsto V atTop (𝓝 V_inf) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ T₀ : ℕ,
        ∀ T ≥ T₀,
          |y T - rescaledFixedPoint β₁ β₂ k n η V_inf sgn| < δ →
          |y (T + 1) - rescaledFixedPoint β₁ β₂ k n η V_inf sgn| < δ →
          Tendsto y atTop (𝓝 (rescaledFixedPoint β₁ β₂ k n η V_inf sgn)) ∧
          Tendsto x atTop (𝓝 0) ∧
          Tendsto (fun t : ℕ ↦ powerLawStabilityRatio β₁ k n η (v t) (x t)) atTop
            (𝓝 (limitStabilityRatio β₁ β₂ n)) ∧
          ∃ T_stop : ℕ, ∀ t ≥ T_stop, powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 := by
  intro q y V
  obtain ⟨M, hy_bound⟩ := hy_bdd
  have hadam_step := (lateTrainingPowerLawAdam_def β₁ β₂ k n η x m v).mp hadam
  have hv_rec : ∀ t : ℕ,
      v (t + 1) = β₂ * v t + (1 - β₂) * (powerLawGrad k n (x (t + 1))) ^ 2 :=
    fun t ↦ (hadam_step t).2.1
  have hv_pos : ∀ t : ℕ, 0 < v t := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih =>
      rw [hv_rec t]
      exact add_pos_of_pos_of_nonneg (mul_pos hβ2_0 ih)
        (mul_nonneg (sub_pos.mpr hβ2_1).le (sq_nonneg _))
  have hdecay := second_moment_self_decay β₂ k n (v 0) M x v hβ2_0 hβ2_1 hn hv0 rfl hv_rec hy_bound
  rcases hdecay with ⟨hV_mono, hV_ge, V_inf, hVinf_ge, hVinf_pos, hV_tend, htail_bound,
    _, _, _, _, hratio_v⟩
  set yStar : ℝ := rescaledFixedPoint β₁ β₂ k n η V_inf sgn
  set a : ℝ := limitRecurrenceA β₁ β₂ n
  set b : ℝ := powerLawRightBoundary β₁ β₂ n
  set c : ℝ := limitRecurrenceC β₁ β₂ k n η V_inf
  set A : Matrix (Fin 2) (Fin 2) ℝ := rightBoundaryJacobian β₁ β₂ n
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hbq_lt : b * q < 1 := by
    calc b * q < 1 * q := mul_lt_mul_of_pos_right hb_lt hq_pos
      _ = q := one_mul q
      _ < 1 := hq_lt
  obtain ⟨hyStar_ne, hc_pow_raw, hyStar_fp_raw⟩ :=
    rescaledFixedPoint_eq hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos hbq_lt hsgn
  have hc_pow : c * |yStar| ^ (n - 2) = a - 1 - b := hc_pow_raw
  have hyStar_fp : yStar = a * yStar - b * yStar - c * |yStar| ^ (n - 2) * yStar := hyStar_fp_raw
  have hA_schur : A.IsSchurStable :=
    (rightBoundaryJacobian_isSchurStable_iff hβ1_half hβ1_1 hβ2_0 hβ2_1 hn).mpr hb_lt
  obtain ⟨P, α, β, ρ₀, hP, hα_pos, hαβ, hρ₀_nn, hρ₀_lt, hnorm_equiv, hA_contr⟩ :=
    exists_steinQuadNorm_data hA_schur
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos hαβ
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  obtain ⟨ρ, hρ_def⟩ : ∃ x : ℝ, x = (ρ₀ + 1) / 2 := ⟨_, rfl⟩
  have hρ_gt : ρ₀ < ρ := by linarith [hρ_def, hρ₀_lt]
  have hρ_pos : 0 < ρ := by linarith [hρ_def, hρ₀_nn]
  have hρ_lt : ρ < 1 := by linarith [hρ_def, hρ₀_lt]
  have hgap_pos : 0 < ρ - ρ₀ := sub_pos.mpr hρ_gt
  have hstein_coord0 : ∀ u : Fin 2 → ℝ, |u 0| ≤ steinQuadNorm P u / Real.sqrt α := by
    intro u
    have hdot : (u 0) ^ 2 ≤ u ⬝ᵥ u := by
      simp only [dotProduct, Fin.sum_univ_two, sq]
      nlinarith
    have habs : |u 0| ≤ Real.sqrt (u ⬝ᵥ u) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdot
    rw [le_div_iff₀ hsα_pos]
    calc |u 0| * Real.sqrt α = Real.sqrt α * |u 0| := mul_comm _ _
      _ ≤ Real.sqrt α * Real.sqrt (u ⬝ᵥ u) := mul_le_mul_of_nonneg_left habs hsα_pos.le
      _ ≤ steinQuadNorm P u := (hnorm_equiv u).1
  have hstein_single0 : ∀ s : ℝ, steinQuadNorm P (fun i : Fin 2 ↦ if i = 0 then s else 0) ≤
      Real.sqrt β * |s| := by
    intro s
    have hdot : (fun i : Fin 2 ↦ if i = 0 then s else 0) ⬝ᵥ
        (fun i : Fin 2 ↦ if i = 0 then s else 0) = s ^ 2 := by
      simp [dotProduct, sq]
    calc steinQuadNorm P (fun i : Fin 2 ↦ if i = 0 then s else 0)
        ≤ Real.sqrt β * Real.sqrt ((fun i : Fin 2 ↦ if i = 0 then s else 0) ⬝ᵥ
            (fun i : Fin 2 ↦ if i = 0 then s else 0)) := (hnorm_equiv _).2
      _ = Real.sqrt β * |s| := by rw [hdot, Real.sqrt_sq_eq_abs]
  have hc_pos : 0 < c := by
    dsimp [c]
    rw [limitRecurrenceC_def]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hβ1_1) hk) (by linarith)) hη)
      (mul_pos hq_pos (Real.sqrt_pos.mpr hVinf_pos))
  obtain ⟨K_nl, hKnl_def⟩ : ∃ x : ℝ,
      x = c * ((n - 1) * (n - 2) * max ((|yStar| / 2) ^ (n - 3)) ((2 * |yStar|) ^ (n - 3))) :=
    ⟨_, rfl⟩
  have hKnl_nn : 0 ≤ K_nl := by
    rw [hKnl_def]
    have hm : 0 ≤ max ((|yStar| / 2) ^ (n - 3)) ((2 * |yStar|) ^ (n - 3)) :=
      le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    exact mul_nonneg hc_pos.le (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hm)
  obtain ⟨r_B, hrB_def⟩ : ∃ x : ℝ,
      x = min (Real.sqrt α * (|yStar| / 2)) (α * (ρ - ρ₀) / (Real.sqrt β * (K_nl + 1))) :=
    ⟨_, rfl⟩
  have hrB_pos : 0 < r_B := by
    rw [hrB_def]
    refine lt_min (mul_pos hsα_pos (half_pos (abs_pos.mpr hyStar_ne))) ?_
    exact div_pos (mul_pos hα_pos hgap_pos) (mul_pos hsβ_pos (by linarith))
  have hrB_le1 : r_B ≤ Real.sqrt α * (|yStar| / 2) := by rw [hrB_def]; exact min_le_left _ _
  have hrB_le2 : r_B ≤ α * (ρ - ρ₀) / (Real.sqrt β * (K_nl + 1)) := by
    rw [hrB_def]; exact min_le_right _ _
  let w : ℕ → Fin 2 → ℝ := fun t i ↦ match i with | 0 => y (t + 1) - yStar | 1 => y t - yStar
  -- Existential O((q^2)^t) perturbation constant for the one-step Stein inequality.
  have hex_pert : ∃ C_pert : ℝ, 0 ≤ C_pert ∧ ∀ t : ℕ, steinQuadNorm P (w t) ≤ r_B →
      steinQuadNorm P (w (t + 1)) ≤ ρ * steinQuadNorm P (w t) + C_pert * (q ^ 2) ^ t := by
    obtain ⟨C_tail, hCtail_def⟩ : ∃ x : ℝ,
        x = (1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / (1 - q ^ 2) := ⟨_, rfl⟩
    have hCtail_nn : 0 ≤ C_tail := by
      rw [hCtail_def]
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hβ2_1).le (sq_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _)) (sub_pos.mpr hq2_lt).le
    obtain ⟨C_v, hCv_def⟩ : ∃ x : ℝ,
        x = (1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v 0 := ⟨_, rfl⟩
    have hCv_nn : 0 ≤ C_v := by
      rw [hCv_def]
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hβ2_1).le (sq_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _)) hv0.le
    obtain ⟨K_R, hKR_def⟩ : ∃ x : ℝ, x = C_v * q ^ 2 := ⟨_, rfl⟩
    have hKR_nn : 0 ≤ K_R := by rw [hKR_def]; exact mul_nonneg hCv_nn hq2_nn
    obtain ⟨K_a, hKa_def⟩ : ∃ x : ℝ, x = (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / q) * K_R := ⟨_, rfl⟩
    have hKa_nn : 0 ≤ K_a := by
      rw [hKa_def]
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hβ2_0.le _))
        hq_pos.le) hKR_nn
    obtain ⟨K_b, hKb_def⟩ : ∃ x : ℝ, x = (β₁ / q ^ n) * K_R := ⟨_, rfl⟩
    have hKb_nn : 0 ≤ K_b := by
      rw [hKb_def]
      exact mul_nonneg (div_nonneg (by linarith) (Real.rpow_nonneg hq_pos.le _)) hKR_nn
    have hden0_pos : 0 < 2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0) :=
      mul_pos (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hv0))
        (Real.sqrt_pos.mpr hVinf_pos)) (Real.sqrt_pos.mpr hv0)
    obtain ⟨K_c, hKc_def⟩ : ∃ x : ℝ, x = ((1 - β₁) * k * n * η / q) *
        (C_tail * q ^ 2 / (2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0))) := ⟨_, rfl⟩
    have hKc_nn : 0 ≤ K_c := by
      rw [hKc_def]
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hβ1_1).le
        hk.le) (by linarith)) hη.le) hq_pos.le)
        (div_nonneg (mul_nonneg hCtail_nn hq2_nn) hden0_pos.le)
    obtain ⟨C_pert, hCpert_def⟩ : ∃ x : ℝ,
        x = Real.sqrt β * (K_a * |M| + K_b * |M| + K_c * |M| ^ (n - 1)) := ⟨_, rfl⟩
    have hCpert_nn : 0 ≤ C_pert := by
      rw [hCpert_def]
      exact mul_nonneg hsβ_pos.le (add_nonneg (add_nonneg (mul_nonneg hKa_nn (abs_nonneg _))
        (mul_nonneg hKb_nn (abs_nonneg _))) (mul_nonneg hKc_nn (Real.rpow_nonneg (abs_nonneg _) _)))
    refine ⟨C_pert, hCpert_nn, fun t hwt_le ↦ ?_⟩
    have hrec := lateTrainingPowerLawAdam_rescaled_recurrence hβ2_0 hn hadam hv_pos t
    set R_t : ℝ := Real.sqrt (V t / V (t + 1))
    set a_t : ℝ := (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * R_t) / q
    set b_t : ℝ := β₁ * R_t / q ^ n
    set c_t : ℝ := (1 - β₁) * k * n * η / (q * Real.sqrt (V (t + 1)))
    have hrec' : y (t + 2) = a_t * y (t + 1) - b_t * y t -
        c_t * |y (t + 1)| ^ (n - 2) * y (t + 1) := hrec
    let s_nl : ℝ := -c * (|y (t + 1)| ^ (n - 2) * y (t + 1) - |yStar| ^ (n - 2) * yStar -
      (n - 1) * |yStar| ^ (n - 2) * (y (t + 1) - yStar))
    let s_pert : ℝ := (a_t - a) * y (t + 1) - (b_t - b) * y t -
      (c_t - c) * |y (t + 1)| ^ (n - 2) * y (t + 1)
    let e_nl : Fin 2 → ℝ := fun i ↦ if i = 0 then s_nl else 0
    let e_pert : Fin 2 → ℝ := fun i ↦ if i = 0 then s_pert else 0
    have hw_decomp : w (t + 1) = A *ᵥ w t + (e_nl + e_pert) := by
      funext i
      fin_cases i
      · dsimp only [w, e_nl, e_pert]
        simp only [A, rightBoundaryJacobian_def, Pi.add_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
        dsimp only [s_nl, s_pert]
        change y (t + 1 + 1) - yStar =
          (((n - 1) * (1 + b) - (n - 2) * a) * (y (t + 1) - yStar) + (-b) * (y t - yStar)) +
            (-c * (|y (t + 1)| ^ (n - 2) * y (t + 1) - |yStar| ^ (n - 2) * yStar -
                (n - 1) * |yStar| ^ (n - 2) * (y (t + 1) - yStar)) +
              ((a_t - a) * y (t + 1) - (b_t - b) * y t -
                (c_t - c) * |y (t + 1)| ^ (n - 2) * y (t + 1)))
        have hAw0 : ((n - 1) * (1 + b) - (n - 2) * a) * (y (t + 1) - yStar) +
            (-b) * (y t - yStar) =
            (a - c * ((n - 1) * |yStar| ^ (n - 2))) * (y (t + 1) - yStar) - b * (y t - yStar) := by
          linear_combination (n - 1) * (y (t + 1) - yStar) * hc_pow
        rw [hAw0, show t + 1 + 1 = t + 2 by omega, hrec']
        linear_combination -hyStar_fp
      · dsimp only [w, e_nl, e_pert]
        simp [A, rightBoundaryJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hu_le : |y (t + 1) - yStar| ≤ steinQuadNorm P (w t) / Real.sqrt α :=
      hstein_coord0 (w t)
    have hu_half : |y (t + 1) - yStar| ≤ |yStar| / 2 :=
      hu_le.trans ((div_le_iff₀ hsα_pos).mpr (by linarith [hwt_le, hrB_le1]))
    have hnl_bound : steinQuadNorm P e_nl ≤ (ρ - ρ₀) * steinQuadNorm P (w t) := by
      have hs_nl_le : |s_nl| ≤ K_nl * (y (t + 1) - yStar) ^ 2 := by
        dsimp [s_nl]; rw [hKnl_def, abs_mul, abs_neg, abs_of_pos hc_pos]
        have htay := abs_powerLawCubic_taylor_error hn hyStar_ne hu_half
        calc c * |(|y (t + 1)| ^ (n - 2) * y (t + 1) - |yStar| ^ (n - 2) * yStar -
              (n - 1) * |yStar| ^ (n - 2) * (y (t + 1) - yStar))|
            ≤ c * ((n - 1) * (n - 2) *
                max ((|yStar| / 2) ^ (n - 3)) ((2 * |yStar|) ^ (n - 3)) *
                (y (t + 1) - yStar) ^ 2) := mul_le_mul_of_nonneg_left htay hc_pos.le
          _ = c * ((n - 1) * (n - 2) *
                max ((|yStar| / 2) ^ (n - 3)) ((2 * |yStar|) ^ (n - 3))) *
                (y (t + 1) - yStar) ^ 2 := by ring
      have hu_sq : (y (t + 1) - yStar) ^ 2 ≤ (steinQuadNorm P (w t)) ^ 2 / α := by
        rw [← sq_abs, show (steinQuadNorm P (w t)) ^ 2 / α =
          (steinQuadNorm P (w t) / Real.sqrt α) ^ 2 by rw [div_pow, Real.sq_sqrt hα_pos.le]]
        exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
      have hrb_bound : Real.sqrt β * (K_nl + 1) * steinQuadNorm P (w t) / α ≤ ρ - ρ₀ := by
        have hmul_pos : 0 < Real.sqrt β * (K_nl + 1) := mul_pos hsβ_pos (by linarith)
        have hle1 : Real.sqrt β * (K_nl + 1) * r_B ≤ α * (ρ - ρ₀) := by
          linarith [(le_div_iff₀ hmul_pos).mp hrB_le2]
        have hle2 : Real.sqrt β * (K_nl + 1) * steinQuadNorm P (w t) ≤ α * (ρ - ρ₀) :=
          (mul_le_mul_of_nonneg_left hwt_le hmul_pos.le).trans hle1
        exact (div_le_iff₀ hα_pos).mpr (by linarith)
      calc steinQuadNorm P e_nl
          ≤ Real.sqrt β * |s_nl| := hstein_single0 s_nl
        _ ≤ Real.sqrt β * (K_nl * (y (t + 1) - yStar) ^ 2) :=
            mul_le_mul_of_nonneg_left hs_nl_le hsβ_pos.le
        _ ≤ Real.sqrt β * (K_nl * ((steinQuadNorm P (w t)) ^ 2 / α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq hKnl_nn) hsβ_pos.le
        _ ≤ Real.sqrt β * ((K_nl + 1) * ((steinQuadNorm P (w t)) ^ 2 / α)) := by
            have hnn : 0 ≤ (steinQuadNorm P (w t)) ^ 2 / α := div_nonneg (sq_nonneg _) hα_pos.le
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) hnn) hsβ_pos.le
        _ = (Real.sqrt β * (K_nl + 1) * steinQuadNorm P (w t) / α) * steinQuadNorm P (w t) := by
            ring
        _ ≤ (ρ - ρ₀) * steinQuadNorm P (w t) :=
            mul_le_mul_of_nonneg_right hrb_bound (steinQuadNorm_nonneg P (w t))
    have hVt_ge : v 0 ≤ V t := hV_ge t
    have hVt1_ge : v 0 ≤ V (t + 1) := hV_ge (t + 1)
    have hVt_pos : 0 < V t := hv0.trans_le hVt_ge
    have hVt1_pos : 0 < V (t + 1) := hv0.trans_le hVt1_ge
    have hR_bound : |R_t - 1| ≤ K_R * (q ^ 2) ^ t := by
      have hdiv_nn : 0 ≤ V t / V (t + 1) := div_nonneg hVt_pos.le hVt1_pos.le
      have hstep1 : |R_t - 1| ≤ |V t / V (t + 1) - 1| := abs_sqrt_sub_one_le hdiv_nn
      have hV_le : V t ≤ V (t + 1) := hV_mono (Nat.le_succ t)
      have hratio_eq : V (t + 1) / V t = v (t + 1) / (β₂ * v t) := by
        dsimp [V]; rw [pow_succ']
        field_simp [hβ2_0.ne', (hv_pos t).ne', (pow_pos (inv_pos.mpr hβ2_0) t).ne']
      have hsub_le : |V t / V (t + 1) - 1| ≤ v (t + 1) / (β₂ * v t) - 1 := by
        have h1 : V t / V (t + 1) ≤ 1 := (div_le_one hVt1_pos).mpr hV_le
        rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
        have h2 : 1 - V t / V (t + 1) = (V (t + 1) - V t) / V (t + 1) := by
          field_simp [hVt1_pos.ne']
        have h3 : v (t + 1) / (β₂ * v t) - 1 = (V (t + 1) - V t) / V t := by
          rw [← hratio_eq]; field_simp [hVt_pos.ne']
        rw [h2, h3]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hV_le) hVt_pos hV_le
      have hrv : v (t + 1) / (β₂ * v t) - 1 ≤ C_v * (q ^ 2) ^ (t + 1) := by
        rw [hCv_def]; exact (hratio_v t).2
      rw [pow_succ (q ^ 2) t] at hrv
      calc |R_t - 1| ≤ |V t / V (t + 1) - 1| := hstep1
        _ ≤ v (t + 1) / (β₂ * v t) - 1 := hsub_le
        _ ≤ C_v * ((q ^ 2) ^ t * q ^ 2) := hrv
        _ = K_R * (q ^ 2) ^ t := by rw [hKR_def]; ring
    have ha_bound : |a_t - a| ≤ K_a * (q ^ 2) ^ t := by
      have hdiff : a_t - a = (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / q) * (R_t - 1) := by
        dsimp [a_t, a]; rw [limitRecurrenceA_def]
        change (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * R_t) / q - (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ))) / q =
          (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / q) * (R_t - 1)
        field_simp [hq_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos (mul_pos (by linarith)
        (Real.rpow_pos_of_pos hβ2_0 _)) hq_pos)]
      calc β₁ * β₂ ^ (-(1 / 2 : ℝ)) / q * |R_t - 1|
          ≤ β₁ * β₂ ^ (-(1 / 2 : ℝ)) / q * (K_R * (q ^ 2) ^ t) :=
            mul_le_mul_of_nonneg_left hR_bound (by positivity)
        _ = K_a * (q ^ 2) ^ t := by rw [hKa_def]; ring
    have hb_bound : |b_t - b| ≤ K_b * (q ^ 2) ^ t := by
      have hb_eq : b = β₁ / q ^ n := by
        dsimp [b]; rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, limitRecurrenceB_def]
      have hdiff : b_t - b = (β₁ / q ^ n) * (R_t - 1) := by
        rw [hb_eq]; dsimp [b_t]; field_simp [(Real.rpow_pos_of_pos hq_pos n).ne']
      rw [hdiff, abs_mul, abs_of_pos (div_pos (by linarith) (Real.rpow_pos_of_pos hq_pos n))]
      calc β₁ / q ^ n * |R_t - 1|
          ≤ β₁ / q ^ n * (K_R * (q ^ 2) ^ t) :=
            mul_le_mul_of_nonneg_left hR_bound (by positivity)
        _ = K_b * (q ^ 2) ^ t := by rw [hKb_def]; ring
    have hc_bound : |c_t - c| ≤ K_c * (q ^ 2) ^ t := by
      have hdiff : c_t - c = ((1 - β₁) * k * n * η / q) *
          ((Real.sqrt (V (t + 1)))⁻¹ - (Real.sqrt V_inf)⁻¹) := by
        dsimp [c_t, c]; rw [limitRecurrenceC_def]
        change (1 - β₁) * k * n * η / (q * Real.sqrt (V (t + 1))) -
            (1 - β₁) * k * n * η / (q * Real.sqrt V_inf) =
          ((1 - β₁) * k * n * η / q) * ((Real.sqrt (V (t + 1)))⁻¹ - (Real.sqrt V_inf)⁻¹)
        field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hVt1_pos).ne',
          (Real.sqrt_pos.mpr hVinf_pos).ne']
      have hcoeff_pos : 0 < (1 - β₁) * k * n * η / q :=
        div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hβ1_1) hk) (by linarith)) hη) hq_pos
      have hinv := abs_inv_sqrt_sub_inv_sqrt_le hVt1_pos hVinf_pos
      have hmin_ge : v 0 ≤ min (V (t + 1)) V_inf := le_min hVt1_ge hVinf_ge
      have hden_le : 2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0) ≤
          2 * Real.sqrt (V (t + 1)) * Real.sqrt V_inf * Real.sqrt (min (V (t + 1)) V_inf) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVt1_ge) zero_le_two)
            (Real.sqrt_nonneg V_inf))
          (Real.sqrt_le_sqrt hmin_ge) (Real.sqrt_nonneg _) (by positivity)
      have htail_t1 := htail_bound (t + 1)
      have habs_Vdiff : |V (t + 1) - V_inf| ≤ C_tail * q ^ 2 * (q ^ 2) ^ t := by
        rw [abs_sub_comm, abs_of_nonneg htail_t1.1]
        have htail_c : V_inf - V (t + 1) ≤ C_tail * (q ^ 2) ^ (t + 1 + 1) := by
          rw [hCtail_def]; exact htail_t1.2
        have hpow : (q ^ 2) ^ (t + 1 + 1) ≤ (q ^ 2) ^ (t + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq2_nn _) hq2_lt.le
        calc V_inf - V (t + 1) ≤ C_tail * (q ^ 2) ^ (t + 1 + 1) := htail_c
          _ ≤ C_tail * (q ^ 2) ^ (t + 1) := mul_le_mul_of_nonneg_left hpow hCtail_nn
          _ = C_tail * q ^ 2 * (q ^ 2) ^ t := by rw [pow_succ]; ring
      have hinv_le : |(Real.sqrt (V (t + 1)))⁻¹ - (Real.sqrt V_inf)⁻¹| ≤
          (C_tail * q ^ 2 / (2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0))) *
            (q ^ 2) ^ t := by
        calc |(Real.sqrt (V (t + 1)))⁻¹ - (Real.sqrt V_inf)⁻¹|
            ≤ |V (t + 1) - V_inf| /
                (2 * Real.sqrt (V (t + 1)) * Real.sqrt V_inf *
                  Real.sqrt (min (V (t + 1)) V_inf)) := hinv
          _ ≤ (C_tail * q ^ 2 * (q ^ 2) ^ t) /
                (2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0)) :=
              div_le_div₀ (by positivity) habs_Vdiff hden0_pos hden_le
          _ = (C_tail * q ^ 2 / (2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0))) *
                (q ^ 2) ^ t := by ring
      rw [hdiff, abs_mul, abs_of_pos hcoeff_pos]
      calc (1 - β₁) * k * n * η / q * |(Real.sqrt (V (t + 1)))⁻¹ - (Real.sqrt V_inf)⁻¹|
          ≤ (1 - β₁) * k * n * η / q *
              ((C_tail * q ^ 2 / (2 * Real.sqrt (v 0) * Real.sqrt V_inf * Real.sqrt (v 0))) *
                (q ^ 2) ^ t) := mul_le_mul_of_nonneg_left hinv_le hcoeff_pos.le
        _ = K_c * (q ^ 2) ^ t := by rw [hKc_def]; ring
    have hpert_bound : steinQuadNorm P e_pert ≤ C_pert * (q ^ 2) ^ t := by
      have hy1_le : |y (t + 1)| ≤ |M| := (hy_bound (t + 1)).trans (le_abs_self M)
      have hy0_le : |y t| ≤ |M| := (hy_bound t).trans (le_abs_self M)
      have hpow_y1 : |y (t + 1)| ^ (n - 2) * |y (t + 1)| ≤ |M| ^ (n - 1) := by
        by_cases h0 : |y (t + 1)| = 0
        · rw [h0, mul_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
        · have hpos : 0 < |y (t + 1)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          have h1 : |y (t + 1)| ^ (n - 1) = |y (t + 1)| ^ (n - 2) * |y (t + 1)| := by
            rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
          rw [← h1]
          exact Real.rpow_le_rpow (abs_nonneg _) hy1_le (by linarith)
      have hs_pert_le : |s_pert| ≤
          (K_a * |M| + K_b * |M| + K_c * |M| ^ (n - 1)) * (q ^ 2) ^ t := by
        have htri : |s_pert| ≤ |(a_t - a) * y (t + 1)| + |(b_t - b) * y t| +
            |(c_t - c) * |y (t + 1)| ^ (n - 2) * y (t + 1)| := by
          dsimp [s_pert]
          have h1 := abs_sub ((a_t - a) * y (t + 1) - (b_t - b) * y t)
            ((c_t - c) * |y (t + 1)| ^ (n - 2) * y (t + 1))
          have h2 := abs_sub ((a_t - a) * y (t + 1)) ((b_t - b) * y t)
          linarith
        have hterm1 : |(a_t - a) * y (t + 1)| ≤ K_a * |M| * (q ^ 2) ^ t := by
          rw [abs_mul]
          calc |a_t - a| * |y (t + 1)| ≤ (K_a * (q ^ 2) ^ t) * |M| :=
                mul_le_mul ha_bound hy1_le (abs_nonneg _) (mul_nonneg hKa_nn (pow_nonneg hq2_nn t))
            _ = K_a * |M| * (q ^ 2) ^ t := by ring
        have hterm2 : |(b_t - b) * y t| ≤ K_b * |M| * (q ^ 2) ^ t := by
          rw [abs_mul]
          calc |b_t - b| * |y t| ≤ (K_b * (q ^ 2) ^ t) * |M| :=
                mul_le_mul hb_bound hy0_le (abs_nonneg _) (mul_nonneg hKb_nn (pow_nonneg hq2_nn t))
            _ = K_b * |M| * (q ^ 2) ^ t := by ring
        have hterm3 : |(c_t - c) * |y (t + 1)| ^ (n - 2) * y (t + 1)| ≤
            K_c * |M| ^ (n - 1) * (q ^ 2) ^ t := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
          calc |c_t - c| * (|y (t + 1)| ^ (n - 2) * |y (t + 1)|)
              ≤ (K_c * (q ^ 2) ^ t) * |M| ^ (n - 1) :=
                mul_le_mul hc_bound hpow_y1
                  (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
                  (mul_nonneg hKc_nn (pow_nonneg hq2_nn t))
            _ = K_c * |M| ^ (n - 1) * (q ^ 2) ^ t := by ring
        linarith
      calc steinQuadNorm P e_pert
          ≤ Real.sqrt β * |s_pert| := hstein_single0 s_pert
        _ ≤ Real.sqrt β * ((K_a * |M| + K_b * |M| + K_c * |M| ^ (n - 1)) * (q ^ 2) ^ t) :=
            mul_le_mul_of_nonneg_left hs_pert_le hsβ_pos.le
        _ = C_pert * (q ^ 2) ^ t := by rw [hCpert_def]; ring
    rw [hw_decomp]
    have htri1 := steinQuadNorm_add_le hP (A *ᵥ w t) (e_nl + e_pert)
    have htri2 := steinQuadNorm_add_le hP e_nl e_pert
    have hlin := hA_contr (w t)
    linarith
  obtain ⟨C_pert, _, hstep_stein⟩ := hex_pert
  have hpert_tend : Tendsto (fun t : ℕ ↦ C_pert * (q ^ 2) ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nn hq2_lt).const_mul C_pert
  have h_ev_T0 : ∀ᶠ t : ℕ in atTop, C_pert * (q ^ 2) ^ t < (1 - ρ) * r_B :=
    hpert_tend.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hρ_lt) hrB_pos))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h_ev_T0
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = r_B / (2 * Real.sqrt β) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact div_pos hrB_pos (mul_pos zero_lt_two hsβ_pos)
  refine ⟨V_inf, hVinf_pos, hV_tend, δ, hδ_pos, T₀, fun T hT hT0 hT1 ↦ ?_⟩
  have hwT_le : steinQuadNorm P (w T) ≤ r_B := by
    have hdot_le : w T ⬝ᵥ w T ≤ 2 * δ ^ 2 := by
      simp only [w, dotProduct, Fin.sum_univ_two, sq]
      have h0 : (y (T + 1) - yStar) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT1.le 2
      have h1 : (y T - yStar) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT0.le 2
      linarith
    have hsqrt_le : Real.sqrt (w T ⬝ᵥ w T) ≤ 2 * δ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc steinQuadNorm P (w T)
        ≤ Real.sqrt β * Real.sqrt (w T ⬝ᵥ w T) := (hnorm_equiv (w T)).2
      _ ≤ Real.sqrt β * (2 * δ) := mul_le_mul_of_nonneg_left hsqrt_le hsβ_pos.le
      _ = r_B := by rw [hδ_def]; field_simp [hsβ_pos.ne']
  have hstay : ∀ j : ℕ, steinQuadNorm P (w (T + j)) ≤ r_B := by
    intro j
    induction j with
    | zero => simpa using hwT_le
    | succ j ih =>
      have hstep := hstep_stein (T + j) ih
      have hpert_lt : C_pert * (q ^ 2) ^ (T + j) < (1 - ρ) * r_B := hT₀ (T + j) (by omega)
      have hmul : ρ * steinQuadNorm P (w (T + j)) ≤ ρ * r_B :=
        mul_le_mul_of_nonneg_left ih hρ_pos.le
      have hidx : T + (j + 1) = T + j + 1 := by omega
      rw [hidx]
      linarith
  have hiter := linear_recurrence_bound (e := fun t ↦ steinQuadNorm P (w t)) (r := q ^ 2)
    (C := C_pert) hρ_pos.le T fun j ↦ hstep_stein (T + j) (hstay j)
  have hrhs_tend : Tendsto (fun j : ℕ ↦ ρ ^ j * steinQuadNorm P (w T) +
      C_pert * ∑ s ∈ Finset.range j, ρ ^ (j - 1 - s) * (q ^ 2) ^ (T + s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ ρ ^ j * steinQuadNorm P (w T)) atTop (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const (steinQuadNorm P (w T))
    have h2 := geometric_convolution_tendsto_zero hρ_pos.le hρ_lt hq2_nn hq2_lt C_pert T
    simpa [add_zero] using h1.add h2
  have hw_tend : Tendsto (fun j : ℕ ↦ steinQuadNorm P (w (T + j))) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ steinQuadNorm_nonneg P (w (T + j))) hiter hrhs_tend
  have hy_tend : Tendsto y atTop (𝓝 yStar) := by
    rw [← Filter.tendsto_add_atTop_iff_nat (T + 1)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdiv_tend : Tendsto (fun j : ℕ ↦ steinQuadNorm P (w (T + j)) / Real.sqrt α)
        atTop (𝓝 0) := by
      simpa [zero_div] using hw_tend.div_const (Real.sqrt α)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdiv_tend) ε hε
    refine ⟨K, fun j hj ↦ ?_⟩
    have hdist_j := hK j hj
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (steinQuadNorm_nonneg P _) hsα_pos.le)] at hdist_j
    have hcoord := hstein_coord0 (w (T + j))
    have hidx : j + (T + 1) = T + j + 1 := by omega
    rw [Real.dist_eq, hidx]
    exact lt_of_le_of_lt hcoord hdist_j
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun t : ℕ ↦ q ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt
    have hprod : Tendsto (fun t : ℕ ↦ q ^ t * y t) atTop (𝓝 (0 * yStar)) := hq_tend.mul hy_tend
    rw [zero_mul] at hprod
    refine hprod.congr fun t ↦ ?_
    dsimp [y]
    field_simp [(pow_pos hq_pos t).ne']
  obtain ⟨hS_tend, T_stop, hT_stop⟩ :=
    adam_rightBoundary_spike_cessation_of_tendsto hβ1_half hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos
      hb_lt hsgn hy_tend hV_tend
  exact ⟨hy_tend, hx_tend, hS_tend, T_stop, hT_stop⟩

/-! ### Phase-boundary curve in memory-gap coordinates and small-`δ` expansion -/

/-- Exact equivalence of the right phase boundary `b = 1` with the memory-gap curve
`1 - β₂ = γ_R(1 - β₁, n)` for `0 < β₁`, `0 < β₂`, and `2 < n`. -/
theorem rightBoundaryCurve_eq_iff {β₁ β₂ n : ℝ}
    (hβ1_0 : 0 < β₁) (hβ2_0 : 0 < β₂) (hn : 2 < n) :
    powerLawRightBoundary β₁ β₂ n = 1 ↔ 1 - β₂ = rightBoundaryCurve (1 - β₁) n := by
  have hn_pos : 0 < n := by linarith
  have hn2_pos : 0 < n - 2 := sub_pos.mpr hn
  have hprod : (n / (2 * (n - 2))) * (2 * (n - 2) / n) = 1 := by
    field_simp [hn_pos.ne', hn2_pos.ne']
  rw [powerLawRightBoundary_def, rightBoundaryCurve_def]
  have hsub : 1 - (1 - β₁) = β₁ := by ring
  rw [hsub]
  constructor
  · intro hb
    have hpow : β₁ = β₂ ^ (n / (2 * (n - 2))) := by
      rw [Real.rpow_neg hβ2_0.le, ← div_eq_mul_inv,
        div_eq_one_iff_eq (Real.rpow_pos_of_pos hβ2_0 _).ne'] at hb
      exact hb
    have hβ2_eq : β₂ = β₁ ^ (2 * (n - 2) / n) := by
      rw [hpow, ← Real.rpow_mul hβ2_0.le, hprod, Real.rpow_one]
    linarith
  · intro hcurve
    have hβ2_eq : β₂ = β₁ ^ (2 * (n - 2) / n) := by linarith
    rw [hβ2_eq, ← Real.rpow_mul hβ1_0.le]
    have hneg : (2 * (n - 2) / n) * -(n / (2 * (n - 2))) = -1 := by
      field_simp [hn_pos.ne', hn2_pos.ne']
    rw [hneg, Real.rpow_neg_one, mul_inv_cancel₀ hβ1_0.ne']

/-- Second-order small-`δ` Taylor expansion of the right phase-boundary curve:
`γ_R(δ, n) = (2(n - 2) / n) δ + O(δ^2)` as `δ → 0`. -/
theorem rightBoundaryCurve_taylor_isBigO (n : ℝ) :
    (fun δ : ℝ ↦ rightBoundaryCurve δ n - rightBoundaryCoeff n * δ) =O[𝓝 0]
      (fun δ : ℝ ↦ δ ^ 2) := by
  set α : ℝ := rightBoundaryCoeff n
  let g : ℝ → ℝ := fun δ ↦ rightBoundaryCurve δ n - α * δ
  let g' : ℝ → ℝ := fun δ ↦ α * ((1 - δ) ^ (α - 1) - 1)
  have hderiv : ∀ δ : ℝ, |δ| < 1 / 2 → HasDerivAt g (g' δ) δ := by
    intro δ hδ
    have h1δ_pos : 0 < 1 - δ := by linarith [(abs_lt.mp hδ).2]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) δ := by
      have h1 := (hasDerivAt_const δ (1 : ℝ)).sub (hasDerivAt_id' δ)
      rw [zero_sub] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hpow := (Real.hasDerivAt_rpow_const (x := 1 - δ) (p := α)
      (Or.inl h1δ_pos.ne')).comp δ hsub
    have hcurve : HasDerivAt (fun u : ℝ ↦ rightBoundaryCurve u n)
        (α * (1 - δ) ^ (α - 1)) δ := by
      have h1 := (hasDerivAt_const δ (1 : ℝ)).sub hpow
      have hval : 0 - α * (1 - δ) ^ (α - 1) * (-1) = α * (1 - δ) ^ (α - 1) := by ring
      rw [hval] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      change rightBoundaryCurve u n = 1 - (1 - u) ^ α
      rw [rightBoundaryCurve_def, ← rightBoundaryCoeff_def]
    have hlin : HasDerivAt (fun u : ℝ ↦ α * u) α δ := by
      have h1 := (hasDerivAt_id' δ).const_mul α
      rw [mul_one] at h1
      exact h1
    have hdiff := hcurve.sub hlin
    have hval' : α * (1 - δ) ^ (α - 1) - α = g' δ := by dsimp [g']; ring
    rw [hval'] at hdiff
    exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hderiv2 : ∀ δ : ℝ, |δ| < 1 / 2 →
      HasDerivAt g' (-α * (α - 1) * (1 - δ) ^ (α - 2)) δ := by
    intro δ hδ
    have h1δ_pos : 0 < 1 - δ := by linarith [(abs_lt.mp hδ).2]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) δ := by
      have h1 := (hasDerivAt_const δ (1 : ℝ)).sub (hasDerivAt_id' δ)
      rw [zero_sub] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hpow := (Real.hasDerivAt_rpow_const (x := 1 - δ) (p := α - 1)
      (Or.inl h1δ_pos.ne')).comp δ hsub
    have h1 := (hpow.sub_const 1).const_mul α
    have hval : α * ((α - 1) * (1 - δ) ^ (α - 1 - 1) * (-1)) =
        -α * (α - 1) * (1 - δ) ^ (α - 2) := by ring_nf
    rw [hval] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  let K : ℝ := |α * (α - 1)| * max ((1 / 2 : ℝ) ^ (α - 2)) ((3 / 2 : ℝ) ^ (α - 2))
  refine IsBigO.of_bound K ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)]
  change |g δ| ≤ K * δ ^ 2
  have hg0 : g 0 = 0 := by simp [g, rightBoundaryCurve_def]
  have hg'0 : g' 0 = 0 := by simp [g']
  by_cases hδ0 : δ = 0
  · subst hδ0; simp [hg0]
  · have hseg : ∀ u ∈ Set.uIcc 0 δ, |u| < 1 / 2 := by
      intro u hu
      rw [abs_lt]
      rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_lt.mp hδ with ⟨hd1, hd2⟩ <;> constructor <;> linarith
    have hmin1 : min 0 δ < max 0 δ := by
      rcases lt_or_gt_of_ne hδ0 with hlt | hgt
      · rwa [min_eq_right hlt.le, max_eq_left hlt.le]
      · rwa [min_eq_left hgt.le, max_eq_right hgt.le]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hmin1
      (fun u hu ↦ (hderiv u (hseg u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hderiv u (hseg u (Set.Ioo_subset_Icc_self hu)))
    have hg_val : g δ = g' ξ * δ := by
      rcases lt_or_gt_of_ne hδ0 with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ_eq
        have h1 := (eq_div_iff (sub_ne_zero.mpr (Ne.symm hδ0))).mp hξ_eq
        linarith [hg0]
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hξ_eq
        have h1 := (eq_div_iff (sub_ne_zero.mpr hδ0)).mp hξ_eq
        linarith [hg0]
    have hξ_le : |ξ| ≤ |δ| := by
      rcases hξ_mem with ⟨hlo, hhi⟩; rw [abs_le]
      rcases le_total 0 δ with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        rw [abs_of_nonneg hle]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        rw [abs_of_nonpos hle]; exact ⟨by linarith, by linarith⟩
    have hK_nn : 0 ≤ K := mul_nonneg (abs_nonneg _)
      (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
    have hg'_bound : |g' ξ| ≤ K * |δ| := by
      by_cases hξ0 : ξ = 0
      · subst hξ0; rw [hg'0, abs_zero]; exact mul_nonneg hK_nn (abs_nonneg _)
      · have hseg2 : ∀ u ∈ Set.uIcc 0 ξ, |u| < 1 / 2 := fun u hu ↦
          hseg u (Set.uIcc_subset_uIcc_left (Set.Ioo_subset_Icc_self hξ_mem) hu)
        have hmin2 : min 0 ξ < max 0 ξ := by
          rcases lt_or_gt_of_ne hξ0 with hlt | hgt
          · rwa [min_eq_right hlt.le, max_eq_left hlt.le]
          · rwa [min_eq_left hgt.le, max_eq_right hgt.le]
        obtain ⟨ζ, hζ_mem, hζ_eq⟩ := exists_hasDerivAt_eq_slope g'
          (fun u ↦ -α * (α - 1) * (1 - u) ^ (α - 2)) hmin2
          (fun u hu ↦ (hderiv2 u (hseg2 u hu)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hderiv2 u (hseg2 u (Set.Ioo_subset_Icc_self hu)))
        have hg'_val : g' ξ = -α * (α - 1) * (1 - ζ) ^ (α - 2) * ξ := by
          rcases lt_or_gt_of_ne hξ0 with hlt | hgt
          · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hζ_eq
            linarith [hg'0, (eq_div_iff (sub_ne_zero.mpr (Ne.symm hξ0))).mp hζ_eq]
          · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hζ_eq
            linarith [hg'0, (eq_div_iff (sub_ne_zero.mpr hξ0)).mp hζ_eq]
        have hζ_abs : |ζ| < 1 / 2 := hseg2 ζ (Set.Ioo_subset_Icc_self hζ_mem)
        have h1ζ_lo : (1 / 2 : ℝ) ≤ 1 - ζ := by linarith [(abs_lt.mp hζ_abs).2]
        have h1ζ_hi : 1 - ζ ≤ 3 / 2 := by linarith [(abs_lt.mp hζ_abs).1]
        have hrpow_le : (1 - ζ) ^ (α - 2) ≤
            max ((1 / 2 : ℝ) ^ (α - 2)) ((3 / 2 : ℝ) ^ (α - 2)) := by
          rcases le_or_gt 2 α with hα2 | hα2
          · exact (Real.rpow_le_rpow (by linarith) h1ζ_hi (by linarith)).trans (le_max_right _ _)
          · have h1ζ_pos : 0 < 1 - ζ := by linarith
            have hinv : (1 / 2 : ℝ) ^ (2 - α) ≤ (1 - ζ) ^ (2 - α) :=
              Real.rpow_le_rpow (by norm_num) h1ζ_lo (by linarith)
            have ha1 : (1 / 2 : ℝ) ^ (2 - α) = ((1 / 2 : ℝ) ^ (α - 2))⁻¹ := by
              rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
            have ha2 : (1 - ζ) ^ (2 - α) = ((1 - ζ) ^ (α - 2))⁻¹ := by
              rw [← Real.rpow_neg h1ζ_pos.le]; congr 1; ring
            rw [ha1, ha2] at hinv
            exact ((inv_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_pos_of_pos h1ζ_pos _)).mp hinv).trans (le_max_left _ _)
        rw [hg'_val, show -α * (α - 1) * (1 - ζ) ^ (α - 2) * ξ =
          -(α * (α - 1)) * (1 - ζ) ^ (α - 2) * ξ by ring,
          abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        calc |α * (α - 1)| * (1 - ζ) ^ (α - 2) * |ξ|
            ≤ K * |ξ| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _))
                (abs_nonneg _)
          _ ≤ K * |δ| := mul_le_mul_of_nonneg_left hξ_le hK_nn
    rw [hg_val, abs_mul, ← sq_abs]
    calc |g' ξ| * |δ| ≤ (K * |δ|) * |δ| := mul_le_mul_of_nonneg_right hg'_bound (abs_nonneg _)
      _ = K * |δ| ^ 2 := by ring

/-! ### Concrete rational witnesses across the right phase boundary -/

/-- Concrete rational parameter witnesses at `n = 4` across all three regimes of the right phase
boundary:
1. `(β₁, β₂) = (3/4, 4/5)`: `b = 15/16 < 1` and `rightBoundaryJacobian` is Schur stable;
2. `(β₁, β₂) = (3/4, 3/4)`: `b = 1` and `rightBoundaryJacobian` undergoes the unit-circle
   conjugate bifurcation (`¬ IsSchurStable`, every complex eigenvalue has `‖z‖ = 1`, `z.im ≠ 0`);
3. `(β₁, β₂) = (3/4, 1/2)`: `b = 3/2 > 1` and `rightBoundaryJacobian` is unstable. -/
theorem witness_rightBoundary_rational_stable_and_unstable :
    (powerLawRightBoundary (3 / 4) (4 / 5) 4 = 15 / 16 ∧
      (rightBoundaryJacobian (3 / 4) (4 / 5) 4).IsSchurStable) ∧
    (powerLawRightBoundary (3 / 4) (3 / 4) 4 = 1 ∧
      ¬ (rightBoundaryJacobian (3 / 4) (3 / 4) 4).IsSchurStable ∧
      ∀ z ∈ spectrum ℂ ((rightBoundaryJacobian (3 / 4) (3 / 4) 4).map Complex.ofRealHom),
        ‖z‖ = 1 ∧ z.im ≠ 0) ∧
    (powerLawRightBoundary (3 / 4) (1 / 2) 4 = 3 / 2 ∧
      ¬ (rightBoundaryJacobian (3 / 4) (1 / 2) 4).IsSchurStable) := by
  have hexp : -(4 / (2 * ((4 : ℝ) - 2))) = -1 := by norm_num
  have hb1 : powerLawRightBoundary (3 / 4) (4 / 5) 4 = 15 / 16 := by
    rw [powerLawRightBoundary_def, hexp, Real.rpow_neg_one]; norm_num
  have hb2 : powerLawRightBoundary (3 / 4) (3 / 4) 4 = 1 := by
    rw [powerLawRightBoundary_def, hexp, Real.rpow_neg_one]; norm_num
  have hb3 : powerLawRightBoundary (3 / 4) (1 / 2) 4 = 3 / 2 := by
    rw [powerLawRightBoundary_def, hexp, Real.rpow_neg_one]; norm_num
  have h1 : (rightBoundaryJacobian (3 / 4) (4 / 5) 4).IsSchurStable := by
    rw [rightBoundaryJacobian_isSchurStable_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), hb1]
    norm_num
  have h2 := rightBoundaryJacobian_unit_circle_at_one (β₁ := 3 / 4) (β₂ := 3 / 4) (n := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb2
  have h3 : ¬ (rightBoundaryJacobian (3 / 4) (1 / 2) 4).IsSchurStable :=
    rightBoundaryJacobian_unstable_of_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hb3]; norm_num)
  exact ⟨⟨hb1, h1⟩, ⟨hb2, h2⟩, ⟨hb3, h3⟩⟩

end Papers.arxiv_2609_18314
