module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.SpectralTheory

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stationary Extinction and Critical Patch Size (`arXiv:2601.06681v2`)

This module formalizes the stationary extinction criterion and the critical patch size analysis
from Section 3.2 of Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`),
proved under standard Lean axioms:

- **A priori extinction for large dispersal**: if the reaction nonlinearity $f$ has $f(0) = 0$ and
  is $M$-Lipschitz in $L^2(\Omega)$, and $d_v > M / \beta_1(\Omega)$, then $v \equiv 0$ is the
  unique stationary solution in $L^2(\Omega)$ (`eq_zero_of_stationary_L2`,
  `existsUnique_stationary_L2`) and in $C_{0,\Omega}(\mathbb{R}^n)$
  (`eq_zero_of_stationary_cZeroOmega`, `existsUnique_stationary_cZeroOmega`), with specialized
  Klausmeier reaction bounds (`eq_zero_of_klausmeier_stationary`,
  `eq_zero_of_klausmeier_stationary_sharp`).
- **Critical patch size**: strict domain monotonicity of $\beta_1(\Omega)$
  (`principalEigenvalue_strictAnti_patch`), extinction above the critical dispersal rate
  (`exists_dispersal_threshold_extinction`), the quantitative decay estimate
  $\beta_1(B_R(0)) \le 4 \cdot 2^n \left(\int_{\mathbb{R}^n} J(z)\|z\|^2\,dz\right) / R^2$
  (`principalEigenvalue_ball_le`), convergence $\beta_1(B_R(0)) \to 0$ as $R \to \infty$
  (`tendsto_principalEigenvalue_ball_atTop`, `tendsto_principalEigenvalue_ball_max_atTop`), and
  existence of arbitrarily large balls with $\beta_1(B_R(0)) < M / d_v$
  (`exists_ball_principalEigenvalue_lt`, `exists_ball_principalEigenvalue_lt_div`).

## Main declarations

- `eq_zero_of_stationary_L2`, `existsUnique_stationary_L2`
- `eq_zero_of_stationary_cZeroOmega`, `existsUnique_stationary_cZeroOmega`
- `eq_zero_of_klausmeier_stationary`, `eq_zero_of_klausmeier_stationary_sharp`
- `exists_dispersal_threshold_extinction`, `principalEigenvalue_strictAnti_patch`,
  `ballPrincipalEigenvalue`, `ballPrincipalEigenvalue_of_pos`, `principalEigenvalue_ball_le`,
  `tendsto_principalEigenvalue_ball_atTop`, `tendsto_principalEigenvalue_ball_max_atTop`,
  `exists_ball_principalEigenvalue_lt`, `exists_ball_principalEigenvalue_lt_div`

## Source correspondence

- `main.tex`, Section 3.2:
  - `\label{lem:apriori_smallnes_d_v}`: `eq_zero_of_stationary_L2`,
    `existsUnique_stationary_L2`, `eq_zero_of_stationary_cZeroOmega`,
    `existsUnique_stationary_cZeroOmega`, `eq_zero_of_klausmeier_stationary`,
    `eq_zero_of_klausmeier_stationary_sharp`.
  - `\label{rem:dispersal_patch_condition}`: `exists_dispersal_threshold_extinction`,
    `principalEigenvalue_strictAnti_patch`, `principalEigenvalue_ball_le`,
    `tendsto_principalEigenvalue_ball_atTop`, `exists_ball_principalEigenvalue_lt`,
    `exists_ball_principalEigenvalue_lt_div`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2601_06681

/-! ### Private measure and space helpers -/

section PrivateHelpers

private theorem measure_lt_top_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ∞ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).1 hΩb
  exact (measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top

private theorem cZeroOmega_integrableOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    IntegrableOn (v : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (integrableOn_const (C := ‖v‖) (hs := (measure_lt_top_of_isBounded hΩb).ne)).mono'
    (v.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using v.norm_apply_le x)

private theorem cZeroOmega_toLp_eq_zero_iff {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v : CZeroOmega Ω) :
    CZeroOmega.toLp Ω 2 hΩb v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  ext x; rw [CZeroOmega.zero_apply]
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · by_contra hne
    obtain ⟨r₁, hr₁, hballΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    obtain ⟨r₂, hr₂, hvball⟩ := Metric.continuousOn_iff.1 v.continuousOn x hx (|v x| / 2)
      (half_pos (abs_pos.mpr hne))
    let r : ℝ := min r₁ r₂
    have hsub : ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (ball_subset_ball (min_le_left _ _)).trans hballΩ
    have h_ae : ∀ᵐ y ∂volume.restrict (ball x r), v y = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (CZeroOmega.coeFn_toLp Ω 2 hΩb v),
        ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))] with y h1 h2
      rw [← h1, h0, h2, Pi.zero_apply]
    have h_false : ∀ᵐ y ∂volume.restrict (ball x r), False := by
      filter_upwards [h_ae, ae_restrict_mem measurableSet_ball] with y hy0 hyb
      have hd := hvball y (hsub hyb) (ball_subset_ball (min_le_right _ _) hyb)
      rw [hy0, Real.dist_eq, zero_sub, abs_neg] at hd; linarith [abs_nonneg (v x)]
    have hnull : (volume.restrict (ball x r)) univ = 0 := by
      rw [← measure_empty (μ := volume.restrict (ball x r))]
      exact measure_congr (Filter.eventuallyEqSet_iff.2 (h_false.mono fun y hf ↦ by simp [hf]))
    rw [Measure.restrict_apply_univ] at hnull
    exact (measure_ball_pos volume x (lt_min hr₁ hr₂)).ne' hnull
  · exact v.zero_of_notMem hx

private theorem cZeroOmega_norm_toLp_le_mul_of_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g v : CZeroOmega Ω} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x| ≤ C * |v x|) :
    ‖CZeroOmega.toLp Ω 2 hΩb g‖ ≤ C * ‖CZeroOmega.toLp Ω 2 hΩb v‖ := by
  have h_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖(CZeroOmega.toLp Ω 2 hΩb g : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
        ‖(CZeroOmega.toLp Ω 2 hΩb (C • v) : EuclideanSpace ℝ (Fin n) → ℝ) x‖ := by
    filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩb g,
      CZeroOmega.coeFn_toLp Ω 2 hΩb (C • v), ae_restrict_mem Ω.isOpen.measurableSet] with
        x hxg hxv hxΩ
    rw [hxg, hxv, CZeroOmega.smul_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hC]
    exact hg x hxΩ
  have hle : ‖CZeroOmega.toLp Ω 2 hΩb g‖ ≤ ‖CZeroOmega.toLp Ω 2 hΩb (C • v)‖ := by
    simp only [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h_ae)
  refine hle.trans_eq ?_; rw [map_smul, norm_smul, Real.norm_of_nonneg hC]

private theorem integrable_kernel_sub_left {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ J (x - y)) := by
  rw [show (fun y ↦ J (x - y)) = fun y ↦ J (y - x) from funext fun y ↦ by
    rw [← hJ.symm (y - x), neg_sub]]
  exact hJ.integrable.comp_sub_right x

private theorem integral_kernel_sub_left {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (x : EuclideanSpace ℝ (Fin n)) : ∫ y, J (x - y) = 1 := by
  rw [show (fun y ↦ J (x - y)) = fun y ↦ J (y - x) from funext fun y ↦ by
    rw [← hJ.symm (y - x), neg_sub], integral_sub_right_eq_self J x, hJ.integral_eq_one]

end PrivateHelpers

/-! ### A priori smallness and extinction for large dispersal -/

section ExtinctionApriori

/-- If $f : L^2(\Omega) \to L^2(\Omega)$ satisfies $f(0) = 0$ and is $M$-Lipschitz, and
$d_v > M / \beta_1(\Omega)$, then any stationary solution $v \in L^2(\Omega)$ of
$d_v \mathcal{L} v + f(v) = 0$ vanishes identically. -/
theorem eq_zero_of_stationary_L2 {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hf0 : f 0 = 0) {M : ℝ≥0} (hf_lip : LipschitzWith M f)
    {d_v : ℝ} (hd_v : 0 < d_v)
    (h_thresh : (M : ℝ) / principalEigenvalue hJ Ω hΩb hΩne < d_v)
    {v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hv : d_v • dispersalOpL2 hJ Ω hΩb v + f v = 0) : v = 0 := by
  have hβ₁ : 0 < principalEigenvalue hJ Ω hΩb hΩne := principalEigenvalue_pos hn hJ Ω hΩb hΩne
  have hfeq : f v = d_v • -(dispersalOpL2 hJ Ω hΩb v) := by
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_right hv
  have h_lhs : d_v * principalEigenvalue hJ Ω hΩb hΩne * ‖v‖ ^ 2 ≤ ⟪f v, v⟫_ℝ := by
    rw [hfeq, real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (principalEigenvalue_mul_norm_sq_le hJ Ω hΩb hΩne v) hd_v.le
  have h_rhs : ⟪f v, v⟫_ℝ ≤ (M : ℝ) * ‖v‖ ^ 2 := by
    calc ⟪f v, v⟫_ℝ = ⟪f v - f 0, v⟫_ℝ := by rw [hf0, sub_zero]
      _ ≤ ‖f v - f 0‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ((M : ℝ) * ‖v - 0‖) * ‖v‖ := by
          gcongr; simpa only [dist_eq_norm] using hf_lip.dist_le_mul v 0
      _ = (M : ℝ) * ‖v‖ ^ 2 := by rw [sub_zero, mul_assoc, sq]
  have hM_lt : (M : ℝ) < d_v * principalEigenvalue hJ Ω hΩb hΩne := (div_lt_iff₀ hβ₁).1 h_thresh
  have hsq : ‖v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])

/-- Under the hypotheses of `eq_zero_of_stationary_L2`, $v = 0$ is the unique stationary solution
of $d_v \mathcal{L} v + f(v) = 0$ in $L^2(\Omega)$. -/
theorem existsUnique_stationary_L2 {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hf0 : f 0 = 0) {M : ℝ≥0} (hf_lip : LipschitzWith M f)
    {d_v : ℝ} (hd_v : 0 < d_v)
    (h_thresh : (M : ℝ) / principalEigenvalue hJ Ω hΩb hΩne < d_v) :
    ∃! v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      d_v • dispersalOpL2 hJ Ω hΩb v + f v = 0 :=
  ⟨0, by simp [hf0], fun _ hv ↦
    eq_zero_of_stationary_L2 hn hJ Ω hΩb hΩne hf0 hf_lip hd_v h_thresh hv⟩

private theorem eq_zero_of_stationary_cZeroOmega_of_bound {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {f : CZeroOmega Ω → CZeroOmega Ω} {M : ℝ}
    (hf_bound : ∀ u, ‖CZeroOmega.toLp Ω 2 hΩb (f u)‖ ≤ M * ‖CZeroOmega.toLp Ω 2 hΩb u‖)
    {d_v : ℝ} (hd_v : 0 < d_v) (h_thresh : M / principalEigenvalue hJ Ω hΩb hΩne < d_v)
    {v : CZeroOmega Ω} (hv : d_v • dispersalOp hJ Ω hΩb v + f v = 0) : v = 0 := by
  by_contra hv0
  let vL := CZeroOmega.toLp Ω 2 hΩb v
  have hvL_pos : 0 < ‖vL‖ := norm_pos_iff.2 fun h0 ↦ hv0 ((cZeroOmega_toLp_eq_zero_iff hΩb v).1 h0)
  have hβ₁ : 0 < principalEigenvalue hJ Ω hΩb hΩne := principalEigenvalue_pos hn hJ Ω hΩb hΩne
  have hv_eq : d_v • dispersalOpL2 hJ Ω hΩb vL + CZeroOmega.toLp Ω 2 hΩb (f v) = 0 := by
    have hmap := congrArg (CZeroOmega.toLp Ω 2 hΩb) hv
    rwa [map_add, map_smul, map_zero, ← dispersalOpL2_comp_toLp hJ Ω hΩb v] at hmap
  have hfeq : CZeroOmega.toLp Ω 2 hΩb (f v) = d_v • -(dispersalOpL2 hJ Ω hΩb vL) := by
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_right hv_eq
  have h_lhs : d_v * principalEigenvalue hJ Ω hΩb hΩne * ‖vL‖ ^ 2 ≤
      ⟪CZeroOmega.toLp Ω 2 hΩb (f v), vL⟫_ℝ := by
    rw [hfeq, real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (principalEigenvalue_mul_norm_sq_le hJ Ω hΩb hΩne vL) hd_v.le
  have h_rhs : ⟪CZeroOmega.toLp Ω 2 hΩb (f v), vL⟫_ℝ ≤ M * ‖vL‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hf_bound v) (norm_nonneg _)).trans_eq (by ring))
  have hM_lt : M < d_v * principalEigenvalue hJ Ω hΩb hΩne := (div_lt_iff₀ hβ₁).1 h_thresh
  have hsq_pos : 0 < ‖vL‖ ^ 2 := sq_pos_of_pos hvL_pos
  nlinarith

/-- Continuous-space extinction criterion: if $f : C_{0,\Omega}(\mathbb{R}^n) \to
C_{0,\Omega}(\mathbb{R}^n)$ satisfies $f(0) = 0$ and is $M$-Lipschitz with respect to the
$L^2(\Omega)$ norm, and $d_v > M / \beta_1(\Omega)$, then any stationary solution
$v \in C_{0,\Omega}(\mathbb{R}^n)$ of $d_v \mathcal{L} v + f(v) = 0$ vanishes identically. -/
theorem eq_zero_of_stationary_cZeroOmega {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {f : CZeroOmega Ω → CZeroOmega Ω} (hf0 : f 0 = 0) {M : ℝ}
    (hLip : ∀ u₁ u₂ : CZeroOmega Ω,
      ‖CZeroOmega.toLp Ω 2 hΩb (f u₁ - f u₂)‖ ≤
        (M : ℝ) * ‖CZeroOmega.toLp Ω 2 hΩb (u₁ - u₂)‖)
    {d_v : ℝ} (hd_v : 0 < d_v) (h_thresh : M / principalEigenvalue hJ Ω hΩb hΩne < d_v)
    {v : CZeroOmega Ω} (hv : d_v • dispersalOp hJ Ω hΩb v + f v = 0) : v = 0 := by
  refine eq_zero_of_stationary_cZeroOmega_of_bound hn hJ Ω hΩb hΩne (fun u ↦ ?_) hd_v
    h_thresh hv
  calc ‖CZeroOmega.toLp Ω 2 hΩb (f u)‖
      = ‖CZeroOmega.toLp Ω 2 hΩb (f u - f 0)‖ := by rw [hf0, sub_zero]
    _ ≤ (M : ℝ) * ‖CZeroOmega.toLp Ω 2 hΩb (u - 0)‖ := hLip u 0
    _ = M * ‖CZeroOmega.toLp Ω 2 hΩb u‖ := by rw [sub_zero]

/-- Under the hypotheses of `eq_zero_of_stationary_cZeroOmega`, $v = 0$ is the unique stationary
solution of $d_v \mathcal{L} v + f(v) = 0$ in $C_{0,\Omega}(\mathbb{R}^n)$. -/
theorem existsUnique_stationary_cZeroOmega {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {f : CZeroOmega Ω → CZeroOmega Ω} (hf0 : f 0 = 0) {M : ℝ}
    (hLip : ∀ u₁ u₂ : CZeroOmega Ω,
      ‖CZeroOmega.toLp Ω 2 hΩb (f u₁ - f u₂)‖ ≤
        (M : ℝ) * ‖CZeroOmega.toLp Ω 2 hΩb (u₁ - u₂)‖)
    {d_v : ℝ} (hd_v : 0 < d_v) (h_thresh : M / principalEigenvalue hJ Ω hΩb hΩne < d_v) :
    ∃! v : CZeroOmega Ω, d_v • dispersalOp hJ Ω hΩb v + f v = 0 :=
  ⟨0, by simp [hf0], fun _ hv ↦
    eq_zero_of_stationary_cZeroOmega hn hJ Ω hΩb hΩne hf0 hLip hd_v h_thresh hv⟩

/-- Klausmeier reaction extinction corollary: if a water map $w : C_{0,\Omega}(\mathbb{R}^n) \to
C_{0,\Omega}(\mathbb{R}^n)$ satisfies $0 \le w(u)(x) \le A$, $B \ge 0$, $\|v\| \le R$, and
$d_v > (A R + B) / \beta_1(\Omega)$, then any stationary solution of $d_v \mathcal{L} v +
v^2 w(v) - B v = 0$ vanishes identically. -/
theorem eq_zero_of_klausmeier_stationary {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {w : CZeroOmega Ω → CZeroOmega Ω} {A B R d_v : ℝ}
    (hw : ∀ u x, 0 ≤ w u x ∧ w u x ≤ A) (hB : 0 ≤ B)
    (hd_v : 0 < d_v) {v : CZeroOmega Ω} (hv_norm : ‖v‖ ≤ R)
    (h_thresh : (A * R + B) / principalEigenvalue hJ Ω hΩb hΩne < d_v)
    (hv : d_v • dispersalOp hJ Ω hΩb v + ((v.mul v).mul (w v) - B • v) = 0) : v = 0 := by
  have hA : 0 ≤ A := (hw v 0).1.trans (hw v 0).2
  have hR : 0 ≤ R := (norm_nonneg v).trans hv_norm
  let f : CZeroOmega Ω → CZeroOmega Ω := fun u ↦ (v.mul u).mul (w v) - B • u
  have hf_bound : ∀ u, ‖CZeroOmega.toLp Ω 2 hΩb (f u)‖ ≤
      (A * R + B) * ‖CZeroOmega.toLp Ω 2 hΩb u‖ := fun u ↦ by
    refine cZeroOmega_norm_toLp_le_mul_of_le hΩb (by positivity) fun x _ ↦ ?_
    change |v x * u x * w v x - B * u x| ≤ (A * R + B) * |u x|
    calc |v x * u x * w v x - B * u x| ≤ |v x * u x * w v x| + |B * u x| := abs_sub _ _
      _ = |v x| * |u x| * |w v x| + B * |u x| := by simp [abs_mul, abs_of_nonneg hB]
      _ ≤ R * |u x| * A + B * |u x| := by
          gcongr
          · exact (v.norm_apply_le x).trans hv_norm
          · rw [abs_of_nonneg (hw v x).1]; exact (hw v x).2
      _ = (A * R + B) * |u x| := by ring
  exact eq_zero_of_stationary_cZeroOmega_of_bound hn hJ Ω hΩb hΩne hf_bound hd_v h_thresh hv

/-- Sharp Klausmeier reaction extinction corollary: since $-B \langle v, v \rangle \le 0$, the
sharper threshold $d_v > (A R) / \beta_1(\Omega)$ suffices to force $v = 0$. -/
theorem eq_zero_of_klausmeier_stationary_sharp {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {w : CZeroOmega Ω → CZeroOmega Ω} {A B R d_v : ℝ}
    (hw : ∀ u x, 0 ≤ w u x ∧ w u x ≤ A) (hB : 0 ≤ B)
    (hd_v : 0 < d_v) {v : CZeroOmega Ω} (hv_norm : ‖v‖ ≤ R)
    (h_thresh : (A * R) / principalEigenvalue hJ Ω hΩb hΩne < d_v)
    (hv : d_v • dispersalOp hJ Ω hΩb v + ((v.mul v).mul (w v) - B • v) = 0) : v = 0 := by
  by_contra hv0
  let vL := CZeroOmega.toLp Ω 2 hΩb v
  have hvL_pos : 0 < ‖vL‖ := norm_pos_iff.2 fun h0 ↦ hv0 ((cZeroOmega_toLp_eq_zero_iff hΩb v).1 h0)
  have hβ₁ : 0 < principalEigenvalue hJ Ω hΩb hΩne := principalEigenvalue_pos hn hJ Ω hΩb hΩne
  have hA : 0 ≤ A := (hw v 0).1.trans (hw v 0).2
  let f : CZeroOmega Ω → CZeroOmega Ω := fun u ↦ (u.mul u).mul (w u) - B • u
  have hv_eq : d_v • dispersalOpL2 hJ Ω hΩb vL + CZeroOmega.toLp Ω 2 hΩb (f v) = 0 := by
    have hmap := congrArg (CZeroOmega.toLp Ω 2 hΩb) hv
    rwa [map_add, map_smul, map_zero, ← dispersalOpL2_comp_toLp hJ Ω hΩb v] at hmap
  have hfeq : CZeroOmega.toLp Ω 2 hΩb (f v) = d_v • -(dispersalOpL2 hJ Ω hΩb vL) := by
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_right hv_eq
  have h_lhs : d_v * principalEigenvalue hJ Ω hΩb hΩne * ‖vL‖ ^ 2 ≤
      ⟪CZeroOmega.toLp Ω 2 hΩb (f v), vL⟫_ℝ := by
    rw [hfeq, real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (principalEigenvalue_mul_norm_sq_le hJ Ω hΩb hΩne vL) hd_v.le
  have h_rhs : ⟪CZeroOmega.toLp Ω 2 hΩb (f v), vL⟫_ℝ ≤ (A * R) * ‖vL‖ ^ 2 := by
    have h1 : ⟪CZeroOmega.toLp Ω 2 hΩb (f v), vL⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ((f v).mul v) x := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩb (f v),
        CZeroOmega.coeFn_toLp Ω 2 hΩb v] with x hfx hvx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, hfx, hvx,
        CZeroOmega.mul_apply]
    have h2 : (A * R) * ‖vL‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ((A * R) • (v.mul v)) x := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩb v] with x hvx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hvx, CZeroOmega.smul_apply,
        CZeroOmega.mul_apply]
    rw [h1, h2]
    refine setIntegral_mono_on (cZeroOmega_integrableOn hΩb ((f v).mul v))
      (cZeroOmega_integrableOn hΩb ((A * R) • (v.mul v))) Ω.isOpen.measurableSet fun x _ ↦ ?_
    change (v x * v x * w v x - B * v x) * v x ≤ (A * R) * (v x * v x)
    have hpt1 : v x * (v x ^ 2 * w v x) ≤ |v x| * (v x ^ 2 * A) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (sq_nonneg _) (hw v x).1)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw v x).2 (sq_nonneg _))
          (abs_nonneg _))
    have hpt2 : |v x| * (v x ^ 2 * A) ≤ R * (v x ^ 2 * A) :=
      mul_le_mul_of_nonneg_right ((v.norm_apply_le x).trans hv_norm) (mul_nonneg (sq_nonneg _) hA)
    have hB_nonneg : 0 ≤ B * v x ^ 2 := mul_nonneg hB (sq_nonneg _)
    linarith [show (v x * v x * w v x - B * v x) * v x = v x * (v x ^ 2 * w v x) - B * v x ^ 2
        by ring, show (A * R) * (v x * v x) = R * (v x ^ 2 * A) by ring]
  have hM_lt : A * R < d_v * principalEigenvalue hJ Ω hΩb hΩne := (div_lt_iff₀ hβ₁).1 h_thresh
  have hsq_pos : 0 < ‖vL‖ ^ 2 := sq_pos_of_pos hvL_pos
  nlinarith

end ExtinctionApriori

/-! ### Critical patch size and large-ball eigenvalue decay -/

section CriticalPatchSize

/-- Threshold extinction for large dispersal on a fixed patch: for any $M$-Lipschitz nonlinearity
$f$ with $f(0) = 0$, there exists a critical dispersal rate $D_{\mathrm{crit}} = M / \beta_1(\Omega)
\ge 0$ above which $v = 0$ is the unique stationary solution in $L^2(\Omega)$. -/
theorem exists_dispersal_threshold_extinction {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hf0 : f 0 = 0) {M : ℝ≥0} (hf_lip : LipschitzWith M f) :
    ∃ D_crit ≥ 0, ∀ {d_v : ℝ}, D_crit < d_v →
      ∃! v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        d_v • dispersalOpL2 hJ Ω hΩb v + f v = 0 := by
  have hβ₁ : 0 < principalEigenvalue hJ Ω hΩb hΩne := principalEigenvalue_pos hn hJ Ω hΩb hΩne
  refine ⟨(M : ℝ) / principalEigenvalue hJ Ω hΩb hΩne, div_nonneg M.2 hβ₁.le, fun {d_v} hgt ↦ ?_⟩
  exact existsUnique_stationary_L2 hn hJ Ω hΩb hΩne hf0 hf_lip
    (lt_of_le_of_lt (div_nonneg M.2 hβ₁.le) hgt) hgt

/-- Strict domain monotonicity of the principal eigenvalue $\beta_1(\Omega)$ under inclusion into
a larger connected bounded open patch with positive differential volume. -/
theorem principalEigenvalue_strictAnti_patch {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))} (hle : Ω₁ ≤ Ω₂)
    (hΩ₂b : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ₁ne : (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconn : IsPreconnected (Ω₂ : Set (EuclideanSpace ℝ (Fin n))))
    (hvol : 0 < volume ((Ω₂ : Set (EuclideanSpace ℝ (Fin n))) \
      (Ω₁ : Set (EuclideanSpace ℝ (Fin n))))) :
    principalEigenvalue hJ Ω₂ hΩ₂b (hΩ₁ne.mono hle) <
      principalEigenvalue hJ Ω₁ (hΩ₂b.subset hle) hΩ₁ne :=
  principalEigenvalue_strictAnti hJ hle hΩ₂b hΩ₁ne hconn hvol

/-- Principal eigenvalue of $-\mathcal{L}$ on the open ball $B_R(0) \subset \mathbb{R}^n$,
extended by $0$ for $R \le 0$. -/
@[expose]
def ballPrincipalEigenvalue {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) (R : ℝ) : ℝ :=
  if hR : 0 < R then
    principalEigenvalue hJ ⟨ball 0 R, isOpen_ball⟩ isBounded_ball (nonempty_ball.2 hR)
  else 0

/-- Simplification of `ballPrincipalEigenvalue` for positive ball radius $R > 0$. -/
@[simp]
theorem ballPrincipalEigenvalue_of_pos {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : IsKlausmeierKernel J) {R : ℝ} (hR : 0 < R) :
    ballPrincipalEigenvalue hJ R =
      principalEigenvalue hJ ⟨ball 0 R, isOpen_ball⟩ isBounded_ball (nonempty_ball.2 hR) :=
  dite_eq_left hR

/-- Quantitative upper bound for the principal eigenvalue on balls $B_R(0) \subset \mathbb{R}^n$
with $n \ge 1$ and $R > 0$, via the Lipschitz radial tent test function
$g_R(x) = \max(1 - \|x\| / R, 0)$:
$\beta_1(B_R(0)) \le 4 \cdot 2^n \left(\int_{\mathbb{R}^n} J(z)\|z\|^2\,dz\right) / R^2$. -/
theorem principalEigenvalue_ball_le {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J) {R : ℝ} (hR : 0 < R) :
    principalEigenvalue hJ ⟨ball 0 R, isOpen_ball⟩ isBounded_ball (nonempty_ball.2 hR) ≤
      4 * (2 : ℝ) ^ n * (∫ z, J z * ‖z‖ ^ 2) / R ^ 2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R, isOpen_ball⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (1 - ‖x‖ / R) 0
  have hg_cont : Continuous g :=
    (continuous_const.sub (continuous_norm.div_const R)).max continuous_const
  have hg_nonneg : ∀ x, 0 ≤ g x := fun _ ↦ le_max_right _ _
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦
    max_le (sub_le_self _ (div_nonneg (norm_nonneg _) hR.le)) zero_le_one
  have hg_zero : ∀ x, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n))) → g x = 0 := fun x hx ↦
    max_eq_right (sub_nonpos.2 ((one_le_div hR).2
      (by simpa [Ω, mem_ball_zero_iff, not_lt] using hx)))
  have hg_half : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), (1 / 2 : ℝ) ≤ g x :=
    fun x hx ↦ le_max_of_le_left <| by
      have hnorm : ‖x‖ < R / 2 := by simpa [mem_ball_zero_iff] using hx
      linarith [(div_lt_iff₀ hR).2 (by linarith : ‖x‖ < 1 / 2 * R)]
  have hg_lip : ∀ x y, |g x - g y| ≤ ‖x - y‖ / R := fun x y ↦ by
    have h_abs : |(1 - ‖x‖ / R) - (1 - ‖y‖ / R)| ≤ ‖x - y‖ / R := by
      rw [show (1 - ‖x‖ / R) - (1 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R by ring, abs_div, abs_of_pos hR]
      have h2 := abs_norm_sub_norm_le y x; rw [norm_sub_rev] at h2
      exact div_le_div_of_nonneg_right h2 hR.le
    dsimp only [g]
    by_cases hx : 0 ≤ 1 - ‖x‖ / R <;> by_cases hy : 0 ≤ 1 - ‖y‖ / R
    · rwa [max_eq_left hx, max_eq_left hy]
    · rw [not_le] at hy; rw [max_eq_left hx, max_eq_right hy.le, sub_zero, abs_of_nonneg hx]
      exact (show 1 - ‖x‖ / R ≤ (1 - ‖x‖ / R) - (1 - ‖y‖ / R) by linarith).trans
        ((le_abs_self _).trans h_abs)
    · rw [not_le] at hx
      rw [max_eq_right hx.le, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      exact (show 1 - ‖y‖ / R ≤ -((1 - ‖x‖ / R) - (1 - ‖y‖ / R)) by linarith).trans
        ((neg_le_abs _).trans h_abs)
    · rw [not_le] at hx hy; rw [max_eq_right hx.le, max_eq_right hy.le, sub_self, abs_zero]
      exact div_nonneg (norm_nonneg _) hR.le
  have hball_fin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) < ∞ :=
    measure_lt_top_of_isBounded (Ω := Ω) isBounded_ball
  have hball_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' hball_fin.ne
  have hg_memLp : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (eLpNorm_le_of_ae_bound (C := (1 : ℝ)) hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg_nonneg x)]; exact hg_le_one x)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (Measure.restrict_apply_univ _ ▸ hball_fin).ne) ENNReal.ofReal_lt_top)
  let v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := hg_memLp.toLp g
  have hv_ae_Ω : (v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g :=
    hg_memLp.coeFn_toLp
  have hv_ae_vol : (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v =ᵐ[volume] g := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hv_ae_Ω] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxΩ, hx hxΩ]
    · rw [Set.indicator_of_notMem hxΩ, hg_zero x hxΩ]
  have hball_half : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2)) =
      (1 / 2 : ℝ) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    have hmul := Measure.addHaar_ball_mul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 2) R
    rw [show (1 / 2 : ℝ) * R = R / 2 by ring, finrank_euclideanSpace_fin] at hmul
    rw [measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hg2_int_ball : IntegrableOn (fun x ↦ g x ^ 2) (ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin.ne)).mono'
      (hg_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hg_nonneg x, hg_le_one x])
  have hv_norm_lb : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ ‖v‖ ^ 2 := by
    have hv_eq_int : ‖v‖ ^ 2 = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hv_ae_Ω.mono fun x hx ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx, sq]
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) R := ball_subset_ball (by linarith)
    have h_const : (1 / 4 : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2)) =
        ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), (1 / 4 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    have h_le1 : ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), (1 / 4 : ℝ) ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), g x ^ 2 :=
      setIntegral_mono_on (integrableOn_const (hs := ((measure_mono hsub).trans_lt hball_fin).ne))
        (hg2_int_ball.mono_set hsub) measurableSet_ball fun x hx ↦ by nlinarith [hg_half x hx]
    have h_le2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2), g x ^ 2 ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, g x ^ 2 :=
      setIntegral_mono_set hg2_int_ball (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset
    rw [hv_eq_int, show (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      (1 / 4) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2)) by rw [hball_half]; ring]
    exact h_const.trans_le (h_le1.trans h_le2)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ‖v‖ ^ 2 := lt_of_lt_of_le (by positivity) hv_norm_lb
    rw [h0, norm_zero, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
  have hg2_int_vol : Integrable (fun x ↦ g x ^ 2) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : EuclideanSpace ℝ (Fin n)) R),
      integrableOn_union]
    exact ⟨hg2_int_ball, integrableOn_zero.congr_fun
      (fun x hx ↦ by rw [hg_zero x hx, zero_pow two_ne_zero])
      isOpen_ball.isClosed_compl.measurableSet⟩
  have h_prod_left : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * g p.1 ^ 2) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun x y ↦ J (x - y) * g x ^ 2)
        (volume.prod volume) :=
      ((hJ.continuous.comp (continuous_fst.sub continuous_snd)).mul
        ((hg_cont.pow 2).comp continuous_fst)).aestronglyMeasurable
    change Integrable (Function.uncurry fun x y ↦ J (x - y) * g x ^ 2) (volume.prod volume)
    rw [integrable_prod_iff hm]
    refine ⟨Eventually.of_forall fun x ↦ by simpa only [Function.uncurry_apply_pair] using
        (integrable_kernel_sub_left hJ x).mul_const (g x ^ 2),
      hg2_int_vol.congr (Eventually.of_forall fun x ↦ ?_)⟩
    have hnrm : (fun y ↦ ‖J (x - y) * g x ^ 2‖) = fun y ↦ J (x - y) * g x ^ 2 :=
      funext fun y ↦ Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (sq_nonneg _))
    simp_rw [Function.uncurry_apply_pair, hnrm, integral_mul_const, integral_kernel_sub_left hJ x,
      one_mul]
  have h_prod_right : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * g p.2 ^ 2) (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_of_integrable
      h_prod_left).congr (Eventually.of_forall fun p ↦ by
        simp only [Function.comp_apply, Prod.swap]; rw [← neg_sub, hJ.symm])
  have h_prod_diff : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * (g p.1 - g p.2) ^ 2) (volume.prod volume) := by
    refine ((h_prod_left.add h_prod_right).const_mul 2).mono'
      ((hJ.continuous.comp (continuous_fst.sub continuous_snd)).mul
        (((hg_cont.comp continuous_fst).sub
          (hg_cont.comp continuous_snd)).pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (sq_nonneg _))]
    have hsq : (g x - g y) ^ 2 ≤ 2 * (g x ^ 2 + g y ^ 2) := by nlinarith [sq_nonneg (g x + g y)]
    calc J (x - y) * (g x - g y) ^ 2 ≤ J (x - y) * (2 * (g x ^ 2 + g y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (hJ.nonneg _)
      _ = 2 * (J (x - y) * g x ^ 2 + J (x - y) * g y ^ 2) := by ring
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ J p.2 * (g p.1 - g (p.1 - p.2)) ^ 2
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((hJ.continuous.comp continuous_snd).mul
      (((hg_cont.comp continuous_fst).sub
        (hg_cont.comp (continuous_fst.sub continuous_snd))).pow 2)).aestronglyMeasurable
  have hS_bound : ∀ z : EuclideanSpace ℝ (Fin n), Integrable (fun x ↦ F (x, z)) volume ∧
      ∫ x, ‖F (x, z)‖ ≤ (2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) / R ^ 2) *
        (J z * ‖z‖ ^ 2) := fun z ↦ by
    let S : Set (EuclideanSpace ℝ (Fin n)) := ball 0 R ∪ ball z R
    have hS_meas : MeasurableSet S := measurableSet_ball.union measurableSet_ball
    have hS_fin : volume S < ∞ := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨hball_fin, (Measure.addHaar_ball_center volume z R).symm ▸ hball_fin⟩)
    have hS_real : volume.real S ≤ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
      have h1 := measure_union_le (μ := volume) (ball (0 : EuclideanSpace ℝ (Fin n)) R) (ball z R)
      rw [Measure.addHaar_ball_center volume z R] at h1
      have h2 := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hball_fin, hball_fin⟩).ne h1
      rw [ENNReal.toReal_add hball_fin.ne hball_fin.ne] at h2
      simpa only [measureReal_def, two_mul] using h2
    have hF_pt : ∀ x, 0 ≤ F (x, z) ∧ F (x, z) ≤ J z * (‖z‖ ^ 2 / R ^ 2) := fun x ↦ by
      refine ⟨mul_nonneg (hJ.nonneg _) (sq_nonneg _), mul_le_mul_of_nonneg_left ?_ (hJ.nonneg _)⟩
      have hdiff := hg_lip x (x - z); rw [sub_sub_cancel] at hdiff
      simpa only [div_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hF_supp : ∀ x, x ∉ S → F (x, z) = 0 := fun x hxS ↦ by
      have hx1 : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R := fun h ↦ hxS (Or.inl h)
      have hx2 : x - z ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R := fun h ↦
        hxS (Or.inr (by simpa [mem_ball, dist_eq_norm] using h))
      simp [F, hg_zero x hx1, hg_zero (x - z) hx2]
    have hF_int : Integrable (fun x ↦ F (x, z)) volume := by
      have hFz_meas : AEStronglyMeasurable (fun x ↦ F (x, z)) (volume.restrict S) :=
        ((continuous_const (y := J z)).mul ((hg_cont.sub (hg_cont.comp
          (continuous_id.sub continuous_const))).pow 2)).aestronglyMeasurable
      have h_on : IntegrableOn (fun x ↦ F (x, z)) S :=
        (integrableOn_const (C := J z * (‖z‖ ^ 2 / R ^ 2)) (hs := hS_fin.ne)).mono'
          hFz_meas (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hF_pt x).1]; exact (hF_pt x).2)
      rw [← integrableOn_univ, ← Set.union_compl_self S, integrableOn_union]
      exact ⟨h_on, integrableOn_zero.congr_fun (fun x hx ↦ (hF_supp x hx).symm) hS_meas.compl⟩
    refine ⟨hF_int, ?_⟩
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hF_pt x).1),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hF_supp x hx]
    have h_le_S : ∫ x in S, F (x, z) ≤ volume.real S * (J z * (‖z‖ ^ 2 / R ^ 2)) :=
      (setIntegral_mono_on hF_int.integrableOn (integrableOn_const (hs := hS_fin.ne))
        hS_meas fun x _ ↦ (hF_pt x).2).trans_eq (by rw [setIntegral_const, smul_eq_mul])
    exact h_le_S.trans ((mul_le_mul_of_nonneg_right hS_real
      (mul_nonneg (hJ.nonneg _) (by positivity))).trans_eq (by ring))
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall fun z ↦ (hS_bound z).1,
      (hJ.integrable_mul_norm_sq.const_mul
        (2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) / R ^ 2)).mono' ?_
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hS_bound z).2)⟩
    simpa [Function.comp_def, Prod.swap] using hF_meas.norm.prod_swap.integral_prod_right'
  have h_inner_ub : ⟪-(dispersalOpL2 hJ Ω isBounded_ball v), v⟫_ℝ ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) / R ^ 2 * (∫ z, J z * ‖z‖ ^ 2) := by
    rw [inner_neg_dispersalOpL2_self_eq hJ Ω isBounded_ball v]
    have h_congr : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.1 -
          (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator v p.2) ^ 2 =
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          J (p.1 - p.2) * (g p.1 - g p.2) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hv_ae_vol,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hv_ae_vol] with p hp1 hp2
      dsimp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2]
    have h_fubini : ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        J (p.1 - p.2) * (g p.1 - g p.2) ^ 2 = ∫ z, ∫ x, F (x, z) := by
      rw [Measure.volume_eq_prod, integral_prod _ h_prod_diff]
      have hx_eq : ∀ x, ∫ y, J (x - y) * (g x - g y) ^ 2 = ∫ z, F (x, z) := fun x ↦ by
        simpa only [F, sub_sub_cancel] using integral_sub_left_eq_self
          (fun z ↦ J z * (g x - g (x - z)) ^ 2) volume x
      simp_rw [hx_eq]
      exact integral_integral_swap hF_int
    have h_int_F : ∫ z, ∫ x, F (x, z) ≤
        ∫ z, (2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) / R ^ 2) *
          (J z * ‖z‖ ^ 2) :=
      integral_mono hF_int.integral_prod_right (hJ.integrable_mul_norm_sq.const_mul _) fun z ↦ by
        have hnonneg : (fun x ↦ ‖F (x, z)‖) = fun x ↦ F (x, z) :=
          funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (sq_nonneg _))
        simpa only [hnonneg] using (hS_bound z).2
    rw [h_congr, h_fubini]
    exact (mul_le_mul_of_nonneg_left h_int_F (by norm_num)).trans_eq
      (by rw [integral_const_mul]; ring)
  have hβ_le : principalEigenvalue hJ Ω isBounded_ball (nonempty_ball.2 hR) ≤
      ⟪-(dispersalOpL2 hJ Ω isBounded_ball v), v⟫_ℝ / ‖v‖ ^ 2 :=
    (isLeast_rayleighQuotient_neg_dispersalOpL2 hJ Ω isBounded_ball (nonempty_ball.2 hR)).2
      ⟨v, hv_ne, rfl⟩
  have h_num_nonneg : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) / R ^ 2 *
      (∫ z, J z * ‖z‖ ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _))
  refine hβ_le.trans ((div_le_div₀ h_num_nonneg h_inner_ub (by positivity) hv_norm_lb).trans_eq ?_)
  rw [show (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]
  field_simp [hball_pos.ne', hR.ne']

/-- Convergence of the principal eigenvalue on balls $B_R(0) \subset \mathbb{R}^n$ to $0$ as
$R \to \infty$ (via `ballPrincipalEigenvalue`). -/
theorem tendsto_principalEigenvalue_ball_atTop {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J) :
    Tendsto (ballPrincipalEigenvalue hJ) atTop (𝓝 0) := by
  let C : ℝ := 4 * (2 : ℝ) ^ n * (∫ z, J z * ‖z‖ ^ 2)
  have h_upper : Tendsto (fun R : ℝ ↦ C / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [ballPrincipalEigenvalue_of_pos hJ hR]
    exact (principalEigenvalue_pos hn hJ ⟨ball 0 R, isOpen_ball⟩ isBounded_ball
      (nonempty_ball.2 hR)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [ballPrincipalEigenvalue_of_pos hJ hR]
    exact principalEigenvalue_ball_le hJ hR

/-- Alternative `Tendsto` formulation on `R ↦ max R 1` without conditional branching. -/
theorem tendsto_principalEigenvalue_ball_max_atTop {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J) :
    Tendsto (fun R : ℝ ↦ principalEigenvalue hJ ⟨ball 0 (max R 1), isOpen_ball⟩
      isBounded_ball (nonempty_ball.2 (by positivity))) atTop (𝓝 0) := by
  refine (tendsto_principalEigenvalue_ball_atTop hn hJ).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hmax : max R 1 = R := max_eq_left hR
  simp_rw [hmax]
  exact ballPrincipalEigenvalue_of_pos hJ (lt_of_lt_of_le zero_lt_one hR)

/-- For any positive threshold $\beta > 0$, there exists a critical radius $R_0 > 0$ such that
for all $R \ge R_0$, the principal eigenvalue on $B_R(0)$ satisfies $\beta_1(B_R(0)) < \beta$. -/
theorem exists_ball_principalEigenvalue_lt {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {β : ℝ} (hβ : 0 < β) :
    ∃ R₀ > 0, ∀ {R : ℝ} (hR : 0 < R), R₀ ≤ R →
      principalEigenvalue hJ ⟨ball 0 R, isOpen_ball⟩ isBounded_ball (nonempty_ball.2 hR) < β := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    ((tendsto_principalEigenvalue_ball_atTop hn hJ).eventually (gt_mem_nhds hβ))
  refine ⟨max R₁ 1, by positivity, fun {R} hR hle ↦ ?_⟩
  have h := hR₁ R ((le_max_left R₁ 1).trans hle)
  rwa [ballPrincipalEigenvalue_of_pos hJ hR] at h

/-- Critical patch radius for fixed dispersal: given $M > 0$ and $d_v > 0$, there exists $R > 0$
such that $\beta_1(B_R(0)) < M / d_v$ (so $d_v < M / \beta_1(B_R(0))$). -/
theorem exists_ball_principalEigenvalue_lt_div {n : ℕ} (hn : 0 < n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : IsKlausmeierKernel J)
    {M d_v : ℝ} (hM : 0 < M) (hd_v : 0 < d_v) :
    ∃ (R : ℝ) (hR : 0 < R),
      principalEigenvalue hJ ⟨ball 0 R, isOpen_ball⟩ isBounded_ball (nonempty_ball.2 hR) <
        M / d_v := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_ball_principalEigenvalue_lt hn hJ (div_pos hM hd_v)
  exact ⟨R₀, hR₀, hball hR₀ le_rfl⟩

end CriticalPatchSize

end Papers.arxiv_2601_06681
