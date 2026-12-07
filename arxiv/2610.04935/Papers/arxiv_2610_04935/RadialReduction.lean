module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wang, Zhaoyang Yin, "Normalized
   solutions to critical and supercritical Schrödinger equations in a ball", arXiv:2610.04935,
   https://arxiv.org/abs/2610.04935v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_04935.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Reduction, Pohozaev Identity, and Multiplier Sign on the Unit Ball

This module establishes the equivalence between classical radial Dirichlet solutions on the
Euclidean unit ball `B₁ ⊂ ℝ^N` and one-dimensional radial boundary value problems on `[0, 1]`,
polar integration for the `L²` mass `ballMass`, the radial Nehari and Pohozaev identities,
Cauchy uniqueness at interior/boundary radii and at the singular origin `r = 0`, and strict
negativity `λ < 0` of the Lagrange multiplier together with `u(0) ≠ 0` for nontrivial radial
solutions in the critical and supercritical regimes (`p ≥ p_c`, `N ≥ 3`).

## Main declarations

* `Papers.arxiv_2610_04935.radialBasisZero`, `Papers.arxiv_2610_04935.radialSlice`,
  `Papers.arxiv_2610_04935.radialLift`: canonical unit vector `e₀`, radial slice `r ↦ u(r e₀)`,
  and radial lift `x ↦ v ‖x‖` on `EuclideanSpace ℝ (Fin N)`.
* `Papers.arxiv_2610_04935.contDiff_two_radialLift`,
  `Papers.arxiv_2610_04935.laplacian_radialLift_ne_zero`,
  `Papers.arxiv_2610_04935.laplacian_radialLift_zero`: `C²` regularity and Euclidean Laplacian of
  radial lifts of even `C²(ℝ)` profiles, both away from and at the origin.
* `Papers.arxiv_2610_04935.memUnitBallH01_of_contDiffOn_closedBall`,
  `Papers.arxiv_2610_04935.isRadialDirichletSol_radialLift`,
  `Papers.arxiv_2610_04935.ballMass_of_isRadial`,
  `Papers.arxiv_2610_04935.ballMass_radialLift`: vanishing-boundary criterion for `H₀¹(B₁)` and
  spherical-coordinate `L²` mass formula.
* `Papers.arxiv_2610_04935.IsOneDimRadialSol`,
  `Papers.arxiv_2610_04935.IsRadialDirichletSol.isOneDimRadialSol`,
  `Papers.arxiv_2610_04935.exists_even_c2_and_isRadialDirichletSol_of_isOneDimRadialSol`:
  equivalence between PDE radial Dirichlet solutions and one-dimensional radial profiles on
  `[0, 1]`.
* `Papers.arxiv_2610_04935.radial_pohozaev_identity`,
  `Papers.arxiv_2610_04935.radial_nehari_identity`: one-dimensional radial Pohozaev and Nehari
  identities on `[0, R]`.
* `Papers.arxiv_2610_04935.eqOn_zero_of_radialODE_pos_zero`,
  `Papers.arxiv_2610_04935.eqOn_of_radialODE_origin_cauchy`: Cauchy uniqueness at `r₀ ∈ (0, R]`
  and at the singular origin `r = 0`.
* `Papers.arxiv_2610_04935.lam_neg_of_isRadialDirichletSol`,
  `Papers.arxiv_2610_04935.crit_lam_neg_of_isRadialDirichletSol`,
  `Papers.arxiv_2610_04935.eval_zero_ne_zero_of_isRadialDirichletSol`: strict negativity `λ < 0`
  and nonvanishing origin value `u(0) ≠ 0` for nontrivial radial Dirichlet solutions under standard
  Lean axioms.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 79–84, 194–206, 291–318,
  379–395, 728–745, 785–787; `\label{lem:lambda}`).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open MeasureTheory Metric Set Topology InnerProductSpace Laplacian

/-! ### 1. Radial Slice and Radial Lift on `EuclideanSpace ℝ (Fin N)` -/

/-- Canonical first standard basis unit vector `e₀` in `ℝ^N` for `N ≥ 1`. -/
noncomputable def radialBasisZero {N : ℕ} (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, hN⟩ 1

/-- Unfolding identity for `radialBasisZero`. -/
theorem radialBasisZero_def {N : ℕ} (hN : 1 ≤ N) :
    radialBasisZero hN = EuclideanSpace.single ⟨0, hN⟩ 1 := by rfl

/-- The canonical radial basis vector `radialBasisZero` has unit Euclidean norm. -/
@[simp]
theorem norm_radialBasisZero {N : ℕ} (hN : 1 ≤ N) : ‖radialBasisZero hN‖ = 1 := by
  simp [radialBasisZero_def]

/-- One-dimensional radial slice `r ↦ u(r e₀)` of `u : ℝ^N → ℝ` along `radialBasisZero`. -/
noncomputable def radialSlice {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) : ℝ :=
  u (r • radialBasisZero hN)

/-- Unfolding identity for `radialSlice`. -/
theorem radialSlice_def {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) :
    radialSlice hN u r = u (r • radialBasisZero hN) := by rfl

/-- Evaluating `radialSlice` at `0` recovers `u 0`. -/
@[simp]
theorem radialSlice_zero {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    radialSlice hN u 0 = u 0 := by
  simp [radialSlice_def]

/-- The radial slice of a radial function on `ℝ^N` is an even function on `ℝ`. -/
theorem radialSlice_even {N : ℕ} {hN : 1 ≤ N} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : Function.IsRadial u) : Function.Even (radialSlice hN u) := by
  intro r
  simp only [radialSlice_def]
  exact hu (by simp [norm_smul])

/-- A radial function on `ℝ^N` is recovered from its radial slice via `u x = U ‖x‖`. -/
theorem radialSlice_norm {N : ℕ} {hN : 1 ≤ N} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : Function.IsRadial u) (x : EuclideanSpace ℝ (Fin N)) :
    radialSlice hN u ‖x‖ = u x := by
  rw [radialSlice_def]
  exact hu (by simp [norm_smul])

/-- Radial lift `x ↦ v ‖x‖` of a one-dimensional profile `v : ℝ → ℝ` to `ℝ^N`. -/
noncomputable def radialLift {N : ℕ} (v : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  v ‖x‖

/-- Unapplied unfolding identity for `radialLift`. -/
theorem radialLift_def {N : ℕ} (v : ℝ → ℝ) :
    radialLift (N := N) v = fun x ↦ v ‖x‖ := by rfl

/-- Pointwise evaluation of `radialLift`. -/
@[simp]
theorem radialLift_apply {N : ℕ} (v : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialLift v x = v ‖x‖ := by rfl

/-- Every `radialLift` is radially symmetric on `ℝ^N`. -/
theorem isRadial_radialLift {N : ℕ} (v : ℝ → ℝ) :
    Function.IsRadial (radialLift (N := N) v) :=
  Function.IsRadial.comp_norm v

/-- Slicing `radialLift v` at `r ≥ 0` recovers `v r`. -/
@[simp]
theorem radialSlice_radialLift {N : ℕ} (hN : 1 ≤ N) {v : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    radialSlice hN (radialLift v) r = v r := by
  simp [radialSlice_def, norm_smul, abs_of_nonneg hr]

/-! ### 2. `C²` Regularity and Laplacian of Even Radial Lifts -/

private lemma deriv_zero_of_even {v : ℝ → ℝ} (hd : DifferentiableAt ℝ v 0)
    (heven : Function.Even v) : deriv v 0 = 0 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ v (-r)) (-deriv v 0) 0 := by
    have hd' : HasDerivAt v (deriv v 0) (-(0 : ℝ)) := by simpa using hd.hasDerivAt
    convert hd'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun r : ℝ ↦ v (-r)) (deriv v 0) 0 := by
    rw [show (fun r : ℝ ↦ v (-r)) = v from funext fun r ↦ heven r]
    exact hd.hasDerivAt
  linarith [h1.unique h2]

private noncomputable def radialSlopeAux (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then deriv (deriv v) 0 else deriv v r / r

private lemma radialSlopeAux_mul_self {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (heven : Function.Even v) (r : ℝ) :
    radialSlopeAux v r * r = deriv v r := by
  by_cases hr : r = 0
  · subst hr
    simp [radialSlopeAux, deriv_zero_of_even (hv.differentiable (by norm_num) 0) heven]
  · simp [radialSlopeAux, hr, div_mul_cancel₀ _ hr]

private lemma continuous_radialSlopeAux {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (heven : Function.Even v) : Continuous (radialSlopeAux v) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hd1 : ContDiff ℝ 1 (deriv v) := hv.iterate_deriv' 1 1
  by_cases hr : r = 0
  · subst hr
    have hd0 : deriv v 0 = 0 :=
      deriv_zero_of_even (hv.differentiable (by norm_num) 0) heven
    have hhas : HasDerivAt (deriv v) (deriv (deriv v) 0) 0 :=
      (hd1.differentiable (by norm_num) 0).hasDerivAt
    have hsl : Filter.Tendsto (fun x : ℝ ↦ x⁻¹ * deriv v x) (𝓝[≠] 0) (𝓝 (deriv (deriv v) 0)) := by
      simpa [hd0, smul_eq_mul] using hhas.tendsto_slope_zero
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hsl
    rcases hsl ε hε with ⟨δ, hδ, hball⟩
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [radialSlopeAux, hx0, hε]
    · have hval : radialSlopeAux v x = x⁻¹ * deriv v x := by
        simp [radialSlopeAux, hx0, div_eq_inv_mul]
      rw [hval]
      simpa [radialSlopeAux] using hball hx0 hx
  · have heq : radialSlopeAux v =ᶠ[𝓝 r] fun x ↦ deriv v x / x := by
      filter_upwards [eventually_ne_nhds hr] with x hx
      simp [radialSlopeAux, hx]
    exact ContinuousAt.congr
      (hd1.continuous.continuousAt.div continuous_id.continuousAt hr) heq.symm

private lemma hasDerivAt_radialSlopeAux_of_ne {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialSlopeAux v) ((deriv (deriv v) r - radialSlopeAux v r) / r) r := by
  have hd1 : ContDiff ℝ 1 (deriv v) := hv.iterate_deriv' 1 1
  have heq : radialSlopeAux v =ᶠ[𝓝 r] fun x ↦ deriv v x / x := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    simp [radialSlopeAux, hx]
  have hd : HasDerivAt (fun x : ℝ ↦ deriv v x / x)
      ((deriv (deriv v) r * r - deriv v r * 1) / r ^ 2) r :=
    ((hd1.differentiable (by norm_num) r).hasDerivAt).div (hasDerivAt_id r) hr
  have hrw : (deriv (deriv v) r * r - deriv v r * 1) / r ^ 2 =
      (deriv (deriv v) r - radialSlopeAux v r) / r := by
    simp only [radialSlopeAux, hr, ↓reduceIte]
    field_simp
  rw [← hrw]
  exact hd.congr_of_eventuallyEq heq

private lemma norm_smulRight_innerSL_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖(innerSL ℝ x).smulRight (innerSL ℝ x)‖ ≤ ‖x‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖x‖) fun h ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, innerSL_apply_apply]
  have h1 : |⟪x, h⟫_ℝ| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
  have h2 : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
    rw [innerSL_apply_norm]
  calc
    |⟪x, h⟫_ℝ| * ‖innerSL ℝ x‖ ≤ (‖x‖ * ‖h‖) * ‖x‖ :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖x‖ ^ 2 * ‖h‖ := by ring

/-- If `v : ℝ → ℝ` is `C²` and even, then its radial lift `x ↦ v ‖x‖` on `ℝ^N` is `C²`. -/
theorem contDiff_two_radialLift {N : ℕ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (heven : Function.Even v) :
    ContDiff ℝ 2 (radialLift (N := N) v) := by
  let E := EuclideanSpace ℝ (Fin N)
  let q := radialSlopeAux v
  have hq_cont : Continuous q := continuous_radialSlopeAux hv heven
  have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hd0 : deriv v 0 = 0 := deriv_zero_of_even (hv_diff 0) heven
  let F₁ : E → E →L[ℝ] ℝ := fun x ↦ q ‖x‖ • innerSL ℝ x
  have hF₁ : ∀ x : E, HasFDerivAt (radialLift (N := N) v) (F₁ x) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      rw [show F₁ 0 = 0 by simp [F₁], hasFDerivAt_iff_isLittleO_nhds_zero]
      have hv0 : HasDerivAt v 0 0 := by simpa [hd0] using (hv_diff 0).hasDerivAt
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hv0
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      rcases Metric.eventually_nhds_iff.mp (hv0 hε) with ⟨δ, hδ, hball⟩
      exact Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ by
        have hy' : dist ‖y‖ (0 : ℝ) < δ := by simpa using hy
        simpa [radialLift_apply] using hball hy'⟩
    · have hc := (hv_diff ‖x‖).hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
      have heq : deriv v ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x) = F₁ x := by
        ext h
        have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        simp only [F₁, q, radialSlopeAux, hnx, ↓reduceIte, smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
      simpa [heq, Function.comp_def, radialLift_def] using hc
  let L₀ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let F₂ : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦
    if x = 0 then deriv (deriv v) 0 • L₀
    else q ‖x‖ • L₀ +
      ((deriv (deriv v) ‖x‖ - q ‖x‖) / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight (innerSL ℝ x)
  have hq0 : q 0 = deriv (deriv v) 0 := by simp [q, radialSlopeAux]
  have hF₂ : ∀ x : E, HasFDerivAt F₁ (F₂ x) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simp only [F₂, ↓reduceIte, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      rcases Metric.continuousAt_iff.mp
        (hq_cont.continuousAt.comp (continuous_norm (E := E)).continuousAt)
        ε hε with ⟨δ, hδ, hball⟩
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hdiff : |q ‖y‖ - deriv (deriv v) 0| ≤ ε := by
        simpa [Real.dist_eq, Function.comp_def, hq0] using (hball hy).le
      have hsub : F₁ (0 + y) - F₁ 0 - (deriv (deriv v) 0 • L₀) y =
          (q ‖y‖ - deriv (deriv v) 0) • innerSL ℝ y := by
        ext h
        simp only [zero_add, F₁, L₀, norm_zero, map_zero, zero_apply, sub_apply, smul_apply,
          smul_eq_mul]
        ring
      rw [hsub, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg y)
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hsmul := ((hasDerivAt_radialSlopeAux_of_ne hv hnx).comp_hasFDerivAt x
        (TauCeti.hasFDerivAt_norm_of_ne hx)).smul L₀.hasFDerivAt
      have heq : F₂ x = q ‖x‖ • L₀ +
          (((deriv (deriv v) ‖x‖ - q ‖x‖) / ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)).smulRight (L₀ x) := by
        simp only [F₂, hx, ↓reduceIte]
        ext h w
        simp only [L₀, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply ℝ, smul_eq_mul]
        field_simp
      rwa [heq]
  have hv''_cont : Continuous (deriv (deriv v)) :=
    (contDiff_one_iff_deriv.mp (hv.iterate_deriv' 1 1)).2
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hc1 : ContinuousAt (fun y : E ↦ (q ‖y‖ - deriv (deriv v) 0) • L₀) 0 :=
        ((hq_cont.continuousAt.comp continuous_norm.continuousAt).sub
          continuousAt_const).smul continuousAt_const
      have hc2 : ContinuousAt (fun y : E ↦ deriv (deriv v) ‖y‖ - q ‖y‖) 0 :=
        (hv''_cont.continuousAt.comp continuous_norm.continuousAt).sub
          (hq_cont.continuousAt.comp continuous_norm.continuousAt)
      rcases Metric.continuousAt_iff.mp hc1 (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
      rcases Metric.continuousAt_iff.mp hc2 (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
      refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      by_cases hy0 : y = 0
      · simp [F₂, hy0, hε]
      · have hny : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
        have hd_eq : F₂ y - F₂ 0 = (q ‖y‖ - deriv (deriv v) 0) • L₀ +
            ((deriv (deriv v) ‖y‖ - q ‖y‖) / ‖y‖ ^ 2) •
              (innerSL ℝ y).smulRight (innerSL ℝ y) := by
          simp [F₂, hy0, sub_smul, add_sub_right_comm]
        rw [dist_eq_norm, hd_eq]
        have hn1 : ‖(q ‖y‖ - deriv (deriv v) 0) • L₀‖ < ε / 2 := by
          simpa [norm_zero, hq0] using hb₁ (lt_of_lt_of_le hy (min_le_left _ _))
        have hn2 : ‖((deriv (deriv v) ‖y‖ - q ‖y‖) / ‖y‖ ^ 2) •
            (innerSL ℝ y).smulRight (innerSL ℝ y)‖ < ε / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hny]
          have hle : |deriv (deriv v) ‖y‖ - q ‖y‖| / ‖y‖ ^ 2 *
              ‖(innerSL ℝ y).smulRight (innerSL ℝ y)‖ ≤ |deriv (deriv v) ‖y‖ - q ‖y‖| :=
            (mul_le_mul_of_nonneg_left (norm_smulRight_innerSL_le y)
              (div_nonneg (abs_nonneg _) hny.le)).trans_eq (div_mul_cancel₀ _ hny.ne')
          have hlt : |deriv (deriv v) ‖y‖ - q ‖y‖| < ε / 2 := by
            simpa [norm_zero, hq0, Real.dist_eq] using hb₂ (lt_of_lt_of_le hy (min_le_right _ _))
          exact lt_of_le_of_lt hle hlt
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    · have heq : F₂ =ᶠ[𝓝 x] fun y ↦ q ‖y‖ • L₀ +
          ((deriv (deriv v) ‖y‖ - q ‖y‖) / ‖y‖ ^ 2) •
            (innerSL ℝ y).smulRight (innerSL ℝ y) := by
        filter_upwards [eventually_ne_nhds hx] with y hy using by simp [F₂, hy]
      have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hc_coef : ContinuousAt (fun y : E ↦ (deriv (deriv v) ‖y‖ - q ‖y‖) / ‖y‖ ^ 2) x :=
        ((hv''_cont.continuousAt.comp continuous_norm.continuousAt).sub
          (hq_cont.continuousAt.comp continuous_norm.continuousAt)).div
          (continuous_norm.pow 2).continuousAt hnx
      have hc_op : ContinuousAt (fun y : E ↦ (innerSL ℝ y).smulRight (innerSL ℝ y)) x := by
        have hb : IsBoundedBilinearMap ℝ
            (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
          { add_left := fun _ _ _ ↦ by ext; simp [add_smul]
            smul_left := fun _ _ _ ↦ by ext; simp [mul_smul]
            add_right := fun _ _ _ ↦ by ext; simp [smul_add]
            smul_right := fun _ _ _ ↦ by
              ext z; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]; ring
            bound := ⟨1, zero_lt_one, fun f g ↦
              ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
                simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
                  one_mul]
                exact (mul_le_mul_of_nonneg_right (f.le_opNorm z) (norm_nonneg g)).trans_eq
                  (by ring)⟩ }
        exact (hb.continuous.comp (L₀.continuous.prodMk L₀.continuous)).continuousAt
      exact ContinuousAt.congr
        (((hq_cont.continuousAt.comp continuous_norm.continuousAt).smul continuousAt_const).add
          (hc_coef.smul hc_op)) heq.symm
  have hF₁_c1 : ContDiff ℝ 1 F₁ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hF₂ x).differentiableAt, ?_⟩
    rwa [show fderiv ℝ F₁ = F₂ from funext fun x ↦ (hF₂ x).fderiv]
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hF₁ x).differentiableAt, by simp, ?_⟩
  rwa [show fderiv ℝ (radialLift (N := N) v) = F₁ from funext fun x ↦ (hF₁ x).fderiv]

/-- Away from the origin, the Euclidean Laplacian of `radialLift v` is given by the polar radial
Laplacian `v''(‖x‖) + ((N - 1) / ‖x‖) v'(‖x‖)`. -/
theorem laplacian_radialLift_ne_zero {N : ℕ} {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    Δ (radialLift v) x = deriv (deriv v) ‖x‖ + ((N : ℝ) - 1) / ‖x‖ * deriv v ‖x‖ := by
  have h := (hv.contDiffAt (x := ‖x‖)).laplacian_comp_norm hx
  rw [radialLift_def, h, finrank_euclideanSpace_fin]
  ring

/-- At the origin, the Euclidean Laplacian of the radial lift of an even `C²` profile `v` equals
`N * v''(0)`. -/
theorem laplacian_radialLift_zero {N : ℕ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (heven : Function.Even v) :
    Δ (radialLift (N := N) v) 0 = (N : ℝ) * deriv (deriv v) 0 := by
  have hc2 : ContDiff ℝ 2 (radialLift (N := N) v) := contDiff_two_radialLift hv heven
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hlap := congr_fun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := radialLift (N := N) v) b) 0
  rw [hlap]
  have hterm : ∀ i : Fin N,
      iteratedFDeriv ℝ 2 (radialLift (N := N) v) 0 ![b i, b i] = deriv (deriv v) 0 := by
    intro i
    let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
    have hcomp_fn : (radialLift (N := N) v) ∘ γ = v := by
      ext t
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      simp only [Function.comp_apply, radialLift_apply, γ, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, norm_smul, hbi, mul_one, Real.norm_eq_abs]
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, heven t]
    have hγ := γ.iteratedFDeriv_comp_right hc2 (0 : ℝ) (i := 2) le_rfl
    have hγ0 : γ 0 = 0 := by simp [γ]
    have hγ1 : γ 1 = b i := by simp [γ]
    have happ := congr_arg (fun m ↦ m (fun _ : Fin 2 ↦ (1 : ℝ))) hγ
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hγ0] at happ
    have hvec : (fun _ : Fin 2 ↦ γ 1) = ![b i, b i] := by
      ext j
      fin_cases j <;> simp [hγ1]
    rw [hvec, hcomp_fn] at happ
    rw [← happ, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  simp [hterm]

/-! ### 3. `H₀¹(B₁)` Vanishing-Boundary Criterion and Polar `L²` Mass Formula -/

/-- Any function `u ∈ C¹(B̄₁)` vanishing on the unit sphere `∂B₁` belongs to `H₀¹(B₁)`. -/
theorem memUnitBallH01_of_contDiffOn_closedBall {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : ContDiffOn ℝ 1 u (Metric.closedBall 0 1))
    (hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, u x = 0) :
    MemUnitBallH01 u := by
  let E := EuclideanSpace ℝ (Fin N)
  have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : E) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have hfd_cont : ContinuousOn (fderivWithin ℝ u (Metric.closedBall 0 1))
      (Metric.closedBall 0 1) :=
    hc1.continuousOn_fderivWithin huniq le_rfl
  let G : E → E := fun x ↦
    (InnerProductSpace.toDual ℝ E).symm (fderivWithin ℝ u (Metric.closedBall 0 1) x)
  have hG_cont : ContinuousOn G (Metric.closedBall 0 1) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hfd_cont
  have hv_lp : MemLp u 2 (volume.restrict (unitBallOpens N : Set E)) := by
    rw [coe_unitBallOpens]
    exact hc1.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      measurableSet_ball Metric.ball_subset_closedBall 2
  have hG_lp : MemLp G 2 (volume.restrict (unitBallOpens N : Set E)) := by
    rw [coe_unitBallOpens]
    exact hG_cont.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      measurableSet_ball Metric.ball_subset_closedBall 2
  have hgrad_ae : G =ᵐ[volume.restrict (unitBallOpens N : Set E)] gradient u := by
    rw [coe_unitBallOpens]
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hnhds : Metric.closedBall (0 : E) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    simp only [G, gradient, fderivWithin_of_mem_nhds hnhds]
  have hc1_open : ContDiffOn ℝ 1 u (unitBallOpens N : Set E) := by
    rw [coe_unitBallOpens]
    exact hc1.mono Metric.ball_subset_closedBall
  rcases TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := unitBallOpens N) (p := 2)
    hc1_open hv_lp (hG_lp.ae_eq hgrad_ae) with ⟨U, hU, _⟩
  have hmem : U ∈ TauCeti.w1p0Submodule volume (unitBallOpens N) 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
      (by norm_num) (by rw [coe_unitBallOpens]; exact Metric.isBounded_ball)
      (by rw [coe_unitBallOpens]
          exact hc1.continuousOn.mono Metric.closure_ball_subset_closedBall)
      (fun x hx ↦ hbdry x (frontier_ball_subset_sphere (by rwa [← coe_unitBallOpens]))) hU
  rw [memUnitBallH01_iff]
  exact ⟨⟨U, hmem⟩, by rwa [← coe_unitBallOpens]⟩

/-- Lifting an even `C²(ℝ)` profile `v` with `v(1) = 0` that solves the radial ODE on `(0, 1)` and
at `r = 0` produces a classical radial Dirichlet solution on `B₁`. -/
theorem isRadialDirichletSol_radialLift {N : ℕ} {p lam : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (heven : Function.Even v) (hv1 : v 1 = 0)
    (hode_pos : ∀ r ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv v) r - ((N : ℝ) - 1) / r * deriv v r + lam * v r = powerNonlin p (v r))
    (hode_zero : -(N : ℝ) * deriv (deriv v) 0 + lam * v 0 = powerNonlin p (v 0)) :
    IsRadialDirichletSol N p (radialLift v) lam := by
  have hc2 : ContDiff ℝ 2 (radialLift (N := N) v) := contDiff_two_radialLift hv heven
  have hc1_cb : ContDiffOn ℝ 1 (radialLift (N := N) v) (Metric.closedBall 0 1) :=
    (hc2.of_le (by norm_num)).contDiffOn
  have hbdry : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, radialLift v x = 0 := by
    intro x hx
    simp [mem_sphere_zero_iff_norm.mp hx, hv1]
  rw [isRadialDirichletSol_iff]
  refine ⟨isRadial_radialLift v, hc2.contDiffOn, hc1_cb,
    memUnitBallH01_of_contDiffOn_closedBall hc1_cb hbdry, hbdry, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [laplacian_radialLift_zero hv heven]
    simpa [radialLift_apply] using hode_zero
  · rw [laplacian_radialLift_ne_zero hv hx0, radialLift_apply]
    have hr : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx⟩
    linarith [hode_pos ‖x‖ hr]

/-- Polar coordinate formula for the `L²` mass `ballMass u` of a continuous radial function on
`B̄₁`. -/
theorem ballMass_of_isRadial {N : ℕ} (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hrad : Function.IsRadial u) (hcont : ContinuousOn u (Metric.closedBall 0 1)) :
    ballMass u =
      unitSphereArea N * ∫ r in (0 : ℝ)..1, r ^ (N - 1) * (radialSlice hN u r) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have hint : IntegrableOn (fun x ↦ u x ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) volume :=
    ((hcont.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  rw [ballMass_eq_integral_sq, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint,
    finrank_euclideanSpace_fin]
  have hcongr : EqOn
      (fun s : ℝ ↦ s ^ (N - 1) •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          u (s • (θ : EuclideanSpace ℝ (Fin N))) ^ 2 ∂(volume : Measure _).toSphere)
      (fun s : ℝ ↦ unitSphereArea N * (s ^ (N - 1) * (radialSlice hN u s) ^ 2))
      (Ioo 0 1) := by
    intro s hs
    have hθ : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        u (s • (θ : EuclideanSpace ℝ (Fin N))) ^ 2 = (radialSlice hN u s) ^ 2 := by
      intro θ
      have hnorm : ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1,
          mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      rw [← radialSlice_norm (hN := hN) hrad (s • (θ : EuclideanSpace ℝ (Fin N))), hnorm]
    simp_rw [hθ]
    rw [integral_const, smul_eq_mul, smul_eq_mul, ← unitSphereArea_def]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Polar coordinate formula for `ballMass (radialLift v)` when `v` is continuous on `[0, 1]`. -/
theorem ballMass_radialLift {N : ℕ} (hN : 1 ≤ N) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) :
    ballMass (radialLift (N := N) v) =
      unitSphereArea N * ∫ r in (0 : ℝ)..1, r ^ (N - 1) * v r ^ 2 := by
  have hcont : ContinuousOn (radialLift (N := N) v) (Metric.closedBall 0 1) :=
    hv.comp continuous_norm.continuousOn fun x hx ↦
      ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
  rw [ballMass_of_isRadial hN (isRadial_radialLift v) hcont]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hr
  simp [radialSlice_radialLift hN hr.1.le]

/-! ### 4. One-Dimensional Radial Profile Equivalence -/

/-- Classical one-dimensional radial profile condition on `[0, 1]` for
`-U'' - ((N - 1) / r) U' + λ U = |U|^(p - 1) U` with `U'(0) = 0` and `U(1) = 0`. -/
def IsOneDimRadialSol (N : ℕ) (p lam : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 U (Ioo 0 1) ∧
    ContDiffOn ℝ 1 U (Icc 0 1) ∧
    derivWithin U (Icc 0 1) 0 = 0 ∧
    U 1 = 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv U) r - ((N : ℝ) - 1) / r * deriv U r + lam * U r = powerNonlin p (U r)

/-- Unfolding identity for `IsOneDimRadialSol`. -/
theorem isOneDimRadialSol_def (N : ℕ) (p lam : ℝ) (U : ℝ → ℝ) :
    IsOneDimRadialSol N p lam U =
      (ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        ContDiffOn ℝ 1 U (Icc 0 1) ∧
        derivWithin U (Icc 0 1) 0 = 0 ∧
        U 1 = 0 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1,
          -deriv (deriv U) r - ((N : ℝ) - 1) / r * deriv U r + lam * U r =
            powerNonlin p (U r)) := by rfl

/-- Biconditional characterization of `IsOneDimRadialSol`. -/
@[simp]
theorem isOneDimRadialSol_iff {N : ℕ} {p lam : ℝ} {U : ℝ → ℝ} :
    IsOneDimRadialSol N p lam U ↔
      ContDiffOn ℝ 2 U (Ioo 0 1) ∧
        ContDiffOn ℝ 1 U (Icc 0 1) ∧
        derivWithin U (Icc 0 1) 0 = 0 ∧
        U 1 = 0 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1,
          -deriv (deriv U) r - ((N : ℝ) - 1) / r * deriv U r + lam * U r =
            powerNonlin p (U r) := by rfl

/-- The radial slice of a classical radial Dirichlet solution on `B₁` (`N ≥ 3`) is `C²` on
`(-1, 1)`. -/
theorem IsRadialDirichletSol.contDiffOn_two_radialSlice {N : ℕ} (hN : 3 ≤ N) {p lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : IsRadialDirichletSol N p u lam) :
    ContDiffOn ℝ 2 (radialSlice (by omega) u) (Ioo (-1) 1) := by
  rcases isRadialDirichletSol_iff.mp hsol with ⟨_, hc2_ball, _⟩
  have h1 : 1 ≤ N := by omega
  let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (radialBasisZero h1)
  have heq : radialSlice h1 u = u ∘ γ := by
    ext r
    simp [radialSlice_def, γ]
  rw [heq]
  refine hc2_ball.comp γ.contDiff.contDiffOn fun r hr ↦ ?_
  simp only [γ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    mem_ball_zero_iff, norm_smul, norm_radialBasisZero, mul_one, Real.norm_eq_abs, abs_lt]
  exact hr

/-- The radial slice of a classical radial Dirichlet solution on `B₁` (`N ≥ 3`) has vanishing
derivative at the origin. -/
theorem IsRadialDirichletSol.deriv_radialSlice_zero {N : ℕ} (hN : 3 ≤ N) {p lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : IsRadialDirichletSol N p u lam) :
    deriv (radialSlice (by omega) u) 0 = 0 := by
  have hc2 := hsol.contDiffOn_two_radialSlice hN
  rcases isRadialDirichletSol_iff.mp hsol with ⟨hrad, _⟩
  have hd0 : DifferentiableAt ℝ (radialSlice (by omega) u) 0 :=
    (hc2.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))).differentiableAt (by norm_num)
  exact deriv_zero_of_even hd0 (radialSlice_even hrad)

/-- Every classical radial Dirichlet solution on `B₁` (`N ≥ 3`) induces a one-dimensional radial
solution on `[0, 1]` via `radialSlice`. -/
theorem IsRadialDirichletSol.isOneDimRadialSol {N : ℕ} (hN : 3 ≤ N) {p lam : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : IsRadialDirichletSol N p u lam) :
    IsOneDimRadialSol N p lam (radialSlice (by omega) u) := by
  have h1 : 1 ≤ N := by omega
  have hc2_full := hsol.contDiffOn_two_radialSlice hN
  have hd0_zero := hsol.deriv_radialSlice_zero hN
  rcases isRadialDirichletSol_iff.mp hsol with ⟨hrad, _, hc1_cb, _, hbdry, hpde_ball⟩
  have hc2 : ContDiffOn ℝ 2 (radialSlice h1 u) (Ioo 0 1) :=
    hc2_full.mono (Ioo_subset_Ioo_left (by norm_num))
  let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (radialBasisZero h1)
  have hc1 : ContDiffOn ℝ 1 (radialSlice h1 u) (Icc 0 1) := by
    have heq : radialSlice h1 u = u ∘ γ := by ext r; simp [radialSlice_def, γ]
    rw [heq]
    refine hc1_cb.comp γ.contDiff.contDiffOn fun r hr ↦ ?_
    simp only [γ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      mem_closedBall_zero_iff, norm_smul, norm_radialBasisZero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact hr.2
  have hd0 : DifferentiableAt ℝ (radialSlice h1 u) 0 :=
    (hc2_full.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))).differentiableAt (by norm_num)
  have hdw0 : derivWithin (radialSlice h1 u) (Icc 0 1) 0 = 0 := by
    rw [hd0.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    exact hd0_zero
  have hU1 : radialSlice h1 u 1 = 0 := by
    rw [radialSlice_def]
    refine hbdry _ ?_
    simp
  refine ⟨hc2, hc1, hdw0, hU1, ?_⟩
  intro r hr
  let x := r • radialBasisZero h1
  have hx_norm : ‖x‖ = r := by
    simp [x, norm_smul, abs_of_pos hr.1]
  have hx_ne : x ≠ 0 := by
    rw [← norm_ne_zero_iff, hx_norm]
    exact hr.1.ne'
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [mem_ball_zero_iff, hx_norm]
    exact hr.2
  have hu_eq : u = fun y ↦ radialSlice h1 u ‖y‖ :=
    funext fun y ↦ (radialSlice_norm (hN := h1) hrad y).symm
  have hU_at : ContDiffAt ℝ 2 (radialSlice h1 u) ‖x‖ := by
    rw [hx_norm]
    exact hc2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)
  have hlap : Δ u x = deriv (deriv (radialSlice h1 u)) r +
      ((N : ℝ) - 1) * deriv (radialSlice h1 u) r / r := by
    conv_lhs => rw [hu_eq]
    rw [hU_at.laplacian_comp_norm hx_ne, finrank_euclideanSpace_fin, hx_norm]
  have hpde := hpde_ball x hx_ball
  rw [hlap] at hpde
  have hux : u x = radialSlice h1 u r := by rw [radialSlice_def]
  rw [hux] at hpde
  linarith [show ((N : ℝ) - 1) * deriv (radialSlice h1 u) r / r =
    ((N : ℝ) - 1) / r * deriv (radialSlice h1 u) r by ring]

private lemma derivWithin_Icc_eq_deriv {R : ℝ} {U : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo 0 R) :
    derivWithin U (Icc 0 R) r = deriv U r :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)

private lemma hasDerivAt_of_contDiffOn_two {R : ℝ} {U : ℝ → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt U (deriv U r) r ∧
      HasDerivAt (derivWithin U (Icc 0 R)) (deriv (deriv U) r) r := by
  have hdU := ((hU2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by norm_num)).hasDerivAt
  have hd' : HasDerivAt (deriv U) (deriv (deriv U) r) r :=
    (((hU2.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt
  have heq : derivWithin U (Icc 0 R) =ᶠ[𝓝 r] deriv U := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs using derivWithin_Icc_eq_deriv hs
  exact ⟨hdU, hd'.congr_of_eventuallyEq heq⟩

private lemma eqOn_of_hasDerivAt_eq {R : ℝ} {f g f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R)) (h0 : f 0 = g 0)
    (hd : ∀ s ∈ Ioo 0 R, HasDerivAt f (f' s) s ∧ HasDerivAt g (f' s) s) :
    Set.EqOn f g (Icc 0 R) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact h0
  · have hsub : ∀ s ∈ Ioo 0 r, HasDerivAt (f - g) 0 s := fun s hs ↦ by
      rcases hd s ⟨hs.1, lt_of_lt_of_le hs.2 hr.2⟩ with ⟨hdf, hdg⟩
      simpa using hdf.sub hdg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le
      ((hf.sub hg).mono (Icc_subset_Icc_right hr.2)) hsub intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Pi.sub_apply, h0, sub_self, sub_zero] at hftc
    exact sub_eq_zero.mp hftc.symm

private lemma hasDerivAt_pow_mul_deriv {N : ℕ} (hN : 2 ≤ N) {R : ℝ} {U : ℝ → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦ s ^ (N - 1) * derivWithin U (Icc 0 R) s)
      (r ^ (N - 1) * (deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r)) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * r ^ (N - 2)) r := by
    simpa [show N - 1 - 1 = N - 2 by omega] using hasDerivAt_pow (N - 1) r
  convert hpow.mul (hasDerivAt_of_contDiffOn_two hU2 hr).2 using 1
  rw [derivWithin_Icc_eq_deriv hr, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    show r ^ (N - 1) = r ^ (N - 2) * r by rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]]
  have hr0 : r ≠ 0 := hr.1.ne'
  field_simp
  ring

private lemma pow_mul_derivWithin_eq_integral {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R)
    {U f : ℝ → ℝ} (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R)) (hU1 : ContDiffOn ℝ 1 U (Icc 0 R))
    (hf_cont : ContinuousOn f (Icc 0 R)) (hU'0 : derivWithin U (Icc 0 R) 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R, deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r = f r)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    r ^ (N - 1) * derivWithin U (Icc 0 R) r = ∫ s in (0 : ℝ)..r, s ^ (N - 1) * f s := by
  have hU₁_cont : ContinuousOn (derivWithin U (Icc 0 R)) (Icc 0 R) :=
    hU1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp [hU'0]
  · have hderiv_lhs : ∀ s ∈ Ioo 0 r,
        HasDerivAt (fun t ↦ t ^ (N - 1) * derivWithin U (Icc 0 R) t) (s ^ (N - 1) * f s) s := by
      intro s hs
      have hsR : s ∈ Ioo 0 R := ⟨hs.1, lt_of_lt_of_le hs.2 hr.2⟩
      simpa [hode s hsR] using hasDerivAt_pow_mul_deriv hN hU2 hsR
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le
      (((continuous_pow (N - 1)).continuousOn.mul hU₁_cont).mono (Icc_subset_Icc_right hr.2))
      hderiv_lhs
      ((((continuous_pow (N - 1)).continuousOn.mul hf_cont).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr_pos.le)
    simpa [Pi.mul_apply, hU'0] using hftc.symm

/-- Any one-dimensional radial profile `U` solving `IsOneDimRadialSol N p lam U` (`N ≥ 3`, `p > 1`)
extends to an even `C²(ℝ)` profile `V` agreeing with `U` on `[0, 1]` whose radial lift solves
`IsRadialDirichletSol N p (radialLift V) lam`. -/
theorem exists_even_c2_and_isRadialDirichletSol_of_isOneDimRadialSol {N : ℕ} (hN : 3 ≤ N)
    {p lam : ℝ} (hp : 1 < p) {U : ℝ → ℝ} (hU : IsOneDimRadialSol N p lam U) :
    ∃ V : ℝ → ℝ, Function.Even V ∧ ContDiff ℝ 2 V ∧ Set.EqOn V U (Icc 0 1) ∧
      IsRadialDirichletSol N p (radialLift V) lam := by
  rcases isOneDimRadialSol_iff.mp hU with ⟨hU2, hU1, hU'0, hU1_val, hode⟩
  let f : ℝ → ℝ := fun r ↦ lam * U r - powerNonlin p (U r)
  let U₁ : ℝ → ℝ := derivWithin U (Icc 0 1)
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.mul hU1.continuousOn).sub
      ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn hU1.continuousOn)
  have hU₁_cont : ContinuousOn U₁ (Icc 0 1) :=
    hU1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hode_f : ∀ r ∈ Ioo (0 : ℝ) 1, deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r = f r :=
    fun r hr ↦ by dsimp [f]; linarith [hode r hr]
  have hdiv_int : ∀ r ∈ Icc (0 : ℝ) 1,
      r ^ (N - 1) * U₁ r = ∫ s in (0 : ℝ)..r, s ^ (N - 1) * f s :=
    fun r hr ↦ pow_mul_derivWithin_eq_integral (by omega : 2 ≤ N) zero_lt_one hU2 hU1 hf_cont
      hU'0 hode_f hr
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let U₂ : ℝ → ℝ := fun r ↦
    if r = 0 then f 0 / (N : ℝ) else f r - ((N : ℝ) - 1) / r * U₁ r
  have hU₂_cont : ContinuousOn U₂ (Icc 0 1) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · have hsl : Filter.Tendsto (fun s ↦ if s = 0 then f 0 / (N : ℝ) else U₁ s / s)
          (𝓝[Icc 0 1] 0) (𝓝 (f 0 / (N : ℝ))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        rcases Metric.continuousWithinAt_iff.mp (hf_cont 0 hr) (ε / 2) (half_pos hε) with
          ⟨δ, hδ, hδf⟩
        refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp [hε]
        · simp only [hs_pos.ne', ↓reduceIte, Real.dist_eq]
          have hsN : s ^ N = s ^ (N - 1) * s := by
            rw [← pow_succ, show N - 1 + 1 = N by omega]
          have hpow_int : ∫ t in (0 : ℝ)..s, t ^ (N - 1) = s ^ N / (N : ℝ) := by
            rw [integral_pow]
            have h1 : N - 1 + 1 = N := by omega
            have h1_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h1
            rw [h1, h1_cast, zero_pow (by omega : N ≠ 0), sub_zero]
          have hdiff_eq : U₁ s / s - f 0 / (N : ℝ) =
              (∫ t in (0 : ℝ)..s, t ^ (N - 1) * (f t - f 0)) / s ^ N := by
            have hint1 : IntervalIntegrable (fun t ↦ t ^ (N - 1) * f t) volume 0 s :=
              (((continuous_pow (N - 1)).continuousOn.mul hf_cont).mono
                (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs_pos.le
            have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (N - 1) * f 0) volume 0 s :=
              ((continuous_pow (N - 1)).mul continuous_const).intervalIntegrable 0 s
            have hsub : (∫ t in (0 : ℝ)..s, t ^ (N - 1) * (f t - f 0)) =
                (∫ t in (0 : ℝ)..s, t ^ (N - 1) * f t) -
                  (∫ t in (0 : ℝ)..s, t ^ (N - 1)) * f 0 := by
              simp_rw [mul_sub]
              rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const]
            have hs_ne : s ≠ 0 := hs_pos.ne'
            have hsN1_ne : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs_ne
            rw [hsub, ← hdiv_int s hs, hpow_int, hsN]
            field_simp
          rw [hdiff_eq, abs_div, abs_of_pos (pow_pos hs_pos N), div_lt_iff₀ (pow_pos hs_pos N)]
          have hbound : ∀ t ∈ uIoc (0 : ℝ) s,
              ‖t ^ (N - 1) * (f t - f 0)‖ ≤ s ^ (N - 1) * (ε / 2) := fun t ht ↦ by
            rw [uIoc_of_le hs_pos.le] at ht
            have ht_dist : dist t 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist
              simpa [Real.dist_eq, abs_of_pos ht.1] using lt_of_le_of_lt ht.2 hdist
            have hft : |f t - f 0| ≤ ε / 2 :=
              (Real.dist_eq _ _ ▸ hδf ⟨ht.1.le, ht.2.trans hs.2⟩ ht_dist).le
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht.1 _)]
            exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 _) hft (abs_nonneg _)
              (pow_nonneg hs_pos.le _)
          have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs_pos,
            show s ^ (N - 1) * (ε / 2) * s = (ε / 2) * s ^ N by rw [hsN]; ring] at hint_norm
          exact lt_of_le_of_lt hint_norm
            (mul_lt_mul_of_pos_right (half_lt_self hε) (pow_pos hs_pos N))
      have hU₂_eq : U₂ = fun s ↦
          f s - ((N : ℝ) - 1) * (if s = 0 then f 0 / (N : ℝ) else U₁ s / s) := by
        ext s; by_cases hs0 : s = 0
        · subst hs0; simp only [U₂, ↓reduceIte]; field_simp; ring
        · simp only [U₂, hs0, ↓reduceIte]; ring
      rw [ContinuousWithinAt, hU₂_eq]; simp only [↓reduceIte]
      exact (hf_cont 0 hr).tendsto.sub (tendsto_const_nhds.mul hsl)
    · have heq : U₂ =ᶠ[𝓝[Icc 0 1] r] fun s ↦ f s - ((N : ℝ) - 1) / s * U₁ s := by
        filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hr_pos.ne')] with s hs
        simp [U₂, hs]
      exact ((hf_cont r hr).sub
        ((continuousWithinAt_const.div continuousWithinAt_id hr_pos.ne').mul
          (hU₁_cont r hr))).congr_of_eventuallyEq heq (by simp [U₂, hr_pos.ne'])
  let w : ℝ → ℝ := fun r ↦ U₂ (min 1 |r|)
  have hw_cont : Continuous w :=
    hU₂_cont.comp_continuous (continuous_const.min continuous_abs) fun r ↦
      ⟨le_min zero_le_one (abs_nonneg r), min_le_left 1 |r|⟩
  have hw_even : Function.Even w := fun r ↦ by simp [w]
  let V₁ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, w s
  have hV₁_deriv : ∀ r : ℝ, HasDerivAt V₁ (w r) r :=
    fun r ↦ (hw_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hV₁_c1 : ContDiff ℝ 1 V₁ := contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hV₁_deriv r).differentiableAt,
      by rwa [show deriv V₁ = w from funext fun r ↦ (hV₁_deriv r).deriv]⟩
  have hV₁_odd : ∀ r : ℝ, V₁ (-r) = -V₁ r := fun r ↦ by
    let g₁ : ℝ → ℝ := fun t ↦ V₁ (-t) + V₁ t
    have hg₁ : ∀ t : ℝ, HasDerivAt g₁ 0 t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ V₁ (-s)) (-w (-t)) t := by
        convert (hV₁_deriv (-t)).comp t (hasDerivAt_id t).neg using 1 <;> [rfl; ring]
      convert h1.add (hV₁_deriv t) using 1; rw [hw_even t]; ring
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hg₁ t).differentiableAt)
      (fun t ↦ (hg₁ t).deriv) r 0
    have h0 : g₁ 0 = 0 := by simp [g₁, V₁]
    linarith
  let V : ℝ → ℝ := fun r ↦ U 0 + ∫ t in (0 : ℝ)..r, V₁ t
  have hV_deriv : ∀ r : ℝ, HasDerivAt V (V₁ r) r :=
    fun r ↦ ((hV₁_c1.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add (U 0)
  have hV_c2 : ContDiff ℝ 2 V := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun r ↦ (hV_deriv r).differentiableAt, by simp,
      by rwa [show deriv V = V₁ from funext fun r ↦ (hV_deriv r).deriv]⟩
  have hV_even : Function.Even V := fun r ↦ by
    let g₀ : ℝ → ℝ := fun t ↦ V (-t) - V t
    have hg₀ : ∀ t : ℝ, HasDerivAt g₀ 0 t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ V (-s)) (-V₁ (-t)) t := by
        convert (hV_deriv (-t)).comp t (hasDerivAt_id t).neg using 1 <;> [rfl; ring]
      convert h1.sub (hV_deriv t) using 1; rw [hV₁_odd t]; ring
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hg₀ t).differentiableAt)
      (fun t ↦ (hg₀ t).deriv) r 0
    have h0 : g₀ 0 = 0 := by simp [g₀, V]
    linarith
  have hV₁_eq_U₁ : Set.EqOn V₁ U₁ (Icc 0 1) :=
    eqOn_of_hasDerivAt_eq hV₁_c1.continuous.continuousOn hU₁_cont (by simp [V₁, U₁, hU'0])
      fun s hs ↦ ⟨hV₁_deriv s, by
        have hmin : min 1 |s| = s := by rw [abs_of_pos hs.1, min_eq_right hs.2.le]
        have hws : deriv (deriv U) s = w s := by
          simp only [w, hmin, U₂, hs.1.ne', ↓reduceIte, U₁, derivWithin_Icc_eq_deriv hs]
          linarith [hode_f s hs]
        rw [← hws]; exact (hasDerivAt_of_contDiffOn_two hU2 hs).2⟩
  have hV_eq_U : Set.EqOn V U (Icc 0 1) :=
    eqOn_of_hasDerivAt_eq hV_c2.continuous.continuousOn hU1.continuousOn (by simp [V])
      fun s hs ↦ ⟨hV_deriv s, by
        rw [hV₁_eq_U₁ ⟨hs.1.le, hs.2.le⟩]; dsimp only [U₁]; rw [derivWithin_Icc_eq_deriv hs]
        exact (hasDerivAt_of_contDiffOn_two hU2 hs).1⟩
  have hdV : deriv V = V₁ := funext fun r ↦ (hV_deriv r).deriv
  have hddV : deriv (deriv V) = w := by rw [hdV]; exact funext fun r ↦ (hV₁_deriv r).deriv
  refine ⟨V, hV_even, hV_c2, hV_eq_U, isRadialDirichletSol_radialLift hV_c2 hV_even
    (by rw [hV_eq_U ⟨zero_le_one, le_rfl⟩, hU1_val]) ?_ ?_⟩
  · intro r hr
    have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have hmin : min 1 |r| = r := by rw [abs_of_pos hr.1, min_eq_right hr.2.le]
    rw [hddV, hdV, hV₁_eq_U₁ hr_icc, hV_eq_U hr_icc]
    simp only [w, hmin, U₂, hr.1.ne', ↓reduceIte, f]; ring
  · rw [hddV, hV_eq_U ⟨le_rfl, zero_le_one⟩]
    simp only [w, abs_zero, min_eq_right zero_le_one, U₂, ↓reduceIte, f]; field_simp; ring

/-! ### 5. Radial Nehari Identity, Radial Pohozaev Identity, and Cauchy Uniqueness -/

private lemma hasDerivAt_radial_virial {N : ℕ} (hN : 2 ≤ N) {p γ κ R : ℝ}
    (hp : 1 < p) {U : ℝ → ℝ} (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R))
    (hode : ∀ r ∈ Ioo 0 R,
      deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r + γ * U r +
        κ * powerNonlin p (U r) = 0)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦ s ^ (N - 1) * U s * derivWithin U (Icc 0 R) s)
      (r ^ (N - 1) * (derivWithin U (Icc 0 R) r) ^ 2 -
        γ * (r ^ (N - 1) * U r ^ 2) - κ * (r ^ (N - 1) * |U r| ^ (p + 1))) r := by
  rw [show (fun s ↦ s ^ (N - 1) * U s * derivWithin U (Icc 0 R) s) =
      fun s ↦ (s ^ (N - 1) * derivWithin U (Icc 0 R) s) * U s by ext s; ring]
  convert (hasDerivAt_pow_mul_deriv hN hU2 hr).mul (hasDerivAt_of_contDiffOn_two hU2 hr).1 using 1
  have hode_r : deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r =
      -γ * U r - κ * powerNonlin p (U r) := by linarith [hode r hr]
  rw [hode_r, ← derivWithin_Icc_eq_deriv hr, ← powerNonlin_mul_self (by linarith : 0 < p)]
  ring

/-- One-dimensional radial Pohozaev identity on `[0, R]` (`N ≥ 3`, `p > 1`). -/
theorem radial_pohozaev_identity {N : ℕ} (hN : 3 ≤ N) {p γ κ R : ℝ}
    (hp : 1 < p) (hR : 0 < R) {U : ℝ → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R)) (hU1 : ContDiffOn ℝ 1 U (Icc 0 R))
    (hU'0 : derivWithin U (Icc 0 R) 0 = 0) (hUR : U R = 0)
    (hode : ∀ r ∈ Ioo 0 R,
      deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r + γ * U r +
        κ * powerNonlin p (U r) = 0) :
    R ^ N * (derivWithin U (Icc 0 R) R) ^ 2 / 2 =
      γ * (∫ r in (0 : ℝ)..R, r ^ (N - 1) * U r ^ 2) +
        κ * ((N : ℝ) / (p + 1) - ((N : ℝ) - 2) / 2) *
          (∫ r in (0 : ℝ)..R, r ^ (N - 1) * |U r| ^ (p + 1)) := by
  let U₁ : ℝ → ℝ := derivWithin U (Icc 0 R)
  have hU₁_cont : ContinuousOn U₁ (Icc 0 R) :=
    hU1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have habs_cont : ContinuousOn (fun r ↦ |U r| ^ (p + 1)) (Icc 0 R) :=
    (continuous_abs.comp_continuousOn hU1.continuousOn).rpow_const fun _ _ ↦ Or.inr (by linarith)
  let E : ℝ → ℝ := fun r ↦ U₁ r ^ 2 / 2 + γ * U r ^ 2 / 2 + κ * (|U r| ^ (p + 1) / (p + 1))
  let P : ℝ → ℝ := fun r ↦ r ^ N * E r + ((N : ℝ) - 2) / 2 * (r ^ (N - 1) * U r * U₁ r)
  have hE_cont : ContinuousOn E (Icc 0 R) :=
    (((hU₁_cont.pow 2).div_const 2).add
      ((continuousOn_const.mul (hU1.continuousOn.pow 2)).div_const 2)).add
      (continuousOn_const.mul (habs_cont.div_const (p + 1)))
  have hP_cont : ContinuousOn P (Icc 0 R) :=
    ((continuous_pow N).continuousOn.mul hE_cont).add
      (continuousOn_const.mul
        (((continuous_pow (N - 1)).continuousOn.mul hU1.continuousOn).mul hU₁_cont))
  let c_p : ℝ := κ * ((N : ℝ) / (p + 1) - ((N : ℝ) - 2) / 2)
  have hP_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt P
      (γ * (r ^ (N - 1) * U r ^ 2) + c_p * (r ^ (N - 1) * |U r| ^ (p + 1))) r := by
    intro r hr
    rcases hasDerivAt_of_contDiffOn_two hU2 hr with ⟨hdU, hdU₁⟩
    have hdE1 : HasDerivAt (fun s ↦ U₁ s ^ 2 / 2) (U₁ r * deriv (deriv U) r) r := by
      convert (hdU₁.pow 2).div_const 2 using 1; dsimp [U₁]; ring
    have hdE2 : HasDerivAt (fun s ↦ γ * U s ^ 2 / 2) (γ * U r * deriv U r) r := by
      convert ((hdU.pow 2).const_mul γ).div_const 2 using 1; ring
    have hdE : HasDerivAt E (-(((N : ℝ) - 1) / r * U₁ r ^ 2)) r := by
      have hdd : deriv (deriv U) r =
          -(((N : ℝ) - 1) / r * deriv U r) - γ * U r - κ * powerNonlin p (U r) := by
        linarith [hode r hr]
      convert ((hdE1.add hdE2).add (((hasDerivAt_abs_rpow_div hp).comp r hdU).const_mul κ))
        using 1
      · rfl
      · rw [show U₁ r = deriv U r from derivWithin_Icc_eq_deriv hr, hdd]; ring
    have htot := ((hasDerivAt_pow N r).mul hdE).add
      ((hasDerivAt_radial_virial (by omega : 2 ≤ N) hp hU2 hode hr).const_mul (((N : ℝ) - 2) / 2))
    have hrN : r ^ N = r ^ (N - 1) * r := by rw [← pow_succ, show N - 1 + 1 = N by omega]
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hr0 : r ≠ 0 := hr.1.ne'
    convert htot using 1
    dsimp [E, c_p]; rw [hrN]; field_simp; ring
  have hint_sq : IntervalIntegrable (fun r ↦ r ^ (N - 1) * U r ^ 2) volume 0 R :=
    ((continuous_pow (N - 1)).continuousOn.mul
      (hU1.continuousOn.pow 2)).intervalIntegrable_of_Icc hR.le
  have hint_p : IntervalIntegrable (fun r ↦ r ^ (N - 1) * |U r| ^ (p + 1)) volume 0 R :=
    ((continuous_pow (N - 1)).continuousOn.mul habs_cont).intervalIntegrable_of_Icc hR.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    hP_cont hP_deriv ((hint_sq.const_mul γ).add (hint_p.const_mul c_p))
  rw [intervalIntegral.integral_add (hint_sq.const_mul γ) (hint_p.const_mul c_p),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hP0 : P 0 = 0 := by
    simp [P, E, U₁, hU'0, zero_pow (by omega : N ≠ 0), zero_pow (by omega : N - 1 ≠ 0)]
  have hPR : P R = R ^ N * (derivWithin U (Icc 0 R) R) ^ 2 / 2 := by
    simp only [P, E, U₁, hUR, abs_zero, Real.zero_rpow (by linarith : p + 1 ≠ 0)]; ring
  rw [hP0, hPR, sub_zero] at hftc
  exact hftc.symm

/-- One-dimensional radial Nehari identity on `[0, R]` (`N ≥ 3`, `p > 1`). -/
theorem radial_nehari_identity {N : ℕ} (hN : 3 ≤ N) {p γ κ R : ℝ}
    (hp : 1 < p) (hR : 0 < R) {U : ℝ → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R)) (hU1 : ContDiffOn ℝ 1 U (Icc 0 R))
    (hU'0 : derivWithin U (Icc 0 R) 0 = 0) (hUR : U R = 0)
    (hode : ∀ r ∈ Ioo 0 R,
      deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r + γ * U r +
        κ * powerNonlin p (U r) = 0) :
    (∫ r in (0 : ℝ)..R, r ^ (N - 1) * (derivWithin U (Icc 0 R) r) ^ 2) -
      γ * (∫ r in (0 : ℝ)..R, r ^ (N - 1) * U r ^ 2) -
      κ * (∫ r in (0 : ℝ)..R, r ^ (N - 1) * |U r| ^ (p + 1)) = 0 := by
  let U₁ : ℝ → ℝ := derivWithin U (Icc 0 R)
  have hU₁_cont : ContinuousOn U₁ (Icc 0 R) :=
    hU1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have habs_cont : ContinuousOn (fun r ↦ |U r| ^ (p + 1)) (Icc 0 R) :=
    (continuous_abs.comp_continuousOn hU1.continuousOn).rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hint1 : IntervalIntegrable (fun r ↦ r ^ (N - 1) * U₁ r ^ 2) volume 0 R :=
    ((continuous_pow (N - 1)).continuousOn.mul (hU₁_cont.pow 2)).intervalIntegrable_of_Icc hR.le
  have hint2 : IntervalIntegrable (fun r ↦ r ^ (N - 1) * U r ^ 2) volume 0 R :=
    ((continuous_pow (N - 1)).continuousOn.mul
      (hU1.continuousOn.pow 2)).intervalIntegrable_of_Icc hR.le
  have hint3 : IntervalIntegrable (fun r ↦ r ^ (N - 1) * |U r| ^ (p + 1)) volume 0 R :=
    ((continuous_pow (N - 1)).continuousOn.mul habs_cont).intervalIntegrable_of_Icc hR.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
    (((continuous_pow (N - 1)).continuousOn.mul hU1.continuousOn).mul hU₁_cont)
    (fun r hr ↦ hasDerivAt_radial_virial (by omega : 2 ≤ N) hp hU2 hode hr)
    ((hint1.sub (hint2.const_mul γ)).sub (hint3.const_mul κ))
  rw [intervalIntegral.integral_sub (hint1.sub (hint2.const_mul γ)) (hint3.const_mul κ),
    intervalIntegral.integral_sub hint1 (hint2.const_mul γ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  simpa [Pi.mul_apply, U₁, hU'0, hUR] using hftc

/-- Cauchy uniqueness at a positive radius `r₀ ∈ (0, R]`: if `U(r₀) = U'(r₀) = 0`, then `U ≡ 0`
on `[0, R]`. -/
theorem eqOn_zero_of_radialODE_pos_zero {N : ℕ} {p γ κ R r₀ : ℝ}
    (hp : 1 < p) (hR : 0 < R) (hr₀ : r₀ ∈ Ioc 0 R) {U : ℝ → ℝ}
    (hU2 : ContDiffOn ℝ 2 U (Ioo 0 R)) (hU1 : ContDiffOn ℝ 1 U (Icc 0 R))
    (hode : ∀ r ∈ Ioo 0 R,
      deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r + γ * U r +
        κ * powerNonlin p (U r) = 0)
    (hUr₀ : U r₀ = 0) (hU'r₀ : derivWithin U (Icc 0 R) r₀ = 0) :
    Set.EqOn U 0 (Icc 0 R) := by
  let U₁ : ℝ → ℝ := derivWithin U (Icc 0 R)
  have hU₁_cont : ContinuousOn U₁ (Icc 0 R) :=
    hU1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  rcases isCompact_Icc.exists_bound_of_continuousOn hU1.continuousOn with ⟨B₀, hB₀⟩
  let B : ℝ := max 0 B₀
  have hB_nonneg : 0 ≤ B := le_max_left 0 B₀
  have hB : ∀ t ∈ Icc 0 R, |U t| ≤ B := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hB₀ t ht).trans (le_max_right 0 B₀)
  have hpos_zero : ∀ r ∈ Ioc 0 R, U r = 0 := by
    intro r hr
    let a : ℝ := min r r₀ / 2
    have ha_pos : 0 < a := half_pos (lt_min hr.1 hr₀.1)
    have ha_lt_r : a < r := lt_of_lt_of_le (half_lt_self (lt_min hr.1 hr₀.1)) (min_le_left _ _)
    have ha_lt_r₀ : a < r₀ := lt_of_lt_of_le (half_lt_self (lt_min hr.1 hr₀.1)) (min_le_right _ _)
    let Z : ℝ → ℝ × ℝ := fun t ↦ (U t, U₁ t)
    let Z' : ℝ → ℝ × ℝ := fun t ↦ (U₁ t, deriv (deriv U) t)
    have hZ_cont : ContinuousOn Z (Icc a R) :=
      (hU1.continuousOn.prodMk hU₁_cont).mono (Icc_subset_Icc_left ha_pos.le)
    have hZ_deriv : ∀ t ∈ Ioo a R, HasDerivAt Z (Z' t) t := fun t ht ↦ by
      have htR : t ∈ Ioo 0 R := ⟨lt_trans ha_pos ht.1, ht.2⟩
      rcases hasDerivAt_of_contDiffOn_two hU2 htR with ⟨hdU, hdU₁⟩
      rw [← derivWithin_Icc_eq_deriv htR] at hdU
      exact hdU.prodMk hdU₁
    let K : ℝ := 1 + |(N : ℝ) - 1| / a + |γ| + |κ| * B ^ (p - 1)
    have hZ_bound : ∀ t ∈ Ioo a R, ‖Z' t‖ ≤ K * ‖Z t‖ + 0 := by
      intro t ht
      have htR : t ∈ Ioo 0 R := ⟨lt_trans ha_pos ht.1, ht.2⟩
      have hUt_le : |U t| ≤ ‖Z t‖ := by simp [Z]
      have hU₁t_le : |U₁ t| ≤ ‖Z t‖ := by simp [Z]
      rw [add_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · have hK1 : (1 : ℝ) ≤ K := by
          dsimp [K]
          have h1 : 0 ≤ |(N : ℝ) - 1| / a := div_nonneg (abs_nonneg _) ha_pos.le
          have h2 : 0 ≤ |κ| * B ^ (p - 1) :=
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hB_nonneg _)
          linarith [abs_nonneg γ]
        exact hU₁t_le.trans (by simpa using mul_le_mul_of_nonneg_right hK1 (norm_nonneg (Z t)))
      · have hode_t : deriv (deriv U) t =
            -(((N : ℝ) - 1) / t * U₁ t) - γ * U t - κ * powerNonlin p (U t) := by
          rw [show U₁ t = deriv U t from derivWithin_Icc_eq_deriv htR]; linarith [hode t htR]
        dsimp only [Z']; rw [hode_t]
        have ht1 : |((N : ℝ) - 1) / t * U₁ t| ≤ |(N : ℝ) - 1| / a * ‖Z t‖ := by
          rw [abs_mul, abs_div, abs_of_pos htR.1]
          exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) ha_pos ht.1.le) hU₁t_le
            (abs_nonneg _) (div_nonneg (abs_nonneg _) ha_pos.le)
        have ht2 : |γ * U t| ≤ |γ| * ‖Z t‖ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hUt_le (abs_nonneg _)
        have ht3 : |κ * powerNonlin p (U t)| ≤ |κ| * B ^ (p - 1) * ‖Z t‖ := by
          rw [abs_mul, powerNonlin_def, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hB t ⟨htR.1.le, htR.2.le⟩) (by linarith))
              hUt_le (abs_nonneg _) (Real.rpow_nonneg hB_nonneg _)) (abs_nonneg _)
        have htri : |-(((N : ℝ) - 1) / t * U₁ t) - γ * U t - κ * powerNonlin p (U t)| ≤
            |((N : ℝ) - 1) / t * U₁ t| + |γ * U t| + |κ * powerNonlin p (U t)| := by
          rw [show -(((N : ℝ) - 1) / t * U₁ t) - γ * U t - κ * powerNonlin p (U t) =
            -(((N : ℝ) - 1) / t * U₁ t + γ * U t + κ * powerNonlin p (U t)) by ring, abs_neg]
          linarith [abs_add_le (((N : ℝ) - 1) / t * U₁ t + γ * U t) (κ * powerNonlin p (U t)),
            abs_add_le (((N : ℝ) - 1) / t * U₁ t) (γ * U t)]
        have hk_dist : K * ‖Z t‖ =
            ‖Z t‖ + |(N : ℝ) - 1| / a * ‖Z t‖ + |γ| * ‖Z t‖ + |κ| * B ^ (p - 1) * ‖Z t‖ := by
          dsimp [K]; ring
        linarith [norm_nonneg (Z t)]
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ⟨ha_lt_r₀.le, hr₀.2⟩ hZ_cont
      hZ_deriv (by simp [Z, U₁, hUr₀, hU'r₀] : ‖Z r₀‖ ≤ 0) hZ_bound r ⟨ha_lt_r.le, hr.2⟩
    rw [gronwallBound_ε0_δ0] at hgron
    exact abs_nonpos_iff.mp (le_trans (by simp [Z]) hgron)
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · by_contra h0
    rcases Metric.continuousWithinAt_iff.mp (hU1.continuousOn 0 ⟨le_rfl, hR.le⟩) |U 0|
      (abs_pos.mpr h0) with ⟨δ, hδ, hball⟩
    let s : ℝ := min (R / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hR) (half_pos hδ)
    have hs_le_R : s ≤ R := (min_le_left _ _).trans (half_le_self hR.le)
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hb := hball ⟨hs_pos.le, hs_le_R⟩ hs_dist
    rw [hpos_zero s ⟨hs_pos, hs_le_R⟩, Real.dist_eq, zero_sub, abs_neg] at hb
    exact lt_irrefl _ hb
  · exact hpos_zero r ⟨hr_pos, hr.2⟩

/-- Singular Cauchy uniqueness at the origin `r = 0` (`N ≥ 3`, `p > 1`): two solutions on `[0, R]`
with `U₁(0) = U₂(0)` and `U₁'(0) = U₂'(0) = 0` coincide on `[0, R]`. -/
theorem eqOn_of_radialODE_origin_cauchy {N : ℕ} (hN : 3 ≤ N) {p γ κ R : ℝ}
    (hp : 1 < p) (hR : 0 < R) {U₁ U₂ : ℝ → ℝ}
    (h1_2 : ContDiffOn ℝ 2 U₁ (Ioo 0 R)) (h1_1 : ContDiffOn ℝ 1 U₁ (Icc 0 R))
    (h2_2 : ContDiffOn ℝ 2 U₂ (Ioo 0 R)) (h2_1 : ContDiffOn ℝ 1 U₂ (Icc 0 R))
    (hode1 : ∀ r ∈ Ioo 0 R,
      deriv (deriv U₁) r + ((N : ℝ) - 1) / r * deriv U₁ r + γ * U₁ r +
        κ * powerNonlin p (U₁ r) = 0)
    (hode2 : ∀ r ∈ Ioo 0 R,
      deriv (deriv U₂) r + ((N : ℝ) - 1) / r * deriv U₂ r + γ * U₂ r +
        κ * powerNonlin p (U₂ r) = 0)
    (h0 : U₁ 0 = U₂ 0)
    (h'1 : derivWithin U₁ (Icc 0 R) 0 = 0) (h'2 : derivWithin U₂ (Icc 0 R) 0 = 0) :
    Set.EqOn U₁ U₂ (Icc 0 R) := by
  let f₁ : ℝ → ℝ := fun r ↦ -γ * U₁ r - κ * powerNonlin p (U₁ r)
  let f₂ : ℝ → ℝ := fun r ↦ -γ * U₂ r - κ * powerNonlin p (U₂ r)
  have hf₁_cont : ContinuousOn f₁ (Icc 0 R) :=
    (continuousOn_const.mul h1_1.continuousOn).sub
      (continuousOn_const.mul
        ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn h1_1.continuousOn))
  have hf₂_cont : ContinuousOn f₂ (Icc 0 R) :=
    (continuousOn_const.mul h2_1.continuousOn).sub
      (continuousOn_const.mul
        ((contDiff_one_powerNonlin hp).continuous.comp_continuousOn h2_1.continuousOn))
  have hint1 := fun {r : ℝ} (hr : r ∈ Icc 0 R) ↦
    pow_mul_derivWithin_eq_integral (by omega : 2 ≤ N) hR h1_2 h1_1 hf₁_cont h'1
      (fun s hs ↦ by dsimp [f₁]; linarith [hode1 s hs]) hr
  have hint2 := fun {r : ℝ} (hr : r ∈ Icc 0 R) ↦
    pow_mul_derivWithin_eq_integral (by omega : 2 ≤ N) hR h2_2 h2_1 hf₂_cont h'2
      (fun s hs ↦ by dsimp [f₂]; linarith [hode2 s hs]) hr
  rcases isCompact_Icc.exists_bound_of_continuousOn h1_1.continuousOn with ⟨B₁, hB₁⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn h2_1.continuousOn with ⟨B₂, hB₂⟩
  let B : ℝ := max 0 (max B₁ B₂)
  have hB_nonneg : 0 ≤ B := le_max_left _ _
  have hB1 : ∀ s ∈ Icc 0 R, |U₁ s| ≤ B := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hB₁ s hs).trans ((le_max_left B₁ B₂).trans (le_max_right 0 _))
  have hB2 : ∀ s ∈ Icc 0 R, |U₂ s| ≤ B := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hB₂ s hs).trans ((le_max_right B₁ B₂).trans (le_max_right 0 _))
  let D : ℝ → ℝ := fun s ↦ U₁ s - U₂ s
  have hD_cont : ContinuousOn D (Icc 0 R) := h1_1.continuousOn.sub h2_1.continuousOn
  let M : ℝ := |γ| + |κ| * (p * B ^ (p - 1))
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hf_lip : ∀ s ∈ Icc 0 R, |f₁ s - f₂ s| ≤ M * |D s| := fun s hs ↦ by
    rw [show f₁ s - f₂ s = (-γ) * D s - κ * (powerNonlin p (U₁ s) - powerNonlin p (U₂ s)) by
      dsimp [f₁, f₂, D]; ring]
    have hp_lip : |powerNonlin p (U₁ s) - powerNonlin p (U₂ s)| ≤ p * B ^ (p - 1) * |D s| :=
      abs_powerNonlin_sub_le hp (hB1 s hs) (hB2 s hs)
    have htri : |(-γ) * D s - κ * (powerNonlin p (U₁ s) - powerNonlin p (U₂ s))| ≤
        |γ| * |D s| + |κ| * |powerNonlin p (U₁ s) - powerNonlin p (U₂ s)| := by
      simpa [abs_mul] using abs_sub ((-γ) * D s) (κ * (powerNonlin p (U₁ s) - powerNonlin p (U₂ s)))
    have hmul_lip := mul_le_mul_of_nonneg_left hp_lip (abs_nonneg κ)
    dsimp [M]; linarith
  let d : ℝ → ℝ := fun s ↦ |D (max 0 (min R s))|
  have hd_cont : Continuous d :=
    continuous_abs.comp
      (hD_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩)
  have hd_eq : ∀ s ∈ Icc 0 R, d s = |D s| := fun s hs ↦ by
    simp [d, min_eq_right hs.2, max_eq_right hs.1]
  let W : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, d s
  have hW_deriv : ∀ r : ℝ, HasDerivAt W (d r) r :=
    fun r ↦ (hd_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hW_cont : Continuous W := Differentiable.continuous fun r ↦ (hW_deriv r).differentiableAt
  let Z : ℝ → ℝ × ℝ := fun r ↦ (D r, W r)
  let Z' : ℝ → ℝ × ℝ := fun r ↦ (deriv U₁ r - deriv U₂ r, d r)
  have hZ_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt Z (Z' r) r := fun r hr ↦
    ((hasDerivAt_of_contDiffOn_two h1_2 hr).1.sub
      (hasDerivAt_of_contDiffOn_two h2_2 hr).1).prodMk (hW_deriv r)
  have hZ_bound : ∀ r ∈ Ioo 0 R, ‖Z' r‖ ≤ (M + 1) * ‖Z r‖ + 0 := by
    intro r hr
    have hr_icc : r ∈ Icc 0 R := ⟨hr.1.le, hr.2.le⟩
    rw [add_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · have hpow_diff : r ^ (N - 1) * (deriv U₁ r - deriv U₂ r) =
          ∫ s in (0 : ℝ)..r, s ^ (N - 1) * (f₁ s - f₂ s) := by
        have h1 := hint1 hr_icc; have h2 := hint2 hr_icc
        rw [derivWithin_Icc_eq_deriv hr] at h1 h2
        have hi1 : IntervalIntegrable (fun s ↦ s ^ (N - 1) * f₁ s) volume 0 r :=
          (((continuous_pow (N - 1)).continuousOn.mul hf₁_cont).mono
            (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
        have hi2 : IntervalIntegrable (fun s ↦ s ^ (N - 1) * f₂ s) volume 0 r :=
          (((continuous_pow (N - 1)).continuousOn.mul hf₂_cont).mono
            (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
        simp_rw [mul_sub]; rw [intervalIntegral.integral_sub hi1 hi2, ← h1, ← h2]
      have hdom : ∀ᵐ s ∂volume, s ∈ Ioc 0 r →
          ‖s ^ (N - 1) * (f₁ s - f₂ s)‖ ≤ r ^ (N - 1) * M * d s :=
        Filter.Eventually.of_forall fun s hs ↦ by
          have hs_icc : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2.le⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs.1 _), hd_eq s hs_icc, mul_assoc]
          exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _) (hf_lip s hs_icc) (abs_nonneg _)
            (pow_nonneg hr.1.le _)
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le hr.1.le hdom
        ((continuous_const.mul hd_cont).intervalIntegrable 0 r)
      rw [← hpow_diff, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr.1 _),
        intervalIntegral.integral_const_mul] at hle_int
      have hW_nonneg : 0 ≤ W r :=
        intervalIntegral.integral_nonneg hr.1.le fun s _ ↦ abs_nonneg _
      have hWr_le : W r ≤ ‖Z r‖ := by simp [Z, Real.norm_eq_abs, abs_of_nonneg hW_nonneg]
      have hderiv_le : |deriv U₁ r - deriv U₂ r| ≤ M * W r :=
        le_of_mul_le_mul_left (by dsimp [W]; linarith) (pow_pos hr.1 (N - 1))
      dsimp only [Z']
      exact hderiv_le.trans ((mul_le_mul_of_nonneg_left hWr_le hM_nonneg).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    · dsimp only [Z']
      rw [hd_eq r hr_icc, abs_abs]
      exact (show |D r| ≤ ‖Z r‖ by simp [Z]).trans (by nlinarith [norm_nonneg (Z r)])
  intro r hr
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := Z) ⟨le_rfl, hR.le⟩
    (hD_cont.prodMk hW_cont.continuousOn) hZ_deriv (by simp [Z, D, W, h0] : ‖Z 0‖ ≤ 0) hZ_bound r hr
  rw [gronwallBound_ε0_δ0] at hgron
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (by simp [Z, D]) hgron))

/-! ### 6. Multiplier Negativity and Nonvanishing Origin Value -/

private lemma not_eqOn_zero_radialSlice_of_isNontrivialOnUnitBall {N : ℕ} (hN : 1 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hrad : Function.IsRadial u)
    (hnt : IsNontrivialOnUnitBall u) :
    ¬Set.EqOn (radialSlice hN u) 0 (Icc 0 1) := by
  intro hzero
  rcases isNontrivialOnUnitBall_iff.mp hnt with ⟨x, hx, hux⟩
  exact hux ((radialSlice_norm (hN := hN) hrad x).symm.trans
    (hzero ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩))

/-- For every `N ≥ 3` and `p ≥ p_c`, any nontrivial classical radial Dirichlet solution `(u, λ)`
on `B₁` has strictly negative Lagrange multiplier `λ < 0`. -/
theorem lam_neg_of_isRadialDirichletSol {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : sobolevCritPower N ≤ p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hnt : IsNontrivialOnUnitBall u) :
    lam < 0 := by
  have h1 : 1 ≤ N := by omega
  have hp1 : 1 < p := lt_of_lt_of_le (one_lt_sobolevCritPower hN) hp
  rcases isOneDimRadialSol_iff.mp (hsol.isOneDimRadialSol hN) with
    ⟨hU2, hU1, hU'0, hU1_val, hode_orig⟩
  rcases isRadialDirichletSol_iff.mp hsol with ⟨hrad, _, hc1_cb, _⟩
  let U : ℝ → ℝ := radialSlice (by omega) u
  have hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r + (-lam) * U r +
        1 * powerNonlin p (U r) = 0 := fun r hr ↦ by dsimp [U]; linarith [hode_orig r hr]
  have hU'1_ne : derivWithin U (Icc 0 1) 1 ≠ 0 := fun hU'1 ↦
    not_eqOn_zero_radialSlice_of_isNontrivialOnUnitBall h1 hrad hnt
      (eqOn_zero_of_radialODE_pos_zero hp1 zero_lt_one ⟨zero_lt_one, le_rfl⟩ hU2 hU1 hode
        hU1_val hU'1)
  have hnehari := radial_nehari_identity hN hp1 zero_lt_one hU2 hU1 hU'0 hU1_val hode
  have hpoho := radial_pohozaev_identity hN hp1 zero_lt_one hU2 hU1 hU'0 hU1_val hode
  let K₁ : ℝ := ∫ r in (0 : ℝ)..1, r ^ (N - 1) * (derivWithin U (Icc 0 1) r) ^ 2
  let M₁ : ℝ := ∫ r in (0 : ℝ)..1, r ^ (N - 1) * U r ^ 2
  let D₁ : ℝ := ∫ r in (0 : ℝ)..1, r ^ (N - 1) * |U r| ^ (p + 1)
  have hK₁_nonneg : 0 ≤ K₁ := intervalIntegral.integral_nonneg zero_le_one fun r hr ↦
    mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)
  have hM₁_pos : 0 < M₁ := by
    have hbm_pos := ballMass_pos_of_isNontrivialOnUnitBall hc1_cb.continuousOn hnt
    rw [ballMass_of_isRadial h1 hrad hc1_cb.continuousOn] at hbm_pos
    exact pos_of_mul_pos_right hbm_pos (unitSphereArea_pos h1).le
  have hD₁_eq : D₁ = K₁ + lam * M₁ := by
    change K₁ - (-lam) * M₁ - 1 * D₁ = 0 at hnehari; linarith
  have hpoho' : (derivWithin U (Icc 0 1) 1) ^ 2 / 2 =
      -lam * M₁ + ((N : ℝ) / (p + 1) - ((N : ℝ) - 2) / 2) * (K₁ + lam * M₁) := by
    rw [← hD₁_eq]; simpa [M₁, D₁] using hpoho
  let c₁ : ℝ := ((N : ℝ) - 2) / 2 - (N : ℝ) / (p + 1)
  let c₂ : ℝ := (N : ℝ) / 2 - (N : ℝ) / (p + 1)
  have hc₁_nonneg : 0 ≤ c₁ := by
    have hdiv_le : (N : ℝ) / (p + 1) ≤ (N : ℝ) / sobolevCritTwoStar N :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (sobolevCritTwoStar_pos hN)
        (by linarith [sobolevCritPower_add_one hN])
    rw [div_sobolevCritTwoStar_eq hN] at hdiv_le; dsimp [c₁]; linarith
  have hc₂_pos : 0 < c₂ := by
    have hrel : c₂ = c₁ + 1 := by dsimp [c₁, c₂]; ring
    linarith
  have hcomb : c₂ * M₁ * (-lam) = c₁ * K₁ + (derivWithin U (Icc 0 1) 1) ^ 2 / 2 := by
    dsimp [c₁, c₂]; linarith
  have hrhs_pos : 0 < c₁ * K₁ + (derivWithin U (Icc 0 1) 1) ^ 2 / 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hc₁_nonneg hK₁_nonneg)
      (half_pos (sq_pos_of_ne_zero hU'1_ne))
  rw [← hcomb] at hrhs_pos
  have hneg_lam : 0 < -lam := pos_of_mul_pos_right hrhs_pos (mul_pos hc₂_pos hM₁_pos).le
  linarith

/-- At the Sobolev critical power `p_c = (N + 2) / (N - 2)` (`N ≥ 3`), every nontrivial classical
radial Dirichlet solution `(u, λ)` on `B₁` satisfies `λ < 0`. -/
theorem crit_lam_neg_of_isRadialDirichletSol {N : ℕ} (hN : 3 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N (sobolevCritPower N) u lam)
    (hnt : IsNontrivialOnUnitBall u) :
    lam < 0 :=
  lam_neg_of_isRadialDirichletSol hN le_rfl hsol hnt

/-- For every `N ≥ 3` and `p > 1`, any nontrivial classical radial Dirichlet solution `(u, λ)` on
`B₁` satisfies `u(0) ≠ 0`. -/
theorem eval_zero_ne_zero_of_isRadialDirichletSol {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp : 1 < p) {u : EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hsol : IsRadialDirichletSol N p u lam) (hnt : IsNontrivialOnUnitBall u) :
    u 0 ≠ 0 := by
  intro hu0
  have h1 : 1 ≤ N := by omega
  rcases isOneDimRadialSol_iff.mp (hsol.isOneDimRadialSol hN) with ⟨hU2, hU1, hU'0, _, hode_orig⟩
  rcases isRadialDirichletSol_iff.mp hsol with ⟨hrad, _⟩
  let U : ℝ → ℝ := radialSlice (by omega) u
  have hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      deriv (deriv U) r + ((N : ℝ) - 1) / r * deriv U r + (-lam) * U r +
        1 * powerNonlin p (U r) = 0 := fun r hr ↦ by dsimp [U]; linarith [hode_orig r hr]
  have hzero := eqOn_of_radialODE_origin_cauchy (U₂ := 0) hN hp zero_lt_one hU2 hU1
    contDiffOn_const contDiffOn_const hode (fun _ _ ↦ by simp [powerNonlin_def])
    (by simpa [U, radialSlice_zero] using hu0) hU'0 (by simp)
  exact not_eqOn_zero_radialSlice_of_isNontrivialOnUnitBall h1 hrad hnt hzero

end Papers.arxiv_2610_04935
