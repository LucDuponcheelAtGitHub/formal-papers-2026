module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2604_26819.OneDimComparison

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Dimension Monotonicity of Sub-Gaussian Convex Comparison and Tail Equivalence

This module establishes finite-dimensional upper bounds and dimension monotonicity for the
multivariate sub-Gaussian convex-order comparison constant `Papers.arxiv_2604_26819.cmgfDim`,
together with the universal-constant equivalence between tail-sense and moment-generating-function
$1$-sub-Gaussianity from Yihan Zhang, *Sharp One-Dimensional Sub-Gaussian Comparison in Convex
Order* (`arXiv:2604.26819v2`):

1. **Nonemptiness and finite-dimensional upper bound**: characterizing `subgaussianComparisonSet 0`
   as `Set.Ioi 0` (`cmgfDim 0 = 0`), proving via coordinate-axis Gaussian reflection, Jensen's
   inequality, and one-dimensional sharp sub-Gaussian comparison that `d * √(π / 2)` belongs to
   `subgaussianComparisonSet d` for every `d ≥ 1`, and deducing nonemptiness of
   `subgaussianComparisonSet d` and `cmgfDim d ≤ d * √(π / 2)` for all `d : ℕ`.
2. **Dimension monotonicity**: lifting $d$-dimensional $1$-sub-Gaussian laws and convex functions
   along the isometric coordinate embedding `ℝ^d →ₗᵢ[ℝ] ℝ^{d+1}` and projecting standard Gaussian
   laws back to `ℝ^d` to prove `subgaussianComparisonSet (d + 1) ⊆ subgaussianComparisonSet d`,
   `cmgfDim d ≤ cmgfDim (d + 1)`, `Monotone cmgfDim`, and `√(π / 2) ≤ cmgfDim d` for `d ≥ 1`.
3. **Tail-sense $1$-sub-Gaussianity and MGF equivalence**: defining scalar and vector tail-sense
   $1$-sub-Gaussian predicates (`Papers.arxiv_2604_26819.IsTailSubgaussian1D`,
   `Papers.arxiv_2604_26819.IsTailSubgaussianVec`), proving MGF-to-tail transfer with constant
   `c₂ = 1` via Chernoff bounds and tail-to-MGF transfer with explicit universal constant
   `c₁ = 1 / 6` via layer-cake Gaussian quadratic exponential integrability, and deducing
   nonemptiness and explicit two-sided bounds `cmgf ≤ ctail ≤ 6 * √(π / 2)` for the tail
   comparison constant `Papers.arxiv_2604_26819.ctail`.

## Main declarations

* `Papers.arxiv_2604_26819.subgaussianComparisonSet_zero`, `Papers.arxiv_2604_26819.cmgfDim_zero`,
  `Papers.arxiv_2604_26819.mul_sqrt_pi_div_two_mem_subgaussianComparisonSet`,
  `Papers.arxiv_2604_26819.subgaussianComparisonSet_nonempty`,
  `Papers.arxiv_2604_26819.cmgfDim_le_mul_sqrt_pi_div_two`.
* `Papers.arxiv_2604_26819.subgaussianComparisonSet_succ_subset`,
  `Papers.arxiv_2604_26819.cmgfDim_le_succ`, `Papers.arxiv_2604_26819.cmgfDim_monotone`,
  `Papers.arxiv_2604_26819.sqrt_pi_div_two_le_cmgfDim`.
* `Papers.arxiv_2604_26819.IsTailSubgaussian1D`, `Papers.arxiv_2604_26819.IsTailSubgaussianVec`,
  `Papers.arxiv_2604_26819.HasSubgaussianMGF.isTailSubgaussian1D`,
  `Papers.arxiv_2604_26819.IsSubgaussianVec.isTailSubgaussianVec_of_integrable`,
  `Papers.arxiv_2604_26819.IsSubgaussianVec.isTailSubgaussianVec`,
  `Papers.arxiv_2604_26819.IsTailSubgaussian1D.hasSubgaussianMGF_thirtySix`,
  `Papers.arxiv_2604_26819.IsTailSubgaussian1D.hasSubgaussianMGF_one_div_six_mul`,
  `Papers.arxiv_2604_26819.IsTailSubgaussianVec.isSubgaussianVec_one_div_six_smul`,
  `Papers.arxiv_2604_26819.exists_pos_universal_constants_tail_mgf_1D`,
  `Papers.arxiv_2604_26819.exists_pos_universal_constants_tail_mgf_euclideanSpace`.
* `Papers.arxiv_2604_26819.tailSubgaussianComparisonSet1D`, `Papers.arxiv_2604_26819.ctail`,
  `Papers.arxiv_2604_26819.six_mul_sqrt_pi_div_two_mem_tailSubgaussianComparisonSet1D`,
  `Papers.arxiv_2604_26819.tailSubgaussianComparisonSet1D_nonempty`,
  `Papers.arxiv_2604_26819.cmgf_le_ctail`,
  `Papers.arxiv_2604_26819.ctail_le_six_mul_sqrt_pi_div_two`.

## Source correspondence

Corresponds to `cx_mgf.tex` (`arXiv:2604.26819v2`):
* `\label{eqn:notion1}`, `\label{eqn:notion2}` (lines 75–90): `IsTailSubgaussianVec`,
  `IsSubgaussianVec.isTailSubgaussianVec_of_integrable`, `IsSubgaussianVec.isTailSubgaussianVec`,
  `IsTailSubgaussianVec.isSubgaussianVec_one_div_six_smul`,
  `exists_pos_universal_constants_tail_mgf_1D`,
  `exists_pos_universal_constants_tail_mgf_euclideanSpace`.
* `\label{rk:compare}` (lines 133–146): `IsTailSubgaussian1D`,
  `HasSubgaussianMGF.isTailSubgaussian1D`,
  `IsTailSubgaussian1D.hasSubgaussianMGF_one_div_six_mul`,
  `tailSubgaussianComparisonSet1D`, `ctail`,
  `six_mul_sqrt_pi_div_two_mem_tailSubgaussianComparisonSet1D`,
  `tailSubgaussianComparisonSet1D_nonempty`, `cmgf_le_ctail`,
  `ctail_le_six_mul_sqrt_pi_div_two`.
* `\label{rk:highd}` and Appendix D `\label{app:rk}`, `\label{lem:mono}` (lines 204–208,
  1561–1590): `subgaussianComparisonSet_zero`, `cmgfDim_zero`,
  `mul_sqrt_pi_div_two_mem_subgaussianComparisonSet`, `subgaussianComparisonSet_nonempty`,
  `cmgfDim_le_mul_sqrt_pi_div_two`, `subgaussianComparisonSet_succ_subset`,
  `cmgfDim_le_succ`, `cmgfDim_monotone`, `sqrt_pi_div_two_le_cmgfDim`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2604_26819

/-! ### 1. Nonemptiness of `subgaussianComparisonSet d` and finite-dimensional upper bound -/

section DimensionZeroAndFiniteUpperBound

private lemma isConvexOrderLe_of_linearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (T : E →L[ℝ] F) {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    IsConvexOrderLe (μ.map T) (ν.map T) := by
  rw [← isRVConvexOrderLe_iff_isConvexOrderLe_map T.measurable.aemeasurable
    T.measurable.aemeasurable, isRVConvexOrderLe_iff]
  exact ⟨T.integrable_comp h.integrable_left, T.integrable_comp h.integrable_right,
    fun f hf hfμ hfν ↦ h.integral_le (hf.comp_linearMap T.toLinearMap) hfμ hfν⟩

/-- In dimension `0`, every `c > 0` belongs to `subgaussianComparisonSet 0`. -/
theorem subgaussianComparisonSet_zero : subgaussianComparisonSet 0 = Set.Ioi 0 := by
  ext c
  rw [mem_subgaussianComparisonSet_iff, Set.mem_Ioi, and_iff_left_iff_imp]
  intro _ μ hμ_prob _
  let E := EuclideanSpace ℝ (Fin 0)
  let γ : Measure E := multivariateGaussian 0 (1 : Matrix (Fin 0) (Fin 0) ℝ)
  let ν : Measure E := γ.map (fun x ↦ c • x)
  have hsmul_meas : Measurable (fun x : E ↦ c • x) := (continuous_const_smul c).measurable
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsmul_meas.aemeasurable).mpr inferInstance
  have hid_eq : (id : E → E) = fun _ ↦ 0 := funext fun x ↦ Subsingleton.elim x 0
  rw [isConvexOrderLe_iff]
  refine ⟨hid_eq ▸ integrable_const 0, hid_eq ▸ integrable_const 0, fun f _ _ _ ↦ ?_⟩
  have hf_eq : f = fun _ : E ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  rw [hf_eq, integral_const, integral_const, probReal_univ, probReal_univ]

/-- In dimension `0`, `cmgfDim 0 = 0`. -/
@[simp, grind =]
theorem cmgfDim_zero : cmgfDim 0 = 0 := by
  refine le_antisymm ?_ (cmgfDim_nonneg 0)
  rw [cmgfDim_def, subgaussianComparisonSet_zero]
  exact le_of_forall_pos_le_add fun ε hε ↦
    (csInf_le ⟨0, fun _ hx ↦ le_of_lt hx⟩ hε).trans_eq (zero_add ε).symm

private lemma map_coord_stdMultivariateGaussian (d : ℕ) (i : Fin d) :
    (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ z i) =
      gaussianReal 0 1 := by
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) :=
    (measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin d) ↦ z i) ∘ WithLp.toLp 2) = Function.eval i := rfl
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map hproj_meas (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable, hcomp]
  simpa only [PiLp.zero_apply] using
    (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) i).map_eq

private lemma map_axisReflect_stdMultivariateGaussian (d : ℕ) (i : Fin d) :
    (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
      (Matrix.diagonal (fun k : Fin d ↦ if k = i then (1 : ℝ) else -1)).toEuclideanLin =
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun k ↦ if k = i then 1 else -1
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one S 0
  have hcov : S * 1 * S.transpose = 1 := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun k : Fin d ↦ (if k = i then (1 : ℝ) else -1) *
        (if k = i then (1 : ℝ) else -1)) = fun _ ↦ 1 := by
      ext k; split_ifs <;> norm_num
    rw [hdiag, Matrix.diagonal_one]
  simpa only [add_zero, map_zero, hcov] using h

private lemma avg_axisReflect_eq_single {d : ℕ} (i : Fin d) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) • (c • z) +
      (1 / 2 : ℝ) • (c • (Matrix.diagonal
        (fun k : Fin d ↦ if k = i then (1 : ℝ) else -1)).toEuclideanLin z) =
      (c * z i) • EuclideanSpace.single i 1 := by
  ext k
  have hlin :
      ((Matrix.diagonal fun k : Fin d ↦ if k = i then (1 : ℝ) else -1).toEuclideanLin z) k =
      (if k = i then (1 : ℝ) else -1) * z k := by
    change ((Matrix.diagonal fun k : Fin d ↦ if k = i then (1 : ℝ) else -1).mulVec z.ofLp) k = _
    rw [Matrix.mulVec_diagonal]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hlin, EuclideanSpace.single,
    PiLp.ofLp_single]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, Pi.single_eq_same]; ring
  · simp only [hki, ↓reduceIte, Pi.single_eq_of_ne hki]; ring

private lemma integrable_of_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g f h : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (h1 : ∀ x, g x ≤ f x) (h2 : ∀ x, f x ≤ h x) : Integrable f μ := by
  refine (hg.norm.add hh.norm).mono' hf_meas (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h1 x, neg_abs_le (g x), abs_nonneg (h x)],
    by linarith [h2 x, le_abs_self (h x), abs_nonneg (g x)]⟩

private lemma integrable_and_integral_axis_le_stdMultivariateGaussian {d : ℕ} (i : Fin d) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfcγ : Integrable (fun z ↦ f (c • z))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))) :
    Integrable (fun z ↦ f ((c * z i) • EuclideanSpace.single i 1))
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      ∫ z, f ((c * z i) • EuclideanSpace.single i 1)
          ∂multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) ≤
        ∫ z, f (c • z) ∂multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun k ↦ if k = i then 1 else -1
  let R : E →L[ℝ] E := S.toEuclideanLin.toContinuousLinearMap
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hR_map : γ.map R = γ := map_axisReflect_stdMultivariateGaussian d i
  have hfR_meas : AEStronglyMeasurable (fun z : E ↦ f (c • z)) (γ.map R) :=
    hR_map.symm ▸ hfcγ.aestronglyMeasurable
  have hfcR : Integrable (fun z : E ↦ f (c • R z)) γ :=
    (integrable_map_measure hfR_meas R.measurable.aemeasurable).mp (hR_map.symm ▸ hfcγ)
  have hint_eq : ∫ z, f (c • R z) ∂γ = ∫ z, f (c • z) ∂γ := by
    have h := integral_map R.measurable.aemeasurable hfR_meas
    rw [hR_map] at h
    exact h.symm
  obtain ⟨L, U, hle, -⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let A : E →L[ℝ] E :=
    (c • EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hA_eq : ∀ z : E, A z = (c * z i) • EuclideanSpace.single i 1 := fun _ ↦ rfl
  have hlow_int : Integrable (fun z : E ↦ L 0 (A z) + U 0) γ :=
    ((L 0).comp A).integrable_comp IsGaussian.integrable_id |>.add (integrable_const (U 0))
  have hup_int : Integrable (fun z : E ↦ (1 / 2 : ℝ) * f (c • z) + (1 / 2 : ℝ) * f (c • R z)) γ :=
    (hfcγ.const_mul (1 / 2)).add (hfcR.const_mul (1 / 2))
  have hconv_pt : ∀ z : E, f ((c * z i) • EuclideanSpace.single i 1) ≤
      (1 / 2 : ℝ) * f (c • z) + (1 / 2 : ℝ) * f (c • R z) := fun z ↦ by
    have hj := hf.2 (mem_univ (c • z)) (mem_univ (c • R z))
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hRz : S.toEuclideanLin z = R z := rfl
    rw [← hRz, avg_axisReflect_eq_single i c z] at hj
    dsimp only [smul_eq_mul] at hj
    exact hj
  have haxis_int : Integrable (fun z : E ↦ f ((c * z i) • EuclideanSpace.single i 1)) γ :=
    integrable_of_le_of_le (hfc.comp A.continuous).aestronglyMeasurable hlow_int hup_int
      (fun z ↦ hle 0 (A z)) hconv_pt
  refine ⟨haxis_int, (integral_mono haxis_int hup_int hconv_pt).trans_eq ?_⟩
  rw [integral_add (hfcγ.const_mul (1 / 2)) (hfcR.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, hint_eq]
  ring

/-- For every `d ≥ 1`, `(d : ℝ) * √(π / 2)` belongs to `subgaussianComparisonSet d`. -/
theorem mul_sqrt_pi_div_two_mem_subgaussianComparisonSet {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * √(Real.pi / 2) ∈ subgaussianComparisonSet d := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  set b : ℝ := √(Real.pi / 2)
  set c : ℝ := (d : ℝ) * b
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos Real.pi_pos zero_lt_two)
  have hc_pos : 0 < c := mul_pos hd_pos hb_pos
  rw [mem_subgaussianComparisonSet_iff]
  refine ⟨hc_pos, fun μ hμ_prob hμ ↦ ?_⟩
  have hsmul_meas : Measurable (fun x : E ↦ c • x) := (continuous_const_smul c).measurable
  have hid_γ : Integrable id (γ.map (fun x : E ↦ c • x)) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hsmul_meas.aemeasurable).mpr
      ((c • ContinuousLinearMap.id ℝ E).integrable_comp IsGaussian.integrable_id)
  rw [isConvexOrderLe_iff]
  refine ⟨IsSubgaussianVec.integrable_euclideanSpace hμ, hid_γ, fun f hf hfμ hfγ ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hfcγ : Integrable (fun z : E ↦ f (c • z)) γ :=
    (integrable_map_measure hfc.aestronglyMeasurable hsmul_meas.aemeasurable).mp hfγ
  have hint_rhs : ∫ y, f y ∂γ.map (fun x : E ↦ c • x) = ∫ z, f (c • z) ∂γ :=
    integral_map hsmul_meas.aemeasurable hfc.aestronglyMeasurable
  have hcoord : ∀ i : Fin d,
      Integrable (fun x : E ↦ f (((d : ℝ) * x i) • EuclideanSpace.single i 1)) μ ∧
        ∫ x, f (((d : ℝ) * x i) • EuclideanSpace.single i 1) ∂μ ≤ ∫ z, f (c • z) ∂γ := by
    intro i
    obtain ⟨haxis_int, haxis_le⟩ :=
      integrable_and_integral_axis_le_stdMultivariateGaussian i c hf hfcγ
    let L_i : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E ((d : ℝ) • EuclideanSpace.single i 1)
    let g : ℝ → ℝ := fun r ↦ f (((d : ℝ) * r) • EuclideanSpace.single i 1)
    have hg_eq : g = f ∘ L_i := funext fun r ↦ by
      simp [g, L_i, smul_smul, mul_comm]
    have hg_conv : ConvexOn ℝ Set.univ g := hg_eq ▸ hf.comp_linearMap L_i
    have hg_cont : Continuous g := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
    have hproj_meas : Measurable (fun z : E ↦ z i) :=
      (measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
    have hb_meas : Measurable (fun r : ℝ ↦ b * r) := measurable_const_mul b
    have hγ_coord : γ.map (fun z : E ↦ z i) = gaussianReal 0 1 :=
      map_coord_stdMultivariateGaussian d i
    have hgb_eq : ∀ r : ℝ, g (b * r) = f ((c * r) • EuclideanSpace.single i 1) := fun r ↦ by
      dsimp only [g, c]; rw [mul_assoc]
    have hg_gauss_int : Integrable g ((gaussianReal 0 1).map (fun r ↦ b * r)) := by
      rw [integrable_map_measure hg_cont.aestronglyMeasurable hb_meas.aemeasurable, ← hγ_coord]
      have hmeas_gb : AEStronglyMeasurable (fun r : ℝ ↦ g (b * r)) (γ.map (fun z : E ↦ z i)) :=
        (hg_cont.comp (continuous_const_mul b)).aestronglyMeasurable
      exact (integrable_map_measure hmeas_gb hproj_meas.aemeasurable).mpr
        (by simpa only [Function.comp_def, hgb_eq] using haxis_int)
    have hg_gauss_eq : ∫ y, g y ∂(gaussianReal 0 1).map (fun r ↦ b * r) =
        ∫ z, f ((c * z i) • EuclideanSpace.single i 1) ∂γ := by
      rw [integral_map hb_meas.aemeasurable hg_cont.aestronglyMeasurable, ← hγ_coord,
        integral_map (f := fun r : ℝ ↦ g (b * r)) hproj_meas.aemeasurable
          (hg_cont.comp (continuous_const_mul b)).aestronglyMeasurable]
      simp_rw [hgb_eq]
    let μ_i : Measure ℝ := μ.map (fun x : E ↦ x i)
    have hμ_i_prob : IsProbabilityMeasure μ_i :=
      (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr hμ_prob
    have hμ_i_sub : HasSubgaussianMGF id 1 μ_i :=
      (HasSubgaussianMGF.id_map_iff hproj_meas.aemeasurable).mpr
        (hμ.hasSubgaussianMGF_coord_euclideanSpace i)
    have hcx_i : IsConvexOrderLe μ_i ((gaussianReal 0 1).map (fun r ↦ b * r)) :=
      isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal hμ_i_sub
    have hg_μ_i_int : Integrable g μ_i :=
      IsConvexOrderLe.integrable_left_of_convexOn hcx_i hg_conv hg_gauss_int
    have hg_μ_int : Integrable (fun x : E ↦ f (((d : ℝ) * x i) • EuclideanSpace.single i 1)) μ :=
      (integrable_map_measure hg_cont.aestronglyMeasurable hproj_meas.aemeasurable).mp hg_μ_i_int
    refine ⟨hg_μ_int, ?_⟩
    have hint_μ_i : ∫ x, f (((d : ℝ) * x i) • EuclideanSpace.single i 1) ∂μ = ∫ r, g r ∂μ_i :=
      (integral_map hproj_meas.aemeasurable hg_cont.aestronglyMeasurable).symm
    rw [hint_μ_i]
    exact (hcx_i.integral_le hg_conv hg_μ_i_int hg_gauss_int).trans (hg_gauss_eq.trans_le haxis_le)
  have hsum_weights : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd_pos.ne']
  have hpt_le : ∀ x : E, f x ≤
      ∑ i : Fin d, (1 / (d : ℝ)) * f (((d : ℝ) * x i) • EuclideanSpace.single i 1) := fun x ↦ by
    have hx_eq : ∑ i : Fin d, (1 / (d : ℝ)) • (((d : ℝ) * x i) • EuclideanSpace.single i (1 : ℝ)) =
        x := by
      apply (EuclideanSpace.equiv (Fin d) ℝ).injective
      ext k
      rw [map_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin d,
          (EuclideanSpace.equiv (Fin d) ℝ
            ((1 / (d : ℝ)) • (((d : ℝ) * x i) • EuclideanSpace.single i (1 : ℝ)))) k =
          if k = i then (d : ℝ)⁻¹ * ((d : ℝ) * x i) else 0 := fun i ↦ by
        simp [EuclideanSpace.single]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change (d : ℝ)⁻¹ * ((d : ℝ) * x k) = x k
      field_simp [hd_pos.ne']
    have hj := hf.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin d ↦ 1 / (d : ℝ))
      (p := fun i : Fin d ↦ ((d : ℝ) * x i) • EuclideanSpace.single i 1)
      (fun _ _ ↦ by positivity) hsum_weights (fun _ _ ↦ mem_univ _)
    simpa only [hx_eq, smul_eq_mul] using hj
  have hsum_int : Integrable
      (fun x : E ↦ ∑ i : Fin d, (1 / (d : ℝ)) *
        f (((d : ℝ) * x i) • EuclideanSpace.single i 1)) μ :=
    integrable_finsetSum _ fun i _ ↦ (hcoord i).1.const_mul (1 / (d : ℝ))
  rw [hint_rhs]
  calc ∫ x, f x ∂μ
      ≤ ∫ x, (∑ i : Fin d, (1 / (d : ℝ)) *
          f (((d : ℝ) * x i) • EuclideanSpace.single i 1)) ∂μ :=
        integral_mono hfμ hsum_int hpt_le
    _ = ∑ i : Fin d, (1 / (d : ℝ)) *
          ∫ x, f (((d : ℝ) * x i) • EuclideanSpace.single i 1) ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ (hcoord i).1.const_mul (1 / (d : ℝ))]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ ∑ _i : Fin d, (1 / (d : ℝ)) * ∫ z, f (c • z) ∂γ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i).2 (by positivity)
    _ = ∫ z, f (c • z) ∂γ := by
        rw [← Finset.sum_mul, hsum_weights, one_mul]

/-- For every dimension `d : ℕ`, `subgaussianComparisonSet d` is nonempty. -/
theorem subgaussianComparisonSet_nonempty (d : ℕ) : (subgaussianComparisonSet d).Nonempty := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [subgaussianComparisonSet_zero]
    exact ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  · exact ⟨(d : ℝ) * √(Real.pi / 2), mul_sqrt_pi_div_two_mem_subgaussianComparisonSet hd⟩

/-- Finite-dimensional upper bound `cmgfDim d ≤ d * √(π / 2)` for every `d : ℕ`. -/
theorem cmgfDim_le_mul_sqrt_pi_div_two (d : ℕ) : cmgfDim d ≤ (d : ℝ) * √(Real.pi / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [cmgfDim_def]
    exact csInf_le (bddBelow_subgaussianComparisonSet d)
      (mul_sqrt_pi_div_two_mem_subgaussianComparisonSet hd)

end DimensionZeroAndFiniteUpperBound

/-! ### 2. Dimension monotonicity (`cmgfDim d ≤ cmgfDim (d + 1)`) -/

section DimensionMonotonicity

private noncomputable def euclideanEmbedSucc (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
  map_add' x y := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  map_smul' a x := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    rw [Fin.sum_univ_castSucc]
    simp

private noncomputable def euclideanProjPred (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ z (Fin.castSucc i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_castSucc]
      exact le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_euclideanProjPred_le (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖euclideanProjPred d z‖ ≤ ‖z‖ :=
  ((euclideanProjPred d).le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg z)
      (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma euclideanProjPred_embedSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanProjPred d (euclideanEmbedSucc d x) = x := by
  ext i
  change Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0 (Fin.castSucc i) = x i
  simp

private lemma inner_euclideanEmbedSucc (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (euclideanEmbedSucc d x) = inner ℝ (euclideanProjPred d u) x := by
  change inner ℝ u (WithLp.toLp 2 (Fin.snoc x.ofLp 0)) =
    inner ℝ (WithLp.toLp 2 (fun i : Fin d ↦ u (Fin.castSucc i))) x
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp

private lemma map_euclideanProjPred_stdMultivariateGaussian (d : ℕ) :
    (multivariateGaussian 0 (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).map
      (euclideanProjPred d) =
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hfn : (euclideanProjPred d :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ WithLp.toLp 2 fun k ↦ x (Fin.castSucc k) := rfl
  rw [hfn]
  convert TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (d + 1))) Matrix.PosSemidef.one
    (Fin.castSucc : Fin d → Fin (d + 1)) using 2
  · ext k; simp
  · exact (Matrix.submatrix_one Fin.castSucc (Fin.castSucc_injective d)).symm

/-- Every admissible sub-Gaussian convex comparison constant in dimension `d + 1` is also admissible
in dimension `d`. -/
theorem subgaussianComparisonSet_succ_subset (d : ℕ) :
    subgaussianComparisonSet (d + 1) ⊆ subgaussianComparisonSet d := by
  intro c hc
  obtain ⟨hc_pos, hc_dom⟩ := mem_subgaussianComparisonSet_iff.mp hc
  rw [mem_subgaussianComparisonSet_iff]
  refine ⟨hc_pos, fun μ hμ_prob hμ ↦ ?_⟩
  let ι := euclideanEmbedSucc d
  let π := euclideanProjPred d
  have hι_meas : Measurable ι := ι.continuous.measurable
  have hπ_meas : Measurable π := π.measurable
  have hν_prob : IsProbabilityMeasure (μ.map ι) :=
    (Measure.isProbabilityMeasure_map_iff hι_meas.aemeasurable).mpr hμ_prob
  have hν_sub : IsSubgaussianVec id 1 (μ.map ι) := by
    rw [isSubgaussianVec_one_iff_forall_mem_sphere]
    intro u hu
    have hu_norm : ‖π u‖ ≤ 1 :=
      (norm_euclideanProjPred_le d u).trans_eq (mem_sphere_zero_iff_norm.mp hu)
    have hinner_meas : Measurable (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ inner ℝ u z) :=
      (continuous_const.inner continuous_id).measurable
    have hmap_u : (μ.map ι).map (fun z ↦ inner ℝ u z) = μ.map (fun x ↦ inner ℝ (π u) x) := by
      rw [Measure.map_map hinner_meas hι_meas]
      congr 1; funext x; exact inner_euclideanEmbedSucc d u x
    simp only [id_eq]
    rw [← HasSubgaussianMGF.id_map_iff hinner_meas.aemeasurable, hmap_u]
    exact (HasSubgaussianMGF.id_map_iff (innerSL ℝ (π u)).measurable.aemeasurable).mpr
      (hμ.hasSubgaussianMGF_inner_of_norm_le_one hu_norm)
  have hcx_succ := hc_dom (μ.map ι) hν_prob hν_sub
  have hcx_proj := isConvexOrderLe_of_linearMap π hcx_succ
  have hleft : (μ.map ι).map π = μ := by
    rw [Measure.map_map hπ_meas hι_meas]
    have hcomp : π ∘ ι = id := funext (euclideanProjPred_embedSucc d)
    rw [hcomp, Measure.map_id]
  have hright : ((multivariateGaussian 0 (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).map
      (fun z ↦ c • z)).map π =
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ c • x) := by
    rw [Measure.map_map hπ_meas (continuous_const_smul c).measurable,
      ← map_euclideanProjPred_stdMultivariateGaussian d,
      Measure.map_map (continuous_const_smul c).measurable hπ_meas]
    exact congrArg (fun f ↦ Measure.map f _) (funext fun z ↦ π.map_smul c z)
  rwa [hleft, hright] at hcx_proj

/-- Dimension monotonicity step `cmgfDim d ≤ cmgfDim (d + 1)` for every `d : ℕ`. -/
theorem cmgfDim_le_succ (d : ℕ) : cmgfDim d ≤ cmgfDim (d + 1) := by
  rw [cmgfDim_def, cmgfDim_def]
  exact csInf_le_csInf (bddBelow_subgaussianComparisonSet d)
    (subgaussianComparisonSet_nonempty (d + 1)) (subgaussianComparisonSet_succ_subset d)

/-- The $d$-dimensional sub-Gaussian comparison constant `cmgfDim` is monotone in `d : ℕ`. -/
theorem cmgfDim_monotone : Monotone cmgfDim :=
  monotone_nat_of_le_succ cmgfDim_le_succ

/-- For every dimension `d ≥ 1`, `√(π / 2) ≤ cmgfDim d`. -/
theorem sqrt_pi_div_two_le_cmgfDim {d : ℕ} (hd : 1 ≤ d) : √(Real.pi / 2) ≤ cmgfDim d := by
  rw [← cmgfDim_one_eq_sqrt_pi_div_two]
  exact cmgfDim_monotone hd

end DimensionMonotonicity

/-! ### 3. Tail-sense $1$-sub-Gaussianity and universal-constant equivalence with MGF -/

section TailSenseSubgaussianity

/-- A real random variable `X : Ω → ℝ` under `P` is **$1$-sub-Gaussian in the tail sense** if `X` is
integrable with expectation `0` and satisfies
`P.real {ω | t < |X ω|} ≤ min 1 (2 * exp (-t ^ 2 / 2))` for all `t ≥ 0`. -/
def IsTailSubgaussian1D {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
    ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |X ω|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2))

lemma isTailSubgaussian1D_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    IsTailSubgaussian1D X P =
      (Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
        ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |X ω|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2))) := by rfl

@[simp, grind =]
lemma isTailSubgaussian1D_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω} :
    IsTailSubgaussian1D X P ↔
      Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
        ∀ t : ℝ, 0 ≤ t → P.real {ω | t < |X ω|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2)) := by rfl

lemma IsTailSubgaussian1D.integrable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (h : IsTailSubgaussian1D X P) : Integrable X P := h.1

lemma IsTailSubgaussian1D.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (h : IsTailSubgaussian1D X P) : ∫ ω, X ω ∂P = 0 := h.2.1

lemma IsTailSubgaussian1D.measureReal_abs_gt_le {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (h : IsTailSubgaussian1D X P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |X ω|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2)) := h.2.2 t ht

/-- A random vector `X : Ω → E` in a real inner product space `E` under `P` is
**$1$-sub-Gaussian in the tail sense** if `X` is Bochner integrable with expectation `0` and every
unit-sphere projection `ω ↦ inner ℝ v (X ω)` (`v ∈ Metric.sphere 0 1`) satisfies the two-sided
Gaussian tail bound `P.real {ω | t < |inner ℝ v (X ω)|} ≤ min 1 (2 * exp (-t ^ 2 / 2))` for `t ≥ 0`.
-/
def IsTailSubgaussianVec {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Ω → E) (P : Measure Ω) : Prop :=
  Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
    ∀ v ∈ Metric.sphere (0 : E) 1, ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t < |inner ℝ v (X ω)|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2))

lemma isTailSubgaussianVec_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Ω → E) (P : Measure Ω) :
    IsTailSubgaussianVec X P =
      (Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
        ∀ v ∈ Metric.sphere (0 : E) 1, ∀ t : ℝ, 0 ≤ t →
          P.real {ω | t < |inner ℝ v (X ω)|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2))) := by rfl

@[simp, grind =]
lemma isTailSubgaussianVec_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {P : Measure Ω} :
    IsTailSubgaussianVec X P ↔
      Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
        ∀ v ∈ Metric.sphere (0 : E) 1, ∀ t : ℝ, 0 ≤ t →
          P.real {ω | t < |inner ℝ v (X ω)|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2)) := by rfl

lemma IsTailSubgaussianVec.integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {P : Measure Ω} (h : IsTailSubgaussianVec X P) :
    Integrable X P := h.1

lemma IsTailSubgaussianVec.integral_eq_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Ω → E} {P : Measure Ω} (h : IsTailSubgaussianVec X P) :
    ∫ ω, X ω ∂P = 0 := h.2.1

lemma IsTailSubgaussianVec.measureReal_abs_inner_gt_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Ω → E} {P : Measure Ω}
    (h : IsTailSubgaussianVec X P) {v : E} (hv : v ∈ Metric.sphere (0 : E) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t < |inner ℝ v (X ω)|} ≤ min 1 (2 * Real.exp (-t ^ 2 / 2)) := h.2.2 v hv t ht

/-- On a real Hilbert space `E`, every unit-sphere projection of a tail-sense $1$-sub-Gaussian
random vector is a scalar tail-sense $1$-sub-Gaussian random variable. -/
theorem IsTailSubgaussianVec.isTailSubgaussian1D_inner {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Ω → E} {P : Measure Ω}
    (h : IsTailSubgaussianVec X P) {v : E} (hv : v ∈ Metric.sphere (0 : E) 1) :
    IsTailSubgaussian1D (fun ω ↦ inner ℝ v (X ω)) P := by
  refine ⟨(innerSL ℝ v).integrable_comp h.integrable, ?_, h.2.2 v hv⟩
  change ∫ ω, innerSL ℝ v (X ω) ∂P = 0
  rw [(innerSL ℝ v).integral_comp_comm h.integrable, h.integral_eq_zero, map_zero]

/-- On a probability space, every MGF-sense $1$-sub-Gaussian real random variable is
$1$-sub-Gaussian in the tail sense (with constant `c₂ = 1`). -/
theorem HasSubgaussianMGF.isTailSubgaussian1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasSubgaussianMGF X 1 P) : IsTailSubgaussian1D X P := by
  refine ⟨hX.integrable, hX.integral_eq_zero, fun t ht ↦ le_min ?_ ?_⟩
  · exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  · have hsub : {ω | t < |X ω|} ⊆ {ω | t ≤ |X ω|} := fun _ (h : t < _) ↦ h.le
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (by simpa using hX.measure_abs_ge_le zero_lt_one ht)

/-- On a probability space, every Bochner-integrable MGF-sense $1$-sub-Gaussian random vector in a
real inner product space `E` is $1$-sub-Gaussian in the tail sense. -/
theorem IsSubgaussianVec.isTailSubgaussianVec_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : IsSubgaussianVec X 1 P) (hX_int : Integrable X P) :
    IsTailSubgaussianVec X P := by
  refine ⟨hX_int, ?_, fun v hv t ht ↦
    (HasSubgaussianMGF.isTailSubgaussian1D
      (hX.hasSubgaussianMGF_inner_of_norm_le_one
        (mem_sphere_zero_iff_norm.mp hv).le)).measureReal_abs_gt_le ht⟩
  by_cases hE : CompleteSpace E
  · apply ext_inner_left ℝ
    intro v
    rw [inner_zero_right, ← innerSL_apply_apply ℝ,
      ← (innerSL ℝ v).integral_comp_comm hX_int]
    exact (hX v).integral_eq_zero
  · exact integral_of_not_completeSpace hE

/-- On a probability space, every MGF-sense $1$-sub-Gaussian random vector in
`EuclideanSpace ℝ (Fin d)` is $1$-sub-Gaussian in the tail sense. -/
theorem IsSubgaussianVec.isTailSubgaussianVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsSubgaussianVec X 1 P) : IsTailSubgaussianVec X P :=
  IsSubgaussianVec.isTailSubgaussianVec_of_integrable hX
    (IsSubgaussianVec.integrable_euclideanSpace hX)

private lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total u 0 with hu | hu
  · let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp t - (1 + t)) t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + t) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by push_cast; ring)
      exact (Real.hasDerivAt_exp t).sub hd
    have hg_mono : MonotoneOn g Set.univ :=
      monotoneOn_of_deriv_nonneg convex_univ
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ by rw [(hg_deriv t).deriv]; linarith [Real.add_one_le_exp t])
    have hgu : g u ≤ g 0 := hg_mono (mem_univ u) (mem_univ 0) hu
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hgu
    have hquad : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by dsimp [g] at hgu; linarith
    have hexp_ge : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    nlinarith [sq_nonneg u]
  · rw [abs_of_nonneg hu]
    let k1 : ℝ → ℝ := fun t ↦ 1 + (t ^ 2 / 2 + t - 1) * Real.exp t
    let k : ℝ → ℝ := fun t ↦ 1 + t + t ^ 2 / 2 * Real.exp t - Real.exp t
    have hk1_deriv : ∀ t : ℝ, HasDerivAt k1 ((t ^ 2 / 2 + 2 * t) * Real.exp t) t := fun t ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + s - 1) (t + 1) t :=
        ((((hasDerivAt_pow 2 t).div_const 2).add (hasDerivAt_id' t)).sub
          (hasDerivAt_const t (1 : ℝ))).congr_deriv (by push_cast; ring)
      have hprod := (hasDerivAt_const t (1 : ℝ)).add (hp.mul (Real.hasDerivAt_exp t))
      exact hprod.congr_deriv (by ring)
    have hk_deriv : ∀ t : ℝ, HasDerivAt k (k1 t) t := fun t ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by push_cast; ring)
      have hsum := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
        (hp.mul (Real.hasDerivAt_exp t))).sub (Real.hasDerivAt_exp t)
      exact hsum.congr_deriv (by dsimp [k1]; ring)
    have h0_mem : (0 : ℝ) ∈ Ici 0 := le_rfl
    have hk1_mono : MonotoneOn k1 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hk1_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hk1_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hk1_deriv t).deriv]
          positivity)
    have hk_mono : MonotoneOn k (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hk_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hk_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hk_deriv t).deriv]
          have h0 : k1 0 = 0 := by simp [k1]
          exact h0 ▸ hk1_mono h0_mem ht0 ht0)
    have hku : k 0 ≤ k u := hk_mono h0_mem hu hu
    have hk0 : k 0 = 0 := by simp [k]
    rw [hk0] at hku
    dsimp [k] at hku; linarith

private lemma integrable_and_integral_exp_sq_div_six_le_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : IsTailSubgaussian1D X P) :
    Integrable (fun ω ↦ Real.exp (X ω ^ 2 / 6)) P ∧
      ∫ ω, Real.exp (X ω ^ 2 / 6) ∂P ≤ 2 := by
  let g : ℝ → ℝ := fun t ↦ t / 3 * Real.exp (t ^ 2 / 6)
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2 / 6) - 1) (g t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 6) (t / 3) t :=
      ((hasDerivAt_pow 2 t).div_const 6).congr_deriv (by push_cast; ring)
    exact (hsq.exp.sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by dsimp [g]; ring)
  have hint_ftc : ∀ a : ℝ, ∫ t in (0 : ℝ)..a, g t = Real.exp (a ^ 2 / 6) - 1 := fun a ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
      (hg_cont.intervalIntegrable 0 a)]
    simp
  have hmeas_abs : AEMeasurable (fun ω ↦ |X ω|) P :=
    continuous_abs.measurable.comp_aemeasurable hX.integrable.aemeasurable
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all P fun _ ↦ abs_nonneg _)
    hmeas_abs (fun t _ ↦ hg_cont.intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        dsimp [g]; positivity)
  simp_rw [hint_ftc, sq_abs] at hlayer
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-t ^ 2 / 3)
  let f' : ℝ → ℝ := fun t ↦ 2 / 3 * t * Real.exp (-t ^ 2 / 3)
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f' t) t := fun t _ ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 3) (-2 * t / 3) t :=
      (((hasDerivAt_pow 2 t).neg).div_const 3).congr_deriv (by push_cast; ring)
    exact hsq.exp.neg.congr_deriv (by dsimp [f']; ring)
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ ↦ t ^ 2 / 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 3)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)).congr
        fun t ↦ by dsimp; congr 1; ring
    simpa only [neg_zero] using hexp0.neg
  have hf'_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f' t := fun t (ht : 0 < t) ↦ by dsimp [f']; positivity
  have hf'_int : IntegrableOn f' (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv hf'_nn hF_tendsto
  have hf'_val : ∫ t in Ioi (0 : ℝ), f' t = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hf'_nn hF_tendsto]
    simp [F]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 6) - 1) ∂P ≤ 1 := by
    rw [hlayer]
    calc ∫⁻ t in Ioi (0 : ℝ), P {ω | t < |X ω|} * ENNReal.ofReal (g t)
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f' t) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have hP_le : P {ω | t < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
            exact ENNReal.ofReal_le_ofReal
              ((hX.measureReal_abs_gt_le ht.le).trans (min_le_right _ _))
          refine (mul_le_mul_of_nonneg_right hP_le zero_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [g, f']
          calc 2 * Real.exp (-t ^ 2 / 2) * (t / 3 * Real.exp (t ^ 2 / 6))
              = 2 / 3 * t * (Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 6)) := by ring
            _ = 2 / 3 * t * Real.exp (-t ^ 2 / 3) := by
                rw [← Real.exp_add]; congr 2; ring
      _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hf'_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hf'_nn t ht),
            hf'_val, ENNReal.ofReal_one]
  have hsub_nn : ∀ ω, 0 ≤ Real.exp (X ω ^ 2 / 6) - 1 := fun ω ↦
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hmeas_sub : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / 6) - 1) P :=
    (((hX.integrable.aemeasurable.pow_const 2).div_const 6).exp.sub_const 1).aestronglyMeasurable
  have hint_sub : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / 6) - 1) P :=
    ⟨hmeas_sub, (hasFiniteIntegral_iff_ofReal (ae_of_all P hsub_nn)).mpr
      (hlint_le.trans_lt ENNReal.one_lt_top)⟩
  have hint_exp : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / 6)) P :=
    (hint_sub.add (integrable_const 1)).congr (ae_of_all P fun ω ↦ sub_add_cancel _ 1)
  refine ⟨hint_exp, ?_⟩
  have hsub_int_le : ∫ ω, (Real.exp (X ω ^ 2 / 6) - 1) ∂P ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all P hsub_nn)]
    exact hlint_le
  have hdecomp : ∫ ω, (Real.exp (X ω ^ 2 / 6) - 1) ∂P =
      (∫ ω, Real.exp (X ω ^ 2 / 6) ∂P) - 1 := by
    rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  linarith

/-- On a probability space, every tail-sense $1$-sub-Gaussian real random variable has a
$36$-sub-Gaussian moment-generating function (`mgf X P r ≤ exp (18 * r ^ 2)`). -/
theorem IsTailSubgaussian1D.hasSubgaussianMGF_thirtySix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : IsTailSubgaussian1D X P) : HasSubgaussianMGF X 36 P := by
  obtain ⟨hint_sq, hle_sq⟩ := integrable_and_integral_exp_sq_div_six_le_two hX
  have hyoung : ∀ (r x : ℝ), r * x ≤ 3 / 2 * r ^ 2 + x ^ 2 / 6 := fun r x ↦ by
    have hsq : 0 ≤ (x - 3 * r) ^ 2 / 6 := by positivity
    linarith
  have hint_exp : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * X ω)) P := fun r ↦ by
    refine (hint_sq.const_mul (Real.exp (3 / 2 * r ^ 2))).mono'
      ((hX.integrable.aemeasurable.const_mul r).exp.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (hyoung r (X ω))
  refine ⟨hint_exp, fun r ↦ ?_⟩
  rw [mgf, show ((36 : ℝ≥0) : ℝ) * r ^ 2 / 2 = 18 * r ^ 2 by push_cast; ring]
  by_cases hr : |r| ≤ 1 / 3
  · have hexp_third : Real.exp (1 / 3) ≤ 3 / 2 := by
      have hneg := Real.add_one_le_exp (-1 / 3 : ℝ)
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_nonneg (1 / 3 : ℝ))
      rw [← Real.exp_add] at hmul
      norm_num at hmul
      linarith
    have hpt : ∀ ω : Ω, Real.exp (r * X ω) ≤
        1 + r * X ω + (9 * r ^ 2) * Real.exp (X ω ^ 2 / 6) := fun ω ↦ by
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (r * X ω)
      have habs_le : |r * X ω| ≤ 1 / 3 + X ω ^ 2 / 12 := by
        have hrx : |r * X ω| ≤ 1 / 3 * |X ω| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
        have hsq : 0 ≤ (|X ω| - 2) ^ 2 / 12 := by positivity
        have habs2 : |X ω| ^ 2 = X ω ^ 2 := sq_abs (X ω)
        linarith
      have hexp_abs : Real.exp |r * X ω| ≤ 3 / 2 * Real.exp (X ω ^ 2 / 12) := by
        calc Real.exp |r * X ω|
            ≤ Real.exp (1 / 3 + X ω ^ 2 / 12) := Real.exp_le_exp.mpr habs_le
          _ = Real.exp (1 / 3) * Real.exp (X ω ^ 2 / 12) := Real.exp_add _ _
          _ ≤ 3 / 2 * Real.exp (X ω ^ 2 / 12) :=
              mul_le_mul_of_nonneg_right hexp_third (Real.exp_nonneg _)
      have hsq_le : X ω ^ 2 ≤ 12 * Real.exp (X ω ^ 2 / 12) := by
        linarith [Real.add_one_le_exp (X ω ^ 2 / 12)]
      have hterm : (r * X ω) ^ 2 / 2 * Real.exp |r * X ω| ≤
          (9 * r ^ 2) * Real.exp (X ω ^ 2 / 6) := by
        calc (r * X ω) ^ 2 / 2 * Real.exp |r * X ω|
            = r ^ 2 / 2 * (X ω ^ 2 * Real.exp |r * X ω|) := by ring
          _ ≤ r ^ 2 / 2 * ((12 * Real.exp (X ω ^ 2 / 12)) * (3 / 2 * Real.exp (X ω ^ 2 / 12))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hsq_le hexp_abs (Real.exp_nonneg _) (by positivity)) (by positivity)
          _ = (9 * r ^ 2) * (Real.exp (X ω ^ 2 / 12) * Real.exp (X ω ^ 2 / 12)) := by ring
          _ = (9 * r ^ 2) * Real.exp (X ω ^ 2 / 6) := by
              rw [← Real.exp_add]; congr 2; ring
      linarith
    have h1r_int : Integrable (fun ω ↦ 1 + r * X ω) P :=
      (integrable_const 1).add (hX.integrable.const_mul r)
    have hrhs_int : Integrable (fun ω ↦ (1 + r * X ω) + (9 * r ^ 2) * Real.exp (X ω ^ 2 / 6)) P :=
      h1r_int.add (hint_sq.const_mul (9 * r ^ 2))
    have hint_le := integral_mono (hint_exp r) hrhs_int hpt
    have hrhs_eq : ∫ ω, ((1 + r * X ω) + (9 * r ^ 2) * Real.exp (X ω ^ 2 / 6)) ∂P =
        1 + (9 * r ^ 2) * ∫ ω, Real.exp (X ω ^ 2 / 6) ∂P := by
      rw [integral_add h1r_int (hint_sq.const_mul (9 * r ^ 2)),
        integral_add (integrable_const 1) (hX.integrable.const_mul r),
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul, hX.integral_eq_zero, mul_zero, add_zero, integral_const_mul]
    rw [hrhs_eq] at hint_le
    have h18 : ∫ ω, Real.exp (r * X ω) ∂P ≤ 1 + 18 * r ^ 2 :=
      hint_le.trans (by nlinarith [hle_sq, sq_nonneg r])
    exact h18.trans (by linarith [Real.add_one_le_exp (18 * r ^ 2)])
  · push Not at hr
    have hr2 : 1 / 9 ≤ r ^ 2 := by
      have h1 : (1 / 3 : ℝ) ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ (by positivity) hr.le 2
      rw [sq_abs] at h1; linarith
    have hpt : ∀ ω : Ω, Real.exp (r * X ω) ≤
        Real.exp (3 / 2 * r ^ 2) * Real.exp (X ω ^ 2 / 6) := fun ω ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hyoung r (X ω))
    have hint_le := integral_mono (hint_exp r) (hint_sq.const_mul (Real.exp (3 / 2 * r ^ 2))) hpt
    rw [integral_const_mul] at hint_le
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc ∫ ω, Real.exp (r * X ω) ∂P
        ≤ Real.exp (3 / 2 * r ^ 2) * 2 :=
          hint_le.trans (mul_le_mul_of_nonneg_left hle_sq (Real.exp_nonneg _))
      _ ≤ Real.exp (3 / 2 * r ^ 2) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h2_le_exp1 (Real.exp_nonneg _)
      _ = Real.exp (3 / 2 * r ^ 2 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (18 * r ^ 2) := Real.exp_le_exp.mpr (by linarith)

/-- Explicit universal tail-to-MGF sub-Gaussian conversion in dimension `1`: if `X` is
$1$-sub-Gaussian in the tail sense on a probability space `(Ω, P)`, then `ω ↦ (1 / 6) * X ω` is
$1$-sub-Gaussian in the MGF sense. -/
theorem IsTailSubgaussian1D.hasSubgaussianMGF_one_div_six_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : IsTailSubgaussian1D X P) :
    HasSubgaussianMGF (fun ω ↦ (1 / 6 : ℝ) * X ω) 1 P := by
  convert hX.hasSubgaussianMGF_thirtySix.const_mul (1 / 6 : ℝ) using 1
  apply Subtype.ext
  change (1 : ℝ) = (1 / 6 : ℝ) ^ 2 * 36
  norm_num

/-- Explicit universal tail-to-MGF sub-Gaussian conversion on any real Hilbert space `E`: if `X` is
$1$-sub-Gaussian in the tail sense on a probability space `(Ω, P)`, then `ω ↦ (1 / 6 : ℝ) • X ω` is
$1$-sub-Gaussian in the MGF sense. -/
theorem IsTailSubgaussianVec.isSubgaussianVec_one_div_six_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → E} (hX : IsTailSubgaussianVec X P) :
    IsSubgaussianVec (fun ω ↦ (1 / 6 : ℝ) • X ω) 1 P := by
  rw [isSubgaussianVec_one_iff_forall_mem_sphere]
  intro v hv
  have h1d := (hX.isTailSubgaussian1D_inner hv).hasSubgaussianMGF_one_div_six_mul
  exact h1d.congr (ae_of_all P fun ω ↦ (real_inner_smul_right v (X ω) (1 / 6 : ℝ)).symm)

/-- Universal-constant equivalence between scalar tail-sense and MGF-sense $1$-sub-Gaussianity
across all probability spaces. -/
theorem exists_pos_universal_constants_tail_mgf_1D.{u} :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
        (IsTailSubgaussian1D X P → HasSubgaussianMGF (fun ω ↦ c₁ * X ω) 1 P) ∧
          (HasSubgaussianMGF X 1 P → IsTailSubgaussian1D (fun ω ↦ c₂ * X ω) P) := by
  refine ⟨1 / 6, by positivity, 1, zero_lt_one, fun P _ X ↦
    ⟨fun h ↦ h.hasSubgaussianMGF_one_div_six_mul, fun h ↦ ?_⟩⟩
  simpa only [one_mul] using HasSubgaussianMGF.isTailSubgaussian1D h

/-- Universal-constant equivalence between tail-sense and MGF-sense $1$-sub-Gaussian random vectors
in `EuclideanSpace ℝ (Fin d)`, uniformly across all dimensions `d : ℕ` and probability spaces. -/
theorem exists_pos_universal_constants_tail_mgf_euclideanSpace.{u} :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (d : ℕ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin d)),
        (IsTailSubgaussianVec X P → IsSubgaussianVec (fun ω ↦ c₁ • X ω) 1 P) ∧
          (IsSubgaussianVec X 1 P → IsTailSubgaussianVec (fun ω ↦ c₂ • X ω) P) := by
  refine ⟨1 / 6, by positivity, 1, zero_lt_one, fun d Ω _ P _ X ↦
    ⟨fun h ↦ h.isSubgaussianVec_one_div_six_smul, fun h ↦ ?_⟩⟩
  simpa only [one_smul] using IsSubgaussianVec.isTailSubgaussianVec h

/-- Set of `c > 0` such that every tail-sense $1$-sub-Gaussian Borel probability measure `μ` on `ℝ`
satisfies `IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x))`. -/
def tailSubgaussianComparisonSet1D : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → IsTailSubgaussian1D id μ →
    IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x))}

lemma tailSubgaussianComparisonSet1D_def :
    tailSubgaussianComparisonSet1D =
      {c : ℝ | 0 < c ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → IsTailSubgaussian1D id μ →
        IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x))} := by rfl

@[simp, grind =]
lemma mem_tailSubgaussianComparisonSet1D_iff {c : ℝ} :
    c ∈ tailSubgaussianComparisonSet1D ↔
      0 < c ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → IsTailSubgaussian1D id μ →
        IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ c * x)) := by rfl

/-- Sharp one-dimensional tail-sense sub-Gaussian convex-order comparison constant
`ctail = sInf tailSubgaussianComparisonSet1D`. -/
noncomputable def ctail : ℝ := sInf tailSubgaussianComparisonSet1D

lemma ctail_def : ctail = sInf tailSubgaussianComparisonSet1D := by rfl

/-- `tailSubgaussianComparisonSet1D` is bounded below by `0`. -/
theorem bddBelow_tailSubgaussianComparisonSet1D : BddBelow tailSubgaussianComparisonSet1D :=
  ⟨0, fun _ hc ↦ hc.1.le⟩

/-- Every tail-sense comparison constant is also an MGF-sense comparison constant. -/
theorem tailSubgaussianComparisonSet1D_subset :
    tailSubgaussianComparisonSet1D ⊆ subgaussianComparisonSet1D :=
  fun _ hc ↦ mem_subgaussianComparisonSet1D_iff.mpr
    ⟨hc.1, fun μ hprob hμ ↦ hc.2 μ hprob (HasSubgaussianMGF.isTailSubgaussian1D hμ)⟩

/-- The constant `6 * √(π / 2)` belongs to `tailSubgaussianComparisonSet1D`. -/
theorem six_mul_sqrt_pi_div_two_mem_tailSubgaussianComparisonSet1D :
    6 * √(Real.pi / 2) ∈ tailSubgaussianComparisonSet1D := by
  set b : ℝ := √(Real.pi / 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos Real.pi_pos zero_lt_two)
  rw [mem_tailSubgaussianComparisonSet1D_iff]
  refine ⟨by positivity, fun μ hμ_prob hμ_tail ↦ ?_⟩
  let s : ℝ →L[ℝ] ℝ := (1 / 6 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let t : ℝ →L[ℝ] ℝ := (6 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hs_eq : (s : ℝ → ℝ) = fun x ↦ (1 / 6 : ℝ) * x := funext fun x ↦ by simp [s]
  have ht_eq : (t : ℝ → ℝ) = fun x ↦ (6 : ℝ) * x := funext fun x ↦ by simp [t]
  have hμs_prob : IsProbabilityMeasure (μ.map s) :=
    (Measure.isProbabilityMeasure_map_iff s.measurable.aemeasurable).mpr hμ_prob
  have hμs_sub : HasSubgaussianMGF id 1 (μ.map s) :=
    (HasSubgaussianMGF.id_map_iff s.measurable.aemeasurable).mpr
      (hs_eq.symm ▸ hμ_tail.hasSubgaussianMGF_one_div_six_mul)
  have hcx := isConvexOrderLe_of_linearMap t
    (isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal hμs_sub)
  have hleft : (μ.map s).map t = μ := by
    rw [Measure.map_map t.measurable s.measurable]
    have hts : (t : ℝ → ℝ) ∘ s = id := funext fun x ↦ by simp [hs_eq, ht_eq]
    rw [hts, Measure.map_id]
  have hright : ((gaussianReal 0 1).map (fun x ↦ b * x)).map t =
      (gaussianReal 0 1).map (fun x ↦ 6 * b * x) := by
    rw [Measure.map_map t.measurable (measurable_const_mul b)]
    congr 1; funext x; simp [ht_eq]; ring
  rwa [hleft, hright] at hcx

/-- `tailSubgaussianComparisonSet1D` is nonempty. -/
theorem tailSubgaussianComparisonSet1D_nonempty : tailSubgaussianComparisonSet1D.Nonempty :=
  ⟨6 * √(Real.pi / 2), six_mul_sqrt_pi_div_two_mem_tailSubgaussianComparisonSet1D⟩

/-- Comparison inequality `cmgf ≤ ctail` between the MGF-sense and tail-sense optimal constants. -/
theorem cmgf_le_ctail : cmgf ≤ ctail := by
  rw [cmgf_def, ctail_def]
  exact csInf_le_csInf bddBelow_subgaussianComparisonSet1D tailSubgaussianComparisonSet1D_nonempty
    tailSubgaussianComparisonSet1D_subset

/-- Explicit upper bound `ctail ≤ 6 * √(π / 2)` on the tail-sense comparison constant. -/
theorem ctail_le_six_mul_sqrt_pi_div_two : ctail ≤ 6 * √(Real.pi / 2) := by
  rw [ctail_def]
  exact csInf_le bddBelow_tailSubgaussianComparisonSet1D
    six_mul_sqrt_pi_div_two_mem_tailSubgaussianComparisonSet1D

end TailSenseSubgaussianity

end Papers.arxiv_2604_26819
