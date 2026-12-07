module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20399.HaarQuadratic
public import Papers.arxiv_2601_20399.SubgaussianMinibatch

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure

/-!
# High-Probability Convergence of RS-SGD (`lem:martingale-cher`, `thm:main_highprob`)

Formalization of the sequential Chernoff supermartingale bound on directional Haar projection
events (`lem:martingale-cher`), the two-parameter high-probability convergence theorem for
Randomized Subspace SGD (`app:thm:main_highprob`), and the main high-probability convergence
guarantee (`thm:main_highprob`) from `arXiv:2601.20399v2` under standard Lean axioms.

## Main declarations

- `csInf_image_Iio_eq_inf'_range`: equivalence between `sInf (f '' Set.Iio T)` and the finite
  minimum `(Finset.range T).inf' hT_ne f`.
- `lem_martingale_cher` (`lem:martingale-cher`): sequential Chernoff tail bound for the number of
  steps with `‖P_kᵀ ∇F(x_k)‖² ≥ (1 / 2) ‖∇F(x_k)‖²`.
- `app_thm_main_highprob` (`app:thm:main_highprob`): generalized high-probability convergence rate
  for RS-SGD with two failure tolerances `δ` and `δ'`.
- `thm_main_highprob` (`thm:main_highprob`): main high-probability convergence guarantee for
  RS-SGD under sub-Gaussian gradient noise.

## Source correspondence

- `arxiv.tex:450-556` (`thm:main_highprob`)
- `arxiv.tex:1415-1549` (`lem:martingale-cher`)
- `arxiv.tex:1553-1854` (`app:thm:main_highprob`)

## Implementation notes

- `lem_martingale_cher` omits objective lower-boundedness, unbiasedness, and sub-Gaussianity
  hypotheses stated in `lem:martingale-cher`, since the directional Haar Chernoff bound uses the
  objective only via measurability of `gradF` (`hsmooth.continuous_grad.measurable`).
- `app_thm_main_highprob` and `thm_main_highprob` omit unused positivity hypotheses on `(B q : ℝ)`
  because `1 ≤ minibatchSize B q T` holds unconditionally (`one_le_minibatchSize`), and
  `app_thm_main_highprob` omits `δ < 1` since `1 - δ - δ'` requires only `0 < δ`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_20399

/-! ### 1. Finite Minimum and Analytic Helpers -/

/-- For a nonempty range `Finset.range T`, `sInf (f '' Set.Iio T)` coincides with the finite
minimum `(Finset.range T).inf' hT_ne f`. -/
theorem csInf_image_Iio_eq_inf'_range {T : ℕ} (hT_ne : (Finset.range T).Nonempty) (f : ℕ → ℝ) :
    sInf (f '' Set.Iio T) = (Finset.range T).inf' hT_ne f := by
  rw [← Finset.coe_range, ← Finset.inf'_eq_csInf_image]

private lemma csInf_image_Iio_le {T k : ℕ} (hk : k < T) (f : ℕ → ℝ) :
    sInf (f '' Set.Iio T) ≤ f k := by
  have hmem : k ∈ Finset.range T := Finset.mem_range.mpr hk
  rw [csInf_image_Iio_eq_inf'_range ⟨k, hmem⟩ f]; exact Finset.inf'_le f hmem

private lemma zero_le_csInf_image_Iio {T : ℕ} (hT : 1 ≤ T) {f : ℕ → ℝ} (hf : ∀ k < T, 0 ≤ f k) :
    0 ≤ sInf (f '' Set.Iio T) := by
  have hmem : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
  rw [csInf_image_Iio_eq_inf'_range ⟨0, hmem⟩ f]
  exact Finset.le_inf' _ _ fun k hk ↦ hf k (Finset.mem_range.mp hk)

private lemma measurable_rsSGDPhi {r : ℕ} : Measurable (rsSGDPhi (r := r)) := by
  rw [show (rsSGDPhi (r := r)) = fun _ ↦ (1 : ℝ) from funext rsSGDPhi_apply]
  exact measurable_const

private lemma measurable_matrix_toEuclideanLin_sgd {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M)
    {v : α → EuclideanSpace ℝ (Fin n)} (hv : Measurable v) :
    Measurable (fun a ↦ (M a).toEuclideanLin (v a)) := by
  have hfun : (fun a ↦ (M a).toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, M a i j * v a j) := by
    ext a i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hv))

private lemma measurable_matrix_transpose_sgd {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) : Measurable (fun a ↦ (M a)ᵀ) :=
  (continuous_id.matrix_transpose :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ ↦ Aᵀ).measurable.comp hM

private lemma toEuclideanLin_transpose_inner_eq_sgd {d r : ℕ}
    (P : Matrix (Fin d) (Fin r) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, P.toEuclideanLin (Pᵀ.toEuclideanLin y)⟫_ℝ =
      ⟪Pᵀ.toEuclideanLin x, Pᵀ.toEuclideanLin y⟫_ℝ := by
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Standard Chernoff inequality `s ^ 2 / 2 ≤ s + (1 - s) * log (1 - s)` for `s ∈ [0, 1)`. -/
private lemma half_sq_le_add_one_sub_mul_log {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s ^ 2 / 2 ≤ s + (1 - s) * Real.log (1 - s) := by
  let g : ℝ → ℝ := fun t ↦ t + (1 - t) * Real.log (1 - t) - t ^ 2 / 2
  have hg_deriv : ∀ t ∈ Set.Icc 0 s, HasDerivAt g (-Real.log (1 - t) - t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hd5 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have hd := ((hasDerivAt_id t).add (hd2.mul (hd2.log h1t.ne'))).sub hd5
    have hval : 1 + ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) -
        2 * t ^ (2 - 1) / 2 = -Real.log (1 - t) - t := by field_simp [h1t.ne']; ring
    rwa [hval] at hd
  have hmono : MonotoneOn g (Set.Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [(interior_subset ht).2]
    linarith [Real.log_le_sub_one_of_pos h1t]
  have hg0 : g 0 ≤ g s := hmono (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0) hs0
  have hg0_eq : g 0 = 0 := by simp [g]
  rw [hg0_eq] at hg0; dsimp only [g] at hg0; linarith

/-! ### 2. Sequential Chernoff Bound on Directional Haar Projections (`lem:martingale-cher`) -/

private def projEventSet {d r : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Set (Matrix (Fin d) (Fin r) ℝ) :=
  {Pk | (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖Pkᵀ.toEuclideanLin v‖ ^ 2}

private lemma measurableSet_projEventSet {d r : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (projEventSet (r := r) v) :=
  measurableSet_le measurable_const
    ((measurable_matrix_toEuclideanLin_sgd (measurable_matrix_transpose_sgd measurable_id)
      measurable_const).norm.pow_const 2)

private def projEventInd {d r : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Pk : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (projEventSet v).indicator (1 : Matrix (Fin d) (Fin r) ℝ → ℝ) Pk

private lemma measurable_projEventInd_comp {d r : ℕ} {α : Type*} [MeasurableSpace α]
    {v : α → EuclideanSpace ℝ (Fin d)} (hv : Measurable v)
    {P : α → Matrix (Fin d) (Fin r) ℝ} (hP : Measurable P) :
    Measurable (fun a ↦ projEventInd (v a) (P a)) := by
  have hmeas : MeasurableSet
      {a : α | (1 / 2 : ℝ) * ‖v a‖ ^ 2 ≤ ‖(P a)ᵀ.toEuclideanLin (v a)‖ ^ 2} :=
    measurableSet_le (measurable_const.mul (hv.norm.pow_const 2))
      ((measurable_matrix_toEuclideanLin_sgd (measurable_matrix_transpose_sgd hP)
        hv).norm.pow_const 2)
  have heq : (fun a ↦ projEventInd (v a) (P a)) =
      {a : α | (1 / 2 : ℝ) * ‖v a‖ ^ 2 ≤ ‖(P a)ᵀ.toEuclideanLin (v a)‖ ^ 2}.indicator
        (1 : α → ℝ) := by
    ext a; change (projEventSet (v a)).indicator 1 (P a) = _
    by_cases h : (1 / 2 : ℝ) * ‖v a‖ ^ 2 ≤ ‖(P a)ᵀ.toEuclideanLin (v a)‖ ^ 2
    · have hm : P a ∈ projEventSet (v a) := h
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem h, Pi.one_apply, Pi.one_apply]
    · have hm : P a ∉ projEventSet (v a) := h
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h]
  rw [heq]; exact measurable_one.indicator hmeas

private lemma haar_chernoff_step_mgf {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable
        (fun Pk ↦ Real.exp (Real.log (1 - s) * projEventInd v Pk + s * muConst d r))
        (haarSubspaceMeasure d r hr) ∧
      ∫ Pk, Real.exp (Real.log (1 - s) * projEventInd v Pk + s * muConst d r)
        ∂(haarSubspaceMeasure d r hr) ≤ 1 := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  let gP : Matrix (Fin d) (Fin r) ℝ → ℝ :=
    fun Pk ↦ Real.exp (s * muConst d r) * (1 - s * projEventInd v Pk)
  have hpt (Pk : Matrix (Fin d) (Fin r) ℝ) :
      Real.exp (Real.log (1 - s) * projEventInd v Pk + s * muConst d r) = gP Pk := by
    dsimp only [gP, projEventInd]
    by_cases hmem : Pk ∈ projEventSet v
    · rw [Set.indicator_of_mem hmem, Pi.one_apply,
        show Real.log (1 - s) * 1 + s * muConst d r =
          s * muConst d r + Real.log (1 - s) by ring,
        Real.exp_add, Real.exp_log h1s_pos]; ring
    · rw [Set.indicator_of_notMem hmem,
        show Real.log (1 - s) * 0 + s * muConst d r = s * muConst d r by ring]; ring
  have hind_int : Integrable (projEventInd v) (haarSubspaceMeasure d r hr) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_projEventSet v)
  have hgP_int : Integrable gP (haarSubspaceMeasure d r hr) :=
    ((integrable_const (1 : ℝ)).sub (hind_int.const_mul s)).const_mul (Real.exp (s * muConst d r))
  simp_rw [hpt]; refine ⟨hgP_int, ?_⟩
  have hgP_val : ∫ Pk, gP Pk ∂(haarSubspaceMeasure d r hr) =
      Real.exp (s * muConst d r) *
        (1 - s * (haarSubspaceMeasure d r hr).real (projEventSet v)) := by
    dsimp only [gP]
    rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) (hind_int.const_mul s),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      show projEventInd v = (projEventSet v).indicator 1 from rfl,
      integral_indicator_one (measurableSet_projEventSet v)]
  rw [hgP_val]
  have hpk_ge : muConst d r ≤ (haarSubspaceMeasure d r hr).real (projEventSet v) :=
    haarSubspaceMeasure_real_half_norm_sq_ge hr1 hr v
  have h1_le : 1 - s * (haarSubspaceMeasure d r hr).real (projEventSet v) ≤
      Real.exp (-(s * muConst d r)) :=
    (by nlinarith : 1 - s * (haarSubspaceMeasure d r hr).real (projEventSet v) ≤
      -(s * muConst d r) + 1).trans (Real.add_one_le_exp _)
  calc Real.exp (s * muConst d r) * (1 - s * (haarSubspaceMeasure d r hr).real (projEventSet v))
      ≤ Real.exp (s * muConst d r) * Real.exp (-(s * muConst d r)) :=
        mul_le_mul_of_nonneg_left h1_le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma measurable_chernoff_step {d r BBar : ℕ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradF_meas : Measurable gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ) {Ξ : Type*} [MeasurableSpace Ξ]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgradf_meas : Measurable (Function.uncurry gradf)) (s : ℝ) (k : ℕ) :
    Measurable (Function.uncurry
      (fun (h : Fin k → Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ))
          (z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) ↦
        Real.log (1 - s) * projEventInd (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf k h)) z.1 +
          s * muConst d r)) := by
  let α := Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)
  have hv : Measurable (fun p : (Fin k → α) × α ↦
      gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf k p.1)) :=
    hgradF_meas.comp
      ((measurable_rsIterPrefix x0 etaBar measurable_rsSGDPhi hgradf_meas k).comp measurable_fst)
  have hind_p : Measurable (fun p : (Fin k → α) × α ↦
      projEventInd (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf k p.1)) p.2.1) :=
    measurable_projEventInd_comp hv (measurable_fst.comp measurable_snd)
  exact (measurable_const.mul hind_p).add measurable_const

private lemma mgf_chernoff_step {d r BBar : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let ν0 : Measure (Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)) :=
      (haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)
    Integrable
        (fun z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ) ↦
          Real.exp (Real.log (1 - s) * projEventInd v z.1 + s * muConst d r)) ν0 ∧
      ∫ z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ),
        Real.exp (Real.log (1 - s) * projEventInd v z.1 + s * muConst d r) ∂ν0 ≤ 1 := by
  intro ν0
  let μP : Measure (Matrix (Fin d) (Fin r) ℝ) := haarSubspaceMeasure d r hr
  let μB : Measure (Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ↦ D
  let fP : Matrix (Fin d) (Fin r) ℝ → ℝ :=
    fun Pk ↦ Real.exp (Real.log (1 - s) * projEventInd v Pk + s * muConst d r)
  obtain ⟨hf_int, hf_le⟩ : Integrable fP μP ∧ ∫ Pk, fP Pk ∂μP ≤ 1 :=
    haar_chernoff_step_mgf hr1 hr v hs0 hs1
  have hvp_meas : Measurable (projEventInd (r := r) v) :=
    measurable_one.indicator (measurableSet_projEventSet v)
  have hfP_meas : Measurable fP := ((measurable_const.mul hvp_meas).add measurable_const).exp
  have hmp := measurePreserving_fst (μ := μP) (ν := μB)
  have hint_ν0 : Integrable (fP ∘ Prod.fst) ν0 := hmp.integrable_comp_of_integrable hf_int
  refine ⟨hint_ν0, ?_⟩
  have h1 : ∫ Pk, fP Pk ∂(ν0.map Prod.fst) =
      ∫ z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ), fP z.1 ∂ν0 :=
    integral_map measurable_fst.aemeasurable hfP_meas.aestronglyMeasurable
  have h2 : ν0.map Prod.fst = μP := hmp.map_eq
  have hint_fst : ∫ z : Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ), fP z.1 ∂ν0 =
      ∫ Pk, fP Pk ∂μP := by rw [← h1, h2]
  exact hint_fst.trans_le hf_le

/-- **Lemma `lem:martingale-cher`**: along the RS-SGD trajectory, the number of steps `j < T`
satisfying `(1 / 2) * ‖gradF (x j ω)‖ ^ 2 ≤ ‖(Pseq j ω)ᵀ gradF (x j ω)‖ ^ 2` is at most
`(1 - s) * muConst d r * T` with probability at most `exp (-(s ^ 2 / 2) * muConst d r * T)` for
all `s ∈ (0, 1)`. -/
theorem lem_martingale_cher {d r BBar : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ) (T : ℕ)
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ} {xiSeq : ℕ → Fin BBar → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    P.real {ω |
      ∑ j ∈ Finset.range T,
        {ω' | (1 / 2 : ℝ) * ‖gradF (x j ω')‖ ^ 2 ≤
          ‖(Pseq j ω')ᵀ.toEuclideanLin (gradF (x j ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω ≤
        (1 - s) * muConst d r * (T : ℝ)} ≤
      Real.exp (-(s ^ 2 / 2) * muConst d r * (T : ℝ)) := by
  intro x
  let α := Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)
  let Z : ℕ → Ω → α := fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)
  let ν0 : Measure α := (haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)
  let X : ∀ k : ℕ, (Fin k → α) → α → ℝ := fun k h z ↦
    Real.log (1 - s) * projEventInd (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf k h)) z.1 +
      s * muConst d r
  have hlog_neg : Real.log (1 - s) < 0 := Real.log_neg (sub_pos.mpr hs1) (by linarith)
  have hμ_nn : 0 ≤ muConst d r :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1 / 12) (one_twelfth_le_muConst hr1 hr)
  have hrate := half_sq_le_add_one_sub_mul_log hs0.le hs1
  let c : ℝ := (s ^ 2 / 2) * muConst d r * (T : ℝ)
  have hsub : {ω |
      ∑ j ∈ Finset.range T,
        {ω' | (1 / 2 : ℝ) * ‖gradF (x j ω')‖ ^ 2 ≤
          ‖(Pseq j ω')ᵀ.toEuclideanLin (gradF (x j ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω ≤
        (1 - s) * muConst d r * (T : ℝ)} ⊆
      {ω | c ≤ ∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hind_eq (j : ℕ) :
        {ω' | (1 / 2 : ℝ) * ‖gradF (x j ω')‖ ^ 2 ≤
          ‖(Pseq j ω')ᵀ.toEuclideanLin (gradF (x j ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω =
          projEventInd
            (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf j (prefixTuple Z j ω))) (Z j ω).1 := by
      have hxj := rsIterPrefix_prefixTuple_eq x0 etaBar rsSGDPhi gradf Pseq xiSeq j ω
      change _ = (projEventSet (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf j
        (prefixTuple Z j ω)))).indicator 1 (Pseq j ω)
      rw [hxj]
      by_cases h : (1 / 2 : ℝ) * ‖gradF (x j ω)‖ ^ 2 ≤
          ‖(Pseq j ω)ᵀ.toEuclideanLin (gradF (x j ω))‖ ^ 2
      · have hm : Pseq j ω ∈ projEventSet (gradF (x j ω)) := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hm, Pi.one_apply, Pi.one_apply]
      · have hm : Pseq j ω ∉ projEventSet (gradF (x j ω)) := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hm]
    simp_rw [hind_eq] at hω
    let S_ind : ℝ := ∑ j ∈ Finset.range T,
      projEventInd (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf j (prefixTuple Z j ω))) (Z j ω).1
    have hX_sum : (∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)) =
        Real.log (1 - s) * S_ind + (T : ℝ) * (s * muConst d r) := by
      dsimp only [X, S_ind]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hX_sum]
    calc c = (s ^ 2 / 2) * (muConst d r * (T : ℝ)) := by dsimp only [c]; ring
      _ ≤ (s + (1 - s) * Real.log (1 - s)) * (muConst d r * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hrate (mul_nonneg hμ_nn (Nat.cast_nonneg T))
      _ = Real.log (1 - s) * ((1 - s) * muConst d r * (T : ℝ)) + (T : ℝ) * (s * muConst d r) := by
          ring
      _ ≤ Real.log (1 - s) * S_ind + (T : ℝ) * (s * muConst d r) := by nlinarith
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (hP_meas k).prodMk (measurable_pi_iff.mpr fun j ↦ hxi_meas k j)
  have hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) ν0 P :=
    hasLaw_step_haar_minibatch hr hP_meas hxi_meas hP_law hxi_law hPxi_indep hxi_indep
  have hmgf_tail := measureReal_sum_ge_le_exp_neg_of_step_mgf (ν := fun _ ↦ ν0) hZ_meas
    hstep_indep hZ_law T X
    (fun k _ ↦ measurable_chernoff_step hsmooth.continuous_grad.measurable x0 etaBar
      hgradf_meas s k)
    (fun k _ h ↦ mgf_chernoff_step hr1 hr (gradF (rsIterPrefix x0 etaBar rsSGDPhi gradf k h))
      hs0 hs1) c
  calc P.real {ω |
        ∑ j ∈ Finset.range T,
          {ω' | (1 / 2 : ℝ) * ‖gradF (x j ω')‖ ^ 2 ≤
            ‖(Pseq j ω')ᵀ.toEuclideanLin (gradF (x j ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω ≤
          (1 - s) * muConst d r * (T : ℝ)}
      ≤ P.real {ω | c ≤ ∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)} :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (-c) := hmgf_tail
    _ = Real.exp (-(s ^ 2 / 2) * muConst d r * (T : ℝ)) := by congr 1; dsimp only [c]; ring

/-! ### 3. Step Descent and High-Probability RS-SGD Convergence (`thm:main_highprob`) -/

/-- Deterministic one-step RS-SGD descent bound (`eq:key-descent`): when `Pkᵀ * Pk = (d / r) • 1`
and `etaBar = r / (L * d)`, `(etaBar / 2) * ‖Pkᵀ gradF xk‖ ^ 2 + F xNext - F xk` is bounded by
`(etaBar / 2) * (d / r) * ‖gBar - gradF xk‖ ^ 2`. -/
private lemma step_descent_rsSGD {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {Pk : Matrix (Fin d) (Fin r) ℝ}
    (hPk : Pkᵀ * Pk = ((d : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (xk gBar : EuclideanSpace ℝ (Fin d)) :
    let etaBar : ℝ := (r : ℝ) / (L * (d : ℝ))
    let xNext : EuclideanSpace ℝ (Fin d) :=
      xk - etaBar • Pk.toEuclideanLin (Pkᵀ.toEuclideanLin gBar)
    (etaBar / 2) * ‖Pkᵀ.toEuclideanLin (gradF xk)‖ ^ 2 + F xNext - F xk ≤
      (etaBar / 2) * ((d : ℝ) / (r : ℝ)) * ‖gBar - gradF xk‖ ^ 2 := by
  intro etaBar xNext
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hr1.trans hr)
  have heta_pos : 0 < etaBar := by dsimp only [etaBar]; positivity
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq xk xNext
  have hdiff : xNext - xk = -(etaBar • Pk.toEuclideanLin (Pkᵀ.toEuclideanLin gBar)) := by
    dsimp only [xNext]; abel
  have hinner : ⟪gradF xk, xNext - xk⟫_ℝ =
      -etaBar * ⟪Pkᵀ.toEuclideanLin (gradF xk), Pkᵀ.toEuclideanLin gBar⟫_ℝ := by
    rw [hdiff, inner_neg_right, inner_smul_right, toEuclideanLin_transpose_inner_eq_sgd]; ring
  have hnorm_step : ‖xNext - xk‖ ^ 2 =
      etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) * ‖Pkᵀ.toEuclideanLin gBar‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg heta_pos.le,
      norm_toEuclideanLin_eq_of_transpose_mul_self hPk, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / (r : ℝ))]; ring
  have hcoeff : L / 2 * (etaBar ^ 2 * ((d : ℝ) / (r : ℝ))) = etaBar / 2 := by
    dsimp only [etaBar]; field_simp [hL.ne', hd_pos.ne', hr_pos.ne']
  let u : EuclideanSpace ℝ (Fin r) := Pkᵀ.toEuclideanLin (gradF xk)
  let nk : EuclideanSpace ℝ (Fin d) := gBar - gradF xk
  let v : EuclideanSpace ℝ (Fin r) := Pkᵀ.toEuclideanLin nk
  have hgBar_proj : Pkᵀ.toEuclideanLin gBar = u + v := by
    dsimp only [u, v, nk]; rw [← map_add, add_sub_cancel]
  have halg : -etaBar * ⟪u, u + v⟫_ℝ + (etaBar / 2) * ‖u + v‖ ^ 2 =
      -(etaBar / 2) * ‖u‖ ^ 2 + (etaBar / 2) * ‖v‖ ^ 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]; ring
  have hkey : (etaBar / 2) * ‖u‖ ^ 2 + F xNext - F xk ≤ (etaBar / 2) * ‖v‖ ^ 2 := by
    have h1 : F xNext ≤ F xk + (-etaBar * ⟪u, u + v⟫_ℝ) + (etaBar / 2) * ‖u + v‖ ^ 2 := by
      calc F xNext ≤ F xk + ⟪gradF xk, xNext - xk⟫_ℝ + L / 2 * ‖xNext - xk‖ ^ 2 := hquad
        _ = F xk + (-etaBar * ⟪u, u + v⟫_ℝ) + (etaBar / 2) * ‖u + v‖ ^ 2 := by
            rw [hinner, hnorm_step, hgBar_proj]; dsimp only [u]
            linear_combination (‖u + v‖ ^ 2) * hcoeff
    linarith [halg]
  have hv_le : ‖v‖ ^ 2 ≤ ((d : ℝ) / (r : ℝ)) * ‖nk‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg v)
      (norm_transpose_toEuclideanLin_le_of_transpose_mul_self hPk nk) 2
    rwa [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / (r : ℝ))] at hsq
  calc (etaBar / 2) * ‖u‖ ^ 2 + F xNext - F xk ≤ (etaBar / 2) * ‖v‖ ^ 2 := hkey
    _ ≤ (etaBar / 2) * (((d : ℝ) / (r : ℝ)) * ‖nk‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)
    _ = (etaBar / 2) * ((d : ℝ) / (r : ℝ)) * ‖nk‖ ^ 2 := by ring

/-- Exponential supermartingale bound on the cumulative projected gradient norm
(`eq:sum-proj-grad`). -/
private lemma exists_bad_event_sum_proj_grad {d r BBar : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    (hBBar : 1 ≤ BBar) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D) (hsub : HasSubgaussianGrad gradf gradF σ D)
    (x0 : EuclideanSpace ℝ (Fin d)) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ} {xiSeq : ℕ → Fin BBar → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let etaBar : ℝ := (r : ℝ) / (L * (d : ℝ))
    let sigmaBar : ℝ := alphaConst * σ / Real.sqrt (BBar : ℝ)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    ∃ bad₁ : Set Ω, MeasurableSet bad₁ ∧ P.real bad₁ ≤ δ ∧
      ∀ ω ∈ bad₁ᶜ,
        ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 ≤
          2 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 +
            ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) +
            ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * Real.log (1 / δ) := by
  intro etaBar sigmaBar x
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hr1.trans hr)
  have hBBar_pos : (0 : ℝ) < (BBar : ℝ) := Nat.cast_pos.mpr hBBar
  have hsigmaBar_pos : 0 < sigmaBar :=
    div_pos (mul_pos alphaConst_pos hsub.pos) (Real.sqrt_pos.mpr hBBar_pos)
  have heta_pos : 0 < etaBar := by dsimp only [etaBar]; positivity
  let w : ℝ := 2 * (r : ℝ) / (sigmaBar ^ 2 * etaBar * (d : ℝ))
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  let α := Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)
  let Z : ℕ → Ω → α := fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)
  let μP : Measure (Matrix (Fin d) (Fin r) ℝ) := haarSubspaceMeasure d r hr
  let μB : Measure (Fin BBar → Ξ) := Measure.pi fun _ : Fin BBar ↦ D
  let ν0 : Measure α := μP.prod μB
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    (hP_meas k).prodMk (measurable_pi_iff.mpr fun j ↦ hxi_meas k j)
  have hZ_law : ∀ k, ProbabilityTheory.HasLaw (Z k) ν0 P :=
    hasLaw_step_haar_minibatch hr hP_meas hxi_meas hP_law hxi_law hPxi_indep hxi_indep
  let gBarFn : EuclideanSpace ℝ (Fin d) → (Fin BBar → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun xk batch ↦ ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf xk (batch j)
  let stepNext : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ → (Fin BBar → Ξ) →
      EuclideanSpace ℝ (Fin d) :=
    fun xk Pk batch ↦ xk - etaBar • Pk.toEuclideanLin (Pkᵀ.toEuclideanLin (gBarFn xk batch))
  let xkPref : ∀ k : ℕ, (Fin k → α) → EuclideanSpace ℝ (Fin d) :=
    fun k h ↦ rsIterPrefix x0 etaBar rsSGDPhi gradf k h
  let Cstep : ∀ k : ℕ, (Fin k → α) → α → ℝ := fun k h z ↦
    (etaBar / 2) * ‖z.1ᵀ.toEuclideanLin (gradF (xkPref k h))‖ ^ 2 +
      F (stepNext (xkPref k h) z.1 z.2) - F (xkPref k h)
  let X : ∀ k : ℕ, (Fin k → α) → α → ℝ := fun k h z ↦ w * Cstep k h z - (d : ℝ) * Real.log 5 - 1
  have hF_meas : Measurable F := hsmooth.continuous.measurable
  have hgradF_meas : Measurable gradF := hsmooth.continuous_grad.measurable
  have hX_meas : ∀ k < T, Measurable (Function.uncurry (X k)) := fun k _ ↦ by
    have hxk : Measurable (fun p : (Fin k → α) × α ↦ xkPref k p.1) :=
      (measurable_rsIterPrefix x0 etaBar measurable_rsSGDPhi hgradf_meas k).comp measurable_fst
    have hPk : Measurable (fun p : (Fin k → α) × α ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hgBar : Measurable (fun p : (Fin k → α) × α ↦ gBarFn (xkPref k p.1) p.2.2) := by
      refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).const_smul ((BBar : ℝ)⁻¹)
      exact hgradf_meas.comp
        (hxk.prodMk ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
    have hu := measurable_matrix_toEuclideanLin_sgd (measurable_matrix_transpose_sgd hPk) hgBar
    have hnext : Measurable (fun p : (Fin k → α) × α ↦ stepNext (xkPref k p.1) p.2.1 p.2.2) :=
      hxk.sub ((measurable_matrix_toEuclideanLin_sgd hPk hu).const_smul etaBar)
    have hproj_norm : Measurable (fun p : (Fin k → α) × α ↦
        (etaBar / 2) * ‖p.2.1ᵀ.toEuclideanLin (gradF (xkPref k p.1))‖ ^ 2) :=
      measurable_const.mul ((measurable_matrix_toEuclideanLin_sgd
        (measurable_matrix_transpose_sgd hPk) (hgradF_meas.comp hxk)).norm.pow_const 2)
    have hC : Measurable (Function.uncurry (Cstep k)) :=
      (hproj_norm.add (hF_meas.comp hnext)).sub (hF_meas.comp hxk)
    exact ((measurable_const.mul hC).sub measurable_const).sub measurable_const
  have hX_mgf : ∀ k < T, ∀ h : Fin k → α,
      Integrable (fun z ↦ Real.exp (X k h z)) ν0 ∧
        ∫ z, Real.exp (X k h z) ∂ν0 ≤ 1 := fun k hk h ↦ by
    let xk := xkPref k h
    let xiEval : Fin BBar → (Fin BBar → Ξ) → Ξ := fun j batch ↦ batch j
    have hxi'_meas : ∀ j, Measurable (xiEval j) := fun j ↦ measurable_pi_apply j
    have hxi'_law : ∀ j, ProbabilityTheory.HasLaw (xiEval j) D μB := fun j ↦
      ⟨(hxi'_meas j).aemeasurable, (measurePreserving_eval (fun _ : Fin BBar ↦ D) j).map_eq⟩
    have hxi'_indep : ProbabilityTheory.iIndepFun xiEval μB :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
    have hlam_le : |1 / sigmaBar| ≤ 1 / (alphaConst * σ / Real.sqrt (BBar : ℝ)) := by
      rw [abs_of_pos (one_div_pos.mpr hsigmaBar_pos)]
    obtain ⟨hint_mb, hle_mb⟩ :=
      lem_subgauss_minibatch hBBar hunb hsub xk hxi'_meas hxi'_law hxi'_indep hlam_le
    let pref : ℝ := Real.exp (-(d : ℝ) * Real.log 5 - 1)
    let boundB : (Fin BBar → Ξ) → ℝ := fun batch ↦
      pref * Real.exp ((1 / sigmaBar) ^ 2 * ‖gBarFn xk batch - gradF xk‖ ^ 2)
    have hboundB_int : Integrable boundB μB := hint_mb.const_mul pref
    have hmp_snd := measurePreserving_snd (μ := μP) (ν := μB)
    have hmp_fst := measurePreserving_fst (μ := μP) (ν := μB)
    have hbound_ν0_int : Integrable (fun z : α ↦ boundB z.2) ν0 :=
      hmp_snd.integrable_comp_of_integrable hboundB_int
    have hae_Pk : ∀ᵐ z : α ∂ν0,
        z.1ᵀ * z.1 = ((d : ℝ) / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) :=
      hmp_fst.quasiMeasurePreserving.ae (ae_transpose_mul_self_haarSubspaceMeasure hr1 hr)
    have hae_le : ∀ᵐ z : α ∂ν0, Real.exp (X k h z) ≤ boundB z.2 := by
      filter_upwards [hae_Pk] with z hz
      have hdesc := step_descent_rsSGD hr1 hr hL hsmooth hz xk (gBarFn xk z.2)
      have h1_desc : w * Cstep k h z ≤
          w * ((etaBar / 2) * ((d : ℝ) / (r : ℝ)) * ‖gBarFn xk z.2 - gradF xk‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdesc hw_pos.le
      have h2 : w * ((etaBar / 2) * ((d : ℝ) / (r : ℝ))) = (1 / sigmaBar) ^ 2 := by
        dsimp only [w]; field_simp [hsigmaBar_pos.ne', heta_pos.ne', hd_pos.ne', hr_pos.ne']
      have hw_mul : w * Cstep k h z ≤ (1 / sigmaBar) ^ 2 * ‖gBarFn xk z.2 - gradF xk‖ ^ 2 := by
        calc w * Cstep k h z
            ≤ (w * ((etaBar / 2) * ((d : ℝ) / (r : ℝ)))) * ‖gBarFn xk z.2 - gradF xk‖ ^ 2 := by
              linarith
          _ = (1 / sigmaBar) ^ 2 * ‖gBarFn xk z.2 - gradF xk‖ ^ 2 := by rw [h2]
      calc Real.exp (X k h z)
          ≤ Real.exp ((-(d : ℝ) * Real.log 5 - 1) +
              (1 / sigmaBar) ^ 2 * ‖gBarFn xk z.2 - gradF xk‖ ^ 2) :=
            Real.exp_le_exp.mpr (by dsimp only [X]; linarith)
        _ = boundB z.2 := by rw [Real.exp_add]
    have hX_slice_meas : Measurable (fun z : α ↦ Real.exp (X k h z)) :=
      ((hX_meas k hk).comp (measurable_const.prodMk measurable_id)).exp
    have hint_X : Integrable (fun z : α ↦ Real.exp (X k h z)) ν0 := by
      refine hbound_ν0_int.mono' hX_slice_meas.aestronglyMeasurable ?_
      filter_upwards [hae_le] with z hz; rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hgBar_b : Measurable (fun batch : Fin BBar → Ξ ↦ gBarFn xk batch) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        hgradf_meas.comp (measurable_const.prodMk (measurable_pi_apply j))).const_smul
        ((BBar : ℝ)⁻¹)
    have hboundB_meas : Measurable boundB := measurable_const.mul
      ((measurable_const.mul ((hgBar_b.sub measurable_const).norm.pow_const 2)).exp)
    refine ⟨hint_X, ?_⟩
    have h1 : ∫ batch, boundB batch ∂(ν0.map Prod.snd) = ∫ z : α, boundB z.2 ∂ν0 :=
      integral_map measurable_snd.aemeasurable hboundB_meas.aestronglyMeasurable
    have h2 : ν0.map Prod.snd = μB := hmp_snd.map_eq
    have hint_eq : ∫ z : α, boundB z.2 ∂ν0 = pref * ∫ batch, Real.exp ((1 / sigmaBar) ^ 2 *
        ‖gBarFn xk batch - gradF xk‖ ^ 2) ∂μB := by
      rw [← h1, h2]; exact integral_const_mul pref _
    have h5d : (5 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 5) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    have hcancel_sigma :
        (1 / sigmaBar) ^ 2 * (alphaConst * σ / Real.sqrt (BBar : ℝ)) ^ 2 = 1 := by
      change (1 / sigmaBar) ^ 2 * sigmaBar ^ 2 = 1; field_simp [hsigmaBar_pos.ne']
    calc ∫ z : α, Real.exp (X k h z) ∂ν0
        ≤ ∫ z : α, boundB z.2 ∂ν0 := integral_mono_ae hint_X hbound_ν0_int hae_le
      _ ≤ pref * ((5 : ℝ) ^ d *
          Real.exp ((1 / sigmaBar) ^ 2 * (alphaConst * σ / Real.sqrt (BBar : ℝ)) ^ 2)) := by
          rw [hint_eq]; exact mul_le_mul_of_nonneg_left hle_mb (Real.exp_pos _).le
      _ = 1 := by
          rw [hcancel_sigma, h5d]; dsimp only [pref]; rw [← Real.exp_add, ← Real.exp_add]
          rw [show -(d : ℝ) * Real.log 5 - 1 + ((d : ℝ) * Real.log 5 + 1) = 0 by ring,
            Real.exp_zero]
  let Ssum : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range T, X k (prefixTuple Z k ω) (Z k ω)
  have hSsum_meas : Measurable Ssum := by
    refine Finset.measurable_sum (Finset.range T) fun k hk ↦ ?_
    change Measurable ((Function.uncurry (X k)) ∘ fun ω ↦ (prefixTuple Z k ω, Z k ω))
    exact (hX_meas k (Finset.mem_range.mp hk)).comp
      ((measurable_prefixTuple hZ_meas k).prodMk (hZ_meas k))
  let bad₁ : Set Ω := {ω | Real.log (1 / δ) < Ssum ω}
  have hbad₁_meas : MeasurableSet bad₁ := measurableSet_lt measurable_const hSsum_meas
  have hbad₁_prob : P.real bad₁ ≤ δ := by
    have htail := measureReal_sum_ge_le_exp_neg_of_step_mgf (ν := fun _ ↦ ν0) hZ_meas
      hstep_indep hZ_law T X hX_meas hX_mgf (Real.log (1 / δ))
    calc P.real bad₁
        ≤ P.real {ω | Real.log (1 / δ) ≤ Ssum ω} :=
          measureReal_mono (fun _ (h : _ < _) ↦ h.le) (measure_ne_top P _)
      _ ≤ Real.exp (-Real.log (1 / δ)) := htail
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  refine ⟨bad₁, hbad₁_meas, hbad₁_prob, fun ω hω₁ ↦ ?_⟩
  simp only [bad₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω₁
  have hCstep_eq (k : ℕ) : Cstep k (prefixTuple Z k ω) (Z k ω) =
      (etaBar / 2) * ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 +
        F (x (k + 1) ω) - F (x k ω) := by
    have hxk_eq : xkPref k (prefixTuple Z k ω) = x k ω :=
      rsIterPrefix_prefixTuple_eq x0 etaBar rsSGDPhi gradf Pseq xiSeq k ω
    have hxnext_eq : stepNext (x k ω) (Pseq k ω) (fun j ↦ xiSeq k j ω) = x (k + 1) ω := by
      dsimp only [x, stepNext, gBarFn]; rw [rsIter_succ]; simp only [rsSGDPhi_apply, mul_one]
    dsimp only [Cstep, Z]; rw [hxk_eq, hxnext_eq]
  have hSsum_expand : Ssum ω =
      (w * etaBar / 2) * (∑ k ∈ Finset.range T,
        ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2) +
        w * (F (x T ω) - F x0) - (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) := by
    have hterm (k : ℕ) : X k (prefixTuple Z k ω) (Z k ω) =
        ((w * etaBar / 2) * ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 +
          w * (F (x (k + 1) ω) - F (x k ω))) - ((d : ℝ) * Real.log 5 + 1) := by
      dsimp only [X]; rw [hCstep_eq k]; ring
    have hx0 : x 0 ω = x0 := rsIter_zero x0 etaBar rsSGDPhi gradf _ _
    dsimp only [Ssum]; simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub (fun k ↦ F (x k ω)) T, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hx0]
  have hF_drop : -deltaZero F x0 ≤ F (x T ω) - F x0 := by
    linarith [sub_le_deltaZero hF x0 (x T ω)]
  have h1 : (w * etaBar / 2) * (∑ k ∈ Finset.range T,
      ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2) ≤
      w * deltaZero F x0 + (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) + Real.log (1 / δ) := by
    rw [hSsum_expand] at hω₁; nlinarith [mul_le_mul_of_nonneg_left hF_drop hw_pos.le]
  let c_inv : ℝ := ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2
  have hcinv_pos : 0 < c_inv := by dsimp only [c_inv]; positivity
  have hlhs : c_inv * (w * etaBar / 2) = 1 := by
    dsimp only [c_inv, w]; field_simp [hsigmaBar_pos.ne', heta_pos.ne', hd_pos.ne', hr_pos.ne']
  have hrhs_w : c_inv * w = 2 * L * ((d : ℝ) / (r : ℝ)) := by
    dsimp only [c_inv, w, etaBar]; field_simp [hsigmaBar_pos.ne', hL.ne', hd_pos.ne', hr_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left h1 hcinv_pos.le
  calc ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2
      = (c_inv * (w * etaBar / 2)) * ∑ k ∈ Finset.range T,
          ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 := by rw [hlhs, one_mul]
    _ ≤ c_inv * (w * deltaZero F x0 + (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) +
          Real.log (1 / δ)) := by linarith
    _ = (c_inv * w) * deltaZero F x0 +
          c_inv * (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) + c_inv * Real.log (1 / δ) := by ring
    _ = 2 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 +
          ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) +
          ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * Real.log (1 / δ) := by rw [hrhs_w]

/-- **Theorem `app:thm:main_highprob`** (two-parameter generalization of `thm:main_highprob`):
under lower-boundedness, `L`-smoothness, unbiasedness, and `σ`-norm-sub-Gaussian gradient noise,
for any `δ > 0`, `δ' ∈ (0, 1)`, and `T` satisfying `2 * log (1 / δ') < muConst d r * T`, RS-SGD
with stepsize `r / (L * d)` and minibatch size `minibatchSize B q T` satisfies the
high-probability convergence bound with probability at least `1 - δ - δ'`. -/
theorem app_thm_main_highprob {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hsub : HasSubgaussianGrad gradf gradF σ D)
    (x0 : EuclideanSpace ℝ (Fin d)) (B q : ℝ) {T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    {xiSeq : ℕ → Fin (minibatchSize B q T) → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P)
    {δ δ' : ℝ} (hδ0 : 0 < δ) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hT_cond : 2 * Real.log (1 / δ') < muConst d r * (T : ℝ)) :
    let BBar : ℕ := minibatchSize B q T
    let etaBar : ℝ := (r : ℝ) / (L * (d : ℝ))
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    1 - δ - δ' ≤ P.real {ω |
      sInf ((fun k : ℕ ↦ ‖gradF (x k ω)‖ ^ 2) '' Set.Iio T) ≤
        4 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 /
          (muConst d r * (T : ℝ) - Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ'))) +
        2 * ((d : ℝ) / (r : ℝ)) * (alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ)) *
          ((d : ℝ) * Real.log 5 + 1) /
          (muConst d r - Real.sqrt (2 * (muConst d r / (T : ℝ)) * Real.log (1 / δ'))) +
        2 * ((d : ℝ) / (r : ℝ)) * (alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ)) * Real.log (1 / δ) /
          (muConst d r * (T : ℝ) -
            Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ')))} := by
  intro BBar etaBar x
  have hBBar : 1 ≤ BBar := one_le_minibatchSize B q T
  have hBBar_pos : (0 : ℝ) < (BBar : ℝ) := Nat.cast_pos.mpr hBBar
  have hμ_pos : 0 < muConst d r :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 12) (one_twelfth_le_muConst hr1 hr)
  have hlogδ'_pos : 0 < Real.log (1 / δ') := Real.log_pos (one_lt_one_div hδ'0 hδ'1)
  have hμT_pos : 0 < muConst d r * (T : ℝ) := by linarith
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := pos_of_mul_pos_right hμT_pos hμ_pos.le
  have hT1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.cast_pos.mp hT_pos_real)
  let sigmaBar : ℝ := alphaConst * σ / Real.sqrt (BBar : ℝ)
  have hsigmaBar_sq : sigmaBar ^ 2 = alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ) := by
    dsimp only [sigmaBar]; rw [div_pow, mul_pow, Real.sq_sqrt hBBar_pos.le]
  obtain ⟨bad₁, hbad₁_meas, hbad₁_prob, hbad₁_good⟩ :=
    exists_bad_event_sum_proj_grad hr1 hr hBBar hF hL hsmooth hgradf_meas hunb hsub x0 T
      hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep hδ0
  let s : ℝ := Real.sqrt (2 / (muConst d r * (T : ℝ)) * Real.log (1 / δ'))
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 / (muConst d r * (T : ℝ)) * Real.log (1 / δ') :=
    Real.sq_sqrt (by positivity)
  have hs1 : s < 1 := by
    have hlt1 : 2 / (muConst d r * (T : ℝ)) * Real.log (1 / δ') < 1 := by
      rwa [div_mul_eq_mul_div, div_lt_one hμT_pos]
    exact (Real.sqrt_lt_sqrt (by positivity) hlt1).trans_eq Real.sqrt_one
  have hgradF_meas : Measurable gradF := hsmooth.continuous_grad.measurable
  let Xcount : Ω → ℝ := fun ω ↦
    ∑ k ∈ Finset.range T,
      {ω' | (1 / 2 : ℝ) * ‖gradF (x k ω')‖ ^ 2 ≤
        ‖(Pseq k ω')ᵀ.toEuclideanLin (gradF (x k ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω
  let bad₂ : Set Ω := {ω | Xcount ω ≤ (1 - s) * muConst d r * (T : ℝ)}
  have hXcount_meas : Measurable Xcount := Finset.measurable_sum (Finset.range T) fun k _ ↦ by
    have hxk_meas :=
      measurable_rsIter x0 etaBar measurable_rsSGDPhi hgradf_meas hP_meas hxi_meas k
    exact measurable_one.indicator
      (measurableSet_le (measurable_const.mul ((hgradF_meas.comp hxk_meas).norm.pow_const 2))
        ((measurable_matrix_toEuclideanLin_sgd (measurable_matrix_transpose_sgd (hP_meas k))
          (hgradF_meas.comp hxk_meas)).norm.pow_const 2))
  have hbad₂_meas : MeasurableSet bad₂ := measurableSet_le hXcount_meas measurable_const
  have hbad₂_prob : P.real bad₂ ≤ δ' := by
    have hcher := lem_martingale_cher hr1 hr hsmooth x0 etaBar T hgradf_meas hP_meas hxi_meas
      hP_law hxi_law hstep_indep hPxi_indep hxi_indep hs0 hs1
    have harg : -(s ^ 2 / 2) * muConst d r * (T : ℝ) = Real.log δ' := by
      rw [hs_sq, one_div δ', Real.log_inv]; field_simp [hμT_pos.ne']
    exact hcher.trans_eq (by rw [harg, Real.exp_log hδ'0])
  let D_denom : ℝ := muConst d r * (T : ℝ) -
    Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ'))
  have hs_mul_μT : (1 - s) * muConst d r * (T : ℝ) = D_denom := by
    have hprod : s * (muConst d r * (T : ℝ)) =
        Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ')) := by
      calc s * (muConst d r * (T : ℝ))
          = Real.sqrt (2 / (muConst d r * (T : ℝ)) * Real.log (1 / δ')) *
              Real.sqrt ((muConst d r * (T : ℝ)) ^ 2) := by rw [Real.sqrt_sq hμT_pos.le]
        _ = Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ')) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hμT_pos.ne']
    dsimp only [D_denom]; linarith
  have hD_pos : 0 < D_denom := by rw [← hs_mul_μT]; have := sub_pos.mpr hs1; positivity
  let D_denom2 : ℝ := muConst d r - Real.sqrt (2 * (muConst d r / (T : ℝ)) * Real.log (1 / δ'))
  have hD2_mul_T : (T : ℝ) * D_denom2 = D_denom := by
    have hsqrt_T : (T : ℝ) * Real.sqrt (2 * (muConst d r / (T : ℝ)) * Real.log (1 / δ')) =
        Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ')) := by
      calc (T : ℝ) * Real.sqrt (2 * (muConst d r / (T : ℝ)) * Real.log (1 / δ'))
          = Real.sqrt ((T : ℝ) ^ 2) *
              Real.sqrt (2 * (muConst d r / (T : ℝ)) * Real.log (1 / δ')) := by
            rw [Real.sqrt_sq hT_pos_real.le]
        _ = Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (1 / δ')) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hT_pos_real.ne']
    dsimp only [D_denom2, D_denom]; linarith
  have hD2_pos : 0 < D_denom2 := pos_of_mul_pos_right (hD2_mul_T.symm ▸ hD_pos) hT_pos_real.le
  let target : Set Ω := {ω |
    sInf ((fun k : ℕ ↦ ‖gradF (x k ω)‖ ^ 2) '' Set.Iio T) ≤
      4 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 / D_denom +
      2 * ((d : ℝ) / (r : ℝ)) * (alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ)) *
        ((d : ℝ) * Real.log 5 + 1) / D_denom2 +
      2 * ((d : ℝ) / (r : ℝ)) * (alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ)) *
        Real.log (1 / δ) / D_denom}
  have hgood_sub : (bad₁ ∪ bad₂)ᶜ ⊆ target := fun ω hω ↦ by
    rw [Set.compl_union] at hω; obtain ⟨hω₁, hω₂⟩ := hω
    have hproj_sum_le := hbad₁_good ω hω₁
    simp only [bad₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω₂
    let m : ℝ := sInf ((fun k : ℕ ↦ ‖gradF (x k ω)‖ ^ 2) '' Set.Iio T)
    have hm_nn : 0 ≤ m := zero_le_csInf_image_Iio hT1 fun _ _ ↦ sq_nonneg _
    have hlower_sum : (1 / 2 : ℝ) * D_denom * m ≤
        ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 := by
      have hterm_ge (k : ℕ) (hk : k ∈ Finset.range T) :
          (1 / 2 : ℝ) * m *
            {ω' | (1 / 2 : ℝ) * ‖gradF (x k ω')‖ ^ 2 ≤
              ‖(Pseq k ω')ᵀ.toEuclideanLin (gradF (x k ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω ≤
            ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 := by
        by_cases hmem : (1 / 2 : ℝ) * ‖gradF (x k ω)‖ ^ 2 ≤
            ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          linarith [csInf_image_Iio_le (Finset.mem_range.mp hk) (fun j ↦ ‖gradF (x j ω)‖ ^ 2)]
        · rw [Set.indicator_of_notMem hmem, mul_zero]; exact sq_nonneg _
      have hX_gt : D_denom < Xcount ω := by rwa [← hs_mul_μT]
      calc (1 / 2 : ℝ) * D_denom * m ≤ (1 / 2 : ℝ) * Xcount ω * m := by nlinarith
        _ = ∑ k ∈ Finset.range T, (1 / 2 : ℝ) * m *
              {ω' | (1 / 2 : ℝ) * ‖gradF (x k ω')‖ ^ 2 ≤
                ‖(Pseq k ω')ᵀ.toEuclideanLin (gradF (x k ω'))‖ ^ 2}.indicator (1 : Ω → ℝ) ω := by
            dsimp only [Xcount]; rw [← Finset.mul_sum]; ring
        _ ≤ ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ^ 2 :=
            Finset.sum_le_sum hterm_ge
    simp only [target, Set.mem_ofPred_eq]; change m ≤ _; rw [← hsigmaBar_sq]
    have hrhs_eq : (1 / 2 : ℝ) * D_denom *
        (4 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 / D_denom +
          2 * ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * ((d : ℝ) * Real.log 5 + 1) / D_denom2 +
          2 * ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * Real.log (1 / δ) / D_denom) =
        2 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 +
          ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * (T : ℝ) * ((d : ℝ) * Real.log 5 + 1) +
          ((d : ℝ) / (r : ℝ)) * sigmaBar ^ 2 * Real.log (1 / δ) := by
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← hD2_mul_T]; field_simp [hT_pos_real.ne', hD2_pos.ne', hr_ne]; ring
    exact le_of_mul_le_mul_left (hrhs_eq.symm ▸ hlower_sum.trans hproj_sum_le)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * D_denom)
  have hunion_prob : P.real (bad₁ ∪ bad₂) ≤ δ + δ' :=
    (measureReal_union_le bad₁ bad₂).trans (add_le_add hbad₁_prob hbad₂_prob)
  calc 1 - δ - δ' = 1 - (δ + δ') := by ring
    _ ≤ 1 - P.real (bad₁ ∪ bad₂) := sub_le_sub_left hunion_prob 1
    _ = P.real (bad₁ ∪ bad₂)ᶜ := by
        rw [measureReal_compl (hbad₁_meas.union hbad₂_meas), probReal_univ]
    _ ≤ P.real target := measureReal_mono hgood_sub (measure_ne_top P _)

/-- **Theorem `thm:main_highprob`**: main high-probability convergence guarantee for Randomized
Subspace SGD (`RS-SGD`) under `L`-smoothness, lower-boundedness, unbiasedness, and
`σ`-norm-sub-Gaussian gradient noise, obtained by specializing `app_thm_main_highprob` to `δ / 2`
and `δ / 2`. -/
theorem thm_main_highprob {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {Ξ : Type*} [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hgradf_meas : Measurable (Function.uncurry gradf))
    (hunb : IsUnbiasedGrad gradf gradF D)
    (hsub : HasSubgaussianGrad gradf gradF σ D)
    (x0 : EuclideanSpace ℝ (Fin d)) (B q : ℝ) {T : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    {xiSeq : ℕ → Fin (minibatchSize B q T) → Ω → Ξ}
    (hP_meas : ∀ k, Measurable (Pseq k)) (hxi_meas : ∀ k j, Measurable (xiSeq k j))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hxi_law : ∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P)
    (hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P)
    (hPxi_indep : ∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P)
    (hxi_indep : ∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_cond : 2 * Real.log (2 / δ) < muConst d r * (T : ℝ)) :
    let BBar : ℕ := minibatchSize B q T
    let etaBar : ℝ := (r : ℝ) / (L * (d : ℝ))
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsIter x0 etaBar rsSGDPhi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
    1 - δ ≤ P.real {ω |
      sInf ((fun k : ℕ ↦ ‖gradF (x k ω)‖ ^ 2) '' Set.Iio T) ≤
        4 * L * ((d : ℝ) / (r : ℝ)) * deltaZero F x0 /
          (muConst d r * (T : ℝ) - Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (2 / δ))) +
        2 * ((d : ℝ) / (r : ℝ)) * (alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ)) *
          ((d : ℝ) * Real.log 5 + 1) /
          (muConst d r - Real.sqrt (2 * (muConst d r / (T : ℝ)) * Real.log (2 / δ))) +
        2 * ((d : ℝ) / (r : ℝ)) * (alphaConst ^ 2 * σ ^ 2 / (BBar : ℝ)) * Real.log (2 / δ) /
          (muConst d r * (T : ℝ) -
            Real.sqrt (2 * muConst d r * (T : ℝ) * Real.log (2 / δ)))} := by
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hdiv : (1 : ℝ) / (δ / 2) = 2 / δ := by ring
  have hgen := app_thm_main_highprob hr1 hr hF hL hsmooth hgradf_meas hunb hsub x0 B q
    hP_meas hxi_meas hP_law hxi_law hstep_indep hPxi_indep hxi_indep hδ2_pos hδ2_pos (by linarith)
    (by rwa [hdiv])
  dsimp only at hgen ⊢
  rwa [show 1 - δ / 2 - δ / 2 = 1 - δ by ring, hdiv] at hgen

end Papers.arxiv_2601_20399

end
