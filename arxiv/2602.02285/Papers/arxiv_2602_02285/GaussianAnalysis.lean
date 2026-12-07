module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.LogSobolev.Gaussian
public import Papers.arxiv_2602_02285.GaussianPoincareSobolev

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Functional Entropy, Gaussian Log-Sobolev Inequality, and Lipschitz Concentration

This module formalizes the second part of the high-dimensional Gaussian functional analysis and
concentration toolbox from `arXiv:2602.02285v2` under standard Lean axioms, building on
`Papers.arxiv_2602_02285.GaussianPoincareSobolev`:

1. **Functional entropy calculus, tensorization, Han's inequality, and Bernoulli log-Sobolev
   inequality**: `entropy`, `condEntExceptCoord`, `entropy_duality_T`, `entropy_duality`,
   `entropy_subadditive`, `han_inequality`, and `bernoulli_logSobolev`.
2. **Gaussian logarithmic Sobolev inequality on $W^{1,2}(\gamma^{\otimes n})$**: `partialDeriv`,
   `gradNormSq`, `MemW12GaussianPi`, and `gaussian_logSobolev_W12_pi`.
3. **Herbst cumulant-generating function bound and Gaussian Lipschitz concentration**:
   `lipschitz_cgf_bound`, `gaussian_lipschitz_concentration`, and
   `gaussian_lipschitz_concentration_pi`.

## Main declarations

* `Papers.arxiv_2602_02285.entropy`, `Papers.arxiv_2602_02285.condEntExceptCoord`,
  `Papers.arxiv_2602_02285.entropy_duality_T`, `Papers.arxiv_2602_02285.entropy_duality`,
  `Papers.arxiv_2602_02285.entropy_subadditive`, `Papers.arxiv_2602_02285.han_inequality`,
  `Papers.arxiv_2602_02285.bernoulli_logSobolev`
* `Papers.arxiv_2602_02285.partialDeriv`, `Papers.arxiv_2602_02285.gradNormSq`,
  `Papers.arxiv_2602_02285.MemW12GaussianPi`,
  `Papers.arxiv_2602_02285.gaussian_logSobolev_W12_pi`
* `Papers.arxiv_2602_02285.lipschitz_cgf_bound`,
  `Papers.arxiv_2602_02285.gaussian_lipschitz_concentration`,
  `Papers.arxiv_2602_02285.gaussian_lipschitz_concentration_pi`

## Source correspondence

* `main/pathway.tex`: Section 3.1, `\label{thm:GLipC}`.
* `app/docs.tex`: Table 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2602_02285

/-! ### 4. Functional Entropy, Duality, Tensorization, Han's Inequality, and Bernoulli LSI -/

/-- The functional entropy `Ent_μ(f) = ∫ f log f dμ - (∫ f dμ) log (∫ f dμ)` of a real-valued
observable `f : Ω → ℝ` with respect to a measure `μ`. -/
noncomputable def entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x) ∂μ - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

/-- Definitional unfolding of `entropy`. -/
theorem entropy_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    entropy μ f =
      ∫ x, f x * Real.log (f x) ∂μ - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ) := by rfl

/-- `entropy μ f` coincides with `MeasureTheory.Measure.entropy μ f`. -/
@[simp]
theorem entropy_eq_measure_entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    entropy μ f = μ.entropy f := by
  rw [entropy_def, Measure.entropy_def]

/-- The coordinate-wise conditional functional entropy
`Ent^{(i)}(f)(x) = entropy (μs i) (fun y ↦ f (Function.update x i y))`. -/
noncomputable def condEntExceptCoord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x ↦ entropy (μs i) (fun y ↦ f (Function.update x i y))

/-- Function-level unfolding of `condEntExceptCoord`. -/
theorem condEntExceptCoord_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) :
    condEntExceptCoord μs i f =
      fun x ↦ entropy (μs i) (fun y ↦ f (Function.update x i y)) := by rfl

/-- Pointwise evaluation of `condEntExceptCoord`. -/
@[simp]
theorem condEntExceptCoord_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condEntExceptCoord μs i f x =
      entropy (μs i) (fun y ↦ f (Function.update x i y)) := by rfl

/-- **Variational lower bound for functional entropy**: for any `μ`-almost-everywhere nonnegative
integrable `f` with `f * log f` integrable and any test function `u` with `f * u` and `exp u`
integrable under a probability measure `μ`,
`∫ f u dμ - (∫ f dμ) log (∫ exp u dμ) ≤ entropy μ f`. -/
theorem entropy_duality_T {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f u : Ω → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    (hu_int : Integrable (fun x ↦ f x * u x) μ)
    (hu_exp : Integrable (fun x ↦ Real.exp (u x)) μ) :
    ∫ x, f x * u x ∂μ - (∫ x, f x ∂μ) * Real.log (∫ x, Real.exp (u x) ∂μ) ≤ entropy μ f := by
  rw [entropy_eq_measure_entropy]
  exact Measure.integral_mul_sub_mul_log_integral_exp_le_entropy hf_nn hf_int hf_log hu_int hu_exp

/-- **Donsker–Varadhan variational duality for functional entropy**: on a probability space,
`ENNReal.ofReal (entropy μ f)` is the supremum of
`ENNReal.ofReal (∫ f u dμ - (∫ f dμ) log (∫ exp u dμ))` over all bounded measurable test functions
`u : Ω → ℝ`. -/
theorem entropy_duality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ) :
    ENNReal.ofReal (entropy μ f) =
      ⨆ (u : Ω → ℝ) (_ : Measurable u) (_ : ∃ M : ℝ, ∀ x, |u x| ≤ M),
        ENNReal.ofReal
          (∫ x, f x * u x ∂μ - (∫ x, f x ∂μ) * Real.log (∫ x, Real.exp (u x) ∂μ)) := by
  have hf_int' : Integrable f μ := ⟨hf_meas.aestronglyMeasurable, hf_int.2⟩
  rw [entropy_eq_measure_entropy]
  exact Measure.ofReal_entropy_eq_iSup_bounded_measurable hf_nn hf_int' hf_log

/-- **Subadditivity (tensorization) of functional entropy** on a finite product of probability
spaces `Measure.pi μs`: `entropy (Measure.pi μs) f ≤ ∑ i, ∫ x, condEntExceptCoord μs i f x`. -/
theorem entropy_subadditive {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μs i)]
    (f : (Fin n → Ω) → ℝ) (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[Measure.pi μs] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μs)) :
    entropy (Measure.pi μs) f ≤
      ∑ i : Fin n, ∫ x, condEntExceptCoord μs i f x ∂(Measure.pi μs) := by
  let g : (Fin n → Ω) → ℝ := fun x ↦ max (f x) 0
  have hg_meas : Measurable g := hf_meas.max measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ le_max_right (f x) 0
  have hfg : f =ᵐ[Measure.pi μs] g :=
    hf_nn.mono fun x hx ↦ (max_eq_left hx).symm
  have hg_int : Integrable g (Measure.pi μs) :=
    ⟨hg_meas.aestronglyMeasurable, (hf_int.congr hfg).2⟩
  have hg_log_int : Integrable (fun x ↦ g x * Real.log (g x)) (Measure.pi μs) :=
    hf_log_int.congr (hfg.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [entropy_eq_measure_entropy, Measure.entropy_congr_ae hfg]
  refine (Measure.entropy_pi_le μs hg_nn hg_int hg_log_int).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  have hmp := TauCeti.measurePreserving_update_prod_pi μs i
  have hprod : (fun p : (Fin n → Ω) × Ω ↦ f (Function.update p.1 i p.2)) =ᵐ[
      (Measure.pi μs).prod (μs i)]
      (fun p ↦ g (Function.update p.1 i p.2)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hslice
  simp only [condEntExceptCoord_apply, entropy_eq_measure_entropy]
  exact (Measure.entropy_congr_ae hslice).symm

/-- **Han's inequality for functional entropy** on a finite product of probability spaces:
the sum of the leave-one-out entropy differences `entropy (Measure.pi μs) f - E[Ent^{(i)}(f)]`
is bounded above by `(n - 1) * entropy (Measure.pi μs) f`. -/
theorem han_inequality {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μs i)]
    (f : (Fin n → Ω) → ℝ) (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[Measure.pi μs] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μs)) :
    ∑ i : Fin n, (entropy (Measure.pi μs) f - ∫ x, condEntExceptCoord μs i f x ∂(Measure.pi μs)) ≤
      ((n : ℝ) - 1) * entropy (Measure.pi μs) f := by
  have hsub := entropy_subadditive μs f hf_meas hf_nn hf_int hf_log_int
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-! #### Elementary calculus proof of the symmetric two-point Bernoulli log-Sobolev inequality -/

private def bernoulliPhi (t : ℝ) : ℝ :=
  t ^ 2 * Real.log (t ^ 2) - (1 + t ^ 2) * Real.log ((1 + t ^ 2) / 2) - (1 - t) ^ 2

private def bernoulliPsi (t : ℝ) : ℝ :=
  2 * Real.log t - Real.log ((1 + t ^ 2) / 2) + 1 / t - 1

private lemma hasDerivAt_bernoulliPsi {t : ℝ} (ht : 0 < t) :
    HasDerivAt bernoulliPsi (-(1 - t) ^ 2 / (t ^ 2 * (1 + t ^ 2))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.log u) (2 * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul 2
  have h1t2_pos : 0 < (1 + t ^ 2) / 2 := by positivity
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have h2_inner : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) / 2) t t :=
    ((hp.const_add 1).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u ^ 2) / 2)) (t / ((1 + t ^ 2) / 2)) t :=
    h2_inner.log h1t2_pos.ne'
  have h3 : HasDerivAt (fun u : ℝ ↦ 1 / u - 1) (-(1 / t ^ 2)) t := by
    simpa [one_div] using (hasDerivAt_inv ht.ne').sub_const (1 : ℝ)
  have hsum := ((h1.sub h2).add h3).congr_deriv (show
      2 * t⁻¹ - t / ((1 + t ^ 2) / 2) + -(1 / t ^ 2) = -(1 - t) ^ 2 / (t ^ 2 * (1 + t ^ 2)) by
    have ht_ne : t ≠ 0 := ht.ne'
    have h1t2_ne : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring)
  convert hsum using 1
  ext u
  simp [bernoulliPsi]
  ring

private lemma bernoulliPsi_antitoneOn : AntitoneOn bernoulliPsi (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_bernoulliPsi ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht
      exact (hasDerivAt_bernoulliPsi ht).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_bernoulliPsi ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma bernoulliPsi_one : bernoulliPsi 1 = 0 := by
  simp [bernoulliPsi]

private lemma hasDerivAt_bernoulliPhi {t : ℝ} (ht : 0 < t) :
    HasDerivAt bernoulliPhi (2 * t * bernoulliPsi t) t := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * Real.log (u ^ 2))
      (2 * t * Real.log (t ^ 2) + 2 * t) t := by
    have h := (hsq.mul (hsq.log (sq_pos_of_pos ht).ne')).congr_deriv (show
        2 * t * Real.log (t ^ 2) + t ^ 2 * (2 * t / t ^ 2) = 2 * t * Real.log (t ^ 2) + 2 * t by
      have ht_ne : t ≠ 0 := ht.ne'
      field_simp)
    convert h using 1
  have h1t2_pos : 0 < (1 + t ^ 2) / 2 := by positivity
  have h2_inner : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) / 2) t t :=
    ((hsq.const_add 1).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) * Real.log ((1 + u ^ 2) / 2))
      (2 * t * Real.log ((1 + t ^ 2) / 2) + 2 * t) t := by
    have h := ((hsq.const_add 1).mul (h2_inner.log h1t2_pos.ne')).congr_deriv (show
        2 * t * Real.log ((1 + t ^ 2) / 2) + (1 + t ^ 2) * (t / ((1 + t ^ 2) / 2)) =
          2 * t * Real.log ((1 + t ^ 2) / 2) + 2 * t by
      have h1t2_ne : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp)
    convert h using 1
  have h3_inner : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have h3 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (-2 * (1 - t)) t := by
    have h := (h3_inner.mul h3_inner).congr_deriv (show
        (-1 : ℝ) * (1 - t) + (1 - t) * (-1) = -2 * (1 - t) by ring)
    convert h using 1
    ext u
    simp [sq]
  have hsum := ((h1.sub h2).sub h3).congr_deriv (show
      (2 * t * Real.log (t ^ 2) + 2 * t) - (2 * t * Real.log ((1 + t ^ 2) / 2) + 2 * t) -
        (-2 * (1 - t)) = 2 * t * bernoulliPsi t by
    have ht_ne : t ≠ 0 := ht.ne'
    have hlog_sq : Real.log (t ^ 2) = 2 * Real.log t := by
      rw [Real.log_pow, Nat.cast_two]
    dsimp [bernoulliPsi]
    rw [hlog_sq]
    field_simp
    ring)
  convert hsum using 1
  ext u
  simp [bernoulliPhi]

private lemma continuous_bernoulliPhi : Continuous bernoulliPhi := by
  have h1 : Continuous (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2)) :=
    continuous_mul_log.comp (continuous_pow 2)
  have h2 : Continuous (fun t : ℝ ↦ (1 + t ^ 2) * Real.log ((1 + t ^ 2) / 2)) :=
    (continuous_const.add (continuous_pow 2)).mul
      (((continuous_const.add (continuous_pow 2)).div_const 2).log fun t ↦ by dsimp; positivity)
  have h3 : Continuous (fun t : ℝ ↦ (1 - t) ^ 2) := (continuous_const.sub continuous_id).pow 2
  convert (h1.sub h2).sub h3 using 1
  ext t
  simp [bernoulliPhi]

private lemma bernoulliPhi_nonpos {t : ℝ} (ht : 0 ≤ t) : bernoulliPhi t ≤ 0 := by
  have hphi1 : bernoulliPhi 1 = 0 := by simp [bernoulliPhi]
  rcases le_total t 1 with ht1 | h1t
  · have hmono : MonotoneOn bernoulliPhi (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        continuous_bernoulliPhi.continuousOn
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hasDerivAt_bernoulliPhi hu.1).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_bernoulliPhi hu.1).deriv]
      have hpsi : 0 ≤ bernoulliPsi u := by
        rw [← bernoulliPsi_one]
        exact bernoulliPsi_antitoneOn hu.1 zero_lt_one hu.2.le
      exact mul_nonneg (by linarith [hu.1]) hpsi
    rw [← hphi1]
    exact hmono ⟨ht, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  · have hanti : AntitoneOn bernoulliPhi (Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
        continuous_bernoulliPhi.continuousOn
        (fun u hu ↦ by
          rw [interior_Ici] at hu
          exact (hasDerivAt_bernoulliPhi
            (zero_lt_one.trans hu)).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Ici] at hu
      have hu_pos : 0 < u := zero_lt_one.trans hu
      rw [(hasDerivAt_bernoulliPhi hu_pos).deriv]
      have hpsi : bernoulliPsi u ≤ 0 := by
        rw [← bernoulliPsi_one]
        exact bernoulliPsi_antitoneOn zero_lt_one hu_pos hu.le
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpsi
    rw [← hphi1]
    exact hanti (mem_Ici.mpr le_rfl) h1t h1t

/-- **Symmetric Bernoulli Logarithmic Sobolev Inequality**: under the fair-coin measure
`MeasureTheory.Measure.fairCoinBool` on `Bool`, every function `f : Bool → ℝ` satisfies
`entropy fairCoinBool (fun b ↦ (f b) ^ 2) ≤ (1 / 2) * (f true - f false) ^ 2`. -/
theorem bernoulli_logSobolev (f : Bool → ℝ) :
    entropy MeasureTheory.Measure.fairCoinBool (fun b ↦ (f b) ^ 2) ≤
      (1 / 2 : ℝ) * (f true - f false) ^ 2 := by
  have hint1 : Integrable (fun b : Bool ↦ (f b) ^ 2) Measure.fairCoinBool :=
    Integrable.of_finite
  have hint2 : Integrable (fun b : Bool ↦ (f b) ^ 2 * Real.log ((f b) ^ 2))
      Measure.fairCoinBool := Integrable.of_finite
  rw [entropy_eq_measure_entropy, Measure.entropy_def,
    integral_fintype hint2, integral_fintype hint1]
  simp only [Fintype.sum_bool, Measure.fairCoinBool_def, add_apply,
    smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
    mem_singleton_iff, Bool.true_eq_false, indicator_of_mem, Pi.one_apply, smul_eq_mul,
    mul_one, indicator_of_notMem, not_false_eq_true, mul_zero, add_zero, Bool.false_eq_true,
    zero_add, measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  set a := |f true|
  set b := |f false|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have ha2 : (f true) ^ 2 = a ^ 2 := (sq_abs (f true)).symm
  have hb2 : (f false) ^ 2 = b ^ 2 := (sq_abs (f false)).symm
  have hab_sq : (a - b) ^ 2 ≤ (f true - f false) ^ 2 := by
    have hmul : f true * f false ≤ a * b := by
      dsimp [a, b]; rw [← abs_mul]; exact le_abs_self _
    nlinarith [sq_abs (f true), sq_abs (f false)]
  rw [ha2, hb2]
  suffices h : (2⁻¹ * (a ^ 2 * Real.log (a ^ 2)) + 2⁻¹ * (b ^ 2 * Real.log (b ^ 2))) -
      (2⁻¹ * a ^ 2 + 2⁻¹ * b ^ 2) * Real.log (2⁻¹ * a ^ 2 + 2⁻¹ * b ^ 2) ≤
      (1 / 2 : ℝ) * (a - b) ^ 2 by
    exact h.trans (mul_le_mul_of_nonneg_left hab_sq (by norm_num))
  rcases ha0.eq_or_lt with ha_eq | ha_pos
  · rw [← ha_eq]
    rcases hb0.eq_or_lt with hb_eq | hb_pos
    · rw [← hb_eq]; norm_num
    · have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
      have hlog_div : Real.log (2⁻¹ * 0 ^ 2 + 2⁻¹ * b ^ 2) = Real.log (b ^ 2) - Real.log 2 := by
        rw [show 2⁻¹ * (0 : ℝ) ^ 2 + 2⁻¹ * b ^ 2 = b ^ 2 / 2 by ring,
          Real.log_div hb2_pos.ne' two_ne_zero]
      rw [hlog_div]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      nlinarith [sq_nonneg b]
  · let t : ℝ := b / a
    have ht0 : 0 ≤ t := div_nonneg hb0 ha_pos.le
    have hb_eq : b = a * t := (mul_div_cancel₀ b ha_pos.ne').symm
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hphi := bernoulliPhi_nonpos ht0
    dsimp [bernoulliPhi] at hphi
    have h1 : b ^ 2 * Real.log (b ^ 2) =
        a ^ 2 * (t ^ 2 * Real.log (t ^ 2)) + a ^ 2 * t ^ 2 * Real.log (a ^ 2) := by
      rcases eq_or_ne t 0 with ht_zero | ht_ne
      · simp [hb_eq, ht_zero]
      · rw [hb_eq, mul_pow, Real.log_mul ha2_pos.ne' (pow_ne_zero 2 ht_ne)]
        ring
    have h2 : (2⁻¹ * a ^ 2 + 2⁻¹ * b ^ 2) * Real.log (2⁻¹ * a ^ 2 + 2⁻¹ * b ^ 2) =
        (a ^ 2 / 2) * ((1 + t ^ 2) * Real.log ((1 + t ^ 2) / 2)) +
          (a ^ 2 / 2) * (1 + t ^ 2) * Real.log (a ^ 2) := by
      have hsum : 2⁻¹ * a ^ 2 + 2⁻¹ * b ^ 2 = a ^ 2 * ((1 + t ^ 2) / 2) := by
        rw [hb_eq]; ring
      have hpos : 0 < (1 + t ^ 2) / 2 := by positivity
      rw [hsum, Real.log_mul ha2_pos.ne' hpos.ne']
      ring
    have h3 : (1 / 2 : ℝ) * (a - b) ^ 2 = (a ^ 2 / 2) * (1 - t) ^ 2 := by
      rw [hb_eq]; ring
    rw [h1, h2, h3]
    nlinarith

/-! ### 5. Gaussian Logarithmic Sobolev Inequality on $W^{1,2}(\gamma^{\otimes n})$ -/

/-- The `i`-th partial derivative `∂_i g(x) = fderiv ℝ g x (Pi.single i 1)` of a function
`g : (Fin n → ℝ) → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

/-- Definitional unfolding of `partialDeriv`. -/
@[simp]
theorem partialDeriv_def {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i g x = fderiv ℝ g x (Pi.single i 1) := by rfl

/-- The squared Euclidean gradient norm `‖∇g(x)‖₂² = ∑ i : Fin n, (partialDeriv i g x) ^ 2`. -/
noncomputable def gradNormSq (n : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (partialDeriv i g x) ^ 2

/-- Definitional unfolding of `gradNormSq`. -/
@[simp]
theorem gradNormSq_def (n : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradNormSq n g x = ∑ i : Fin n, (partialDeriv i g x) ^ 2 := by rfl

/-- Membership in the product Gaussian Sobolev space $W^{1,2}(\gamma^{\otimes n})$ on
`Fin n → ℝ`: `g ∈ L²(γ)` and `partialDeriv i g ∈ L²(γ)` for every coordinate `i : Fin n`. -/
def MemW12GaussianPi (n : ℕ) (g : (Fin n → ℝ) → ℝ) (γ : Measure (Fin n → ℝ)) : Prop :=
  MemLp g 2 γ ∧ ∀ i : Fin n, MemLp (partialDeriv i g) 2 γ

/-- Definitional unfolding of `MemW12GaussianPi`. -/
@[simp]
theorem MemW12GaussianPi_def (n : ℕ) (g : (Fin n → ℝ) → ℝ) (γ : Measure (Fin n → ℝ)) :
    MemW12GaussianPi n g γ ↔ MemLp g 2 γ ∧ ∀ i : Fin n, MemLp (partialDeriv i g) 2 γ := Iff.rfl

/-! #### 1D Gaussian LSI for $C^1(\mathbb{R})$ functions via smooth mollification and truncation -/

private lemma tendsto_entropy_gaussianReal_of_dominated {g : ℕ → ℝ → ℝ} {f b₁ b₂ : ℝ → ℝ}
    (hm : ∀ k, AEStronglyMeasurable (g k) (gaussianReal 0 1))
    (hb₁ : Integrable b₁ (gaussianReal 0 1)) (hb₂ : Integrable b₂ (gaussianReal 0 1))
    (h1 : ∀ k, ∀ᵐ x ∂gaussianReal 0 1, ‖g k x‖ ≤ b₁ x)
    (h2 : ∀ k, ∀ᵐ x ∂gaussianReal 0 1, ‖g k x * Real.log (g k x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂gaussianReal 0 1, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ (gaussianReal 0 1).entropy (g k)) atTop
      (𝓝 ((gaussianReal 0 1).entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun k ↦ continuous_mul_log.comp_aestronglyMeasurable (hm k)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

/-- Stage 1 of 1D $C^1$ Gaussian LSI: mollifying a compactly supported `C¹` function `u : ℝ → ℝ`
approximates `u` and `deriv u` uniformly by `v_k ∈ C_c^\infty(ℝ)`, transferring
`logSobolevInequality_gaussianReal_zero_one` to `u`. -/
private lemma entropy_sq_le_two_integral_deriv_sq_of_contDiff_one_hasCompactSupport
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    (gaussianReal 0 1).entropy (fun x ↦ u x ^ 2) ≤
      2 * ∫ x, deriv u x ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.continuous
  obtain ⟨B, hB⟩ := huc.deriv.exists_bound_of_continuous (hu.continuous_deriv le_rfl)
  have hA' (x : ℝ) : |u x| ≤ A := by simpa [Real.norm_eq_abs] using hA x
  have hB' (x : ℝ) : |deriv u x| ≤ B := by simpa [Real.norm_eq_abs] using hB x
  let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_one
  let v : ℕ → ℝ → ℝ := fun k ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] u
  have hv_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ (ρ k).contDiff_normed
      hu.continuous.locallyIntegrable
  have hdv_eq (k : ℕ) :
      deriv (v k) = (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] (deriv u) := by
    ext x
    exact huc.fderiv_convolution_right_apply (lsmul ℝ ℝ)
      (ρ k).continuous_normed.locallyIntegrable hu x 1
  have hv_bdd (k : ℕ) (x : ℝ) : |v k x| ≤ A :=
    abs_le.mpr ((ρ k).normed_convolution_mem_Icc hu.continuous.locallyIntegrable
      (fun y ↦ abs_le.mp (hA' y)) x)
  have hdv_bdd (k : ℕ) (x : ℝ) : |deriv (v k) x| ≤ B := by
    rw [hdv_eq k]
    exact abs_le.mpr ((ρ k).normed_convolution_mem_Icc
      (hu.continuous_deriv le_rfl).locallyIntegrable (fun y ↦ abs_le.mp (hB' y)) x)
  have hv_tend (x : ℝ) : Tendsto (fun k ↦ v k x) atTop (𝓝 (u x)) :=
    (ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (huc.uniformContinuous_of_continuous hu.continuous)).tendsto_at x
  have hdv_tend (x : ℝ) : Tendsto (fun k ↦ deriv (v k) x) atTop (𝓝 (deriv u x)) := by
    simp_rw [hdv_eq]
    exact (ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (huc.deriv.uniformContinuous_of_continuous (hu.continuous_deriv le_rfl))).tendsto_at x
  have hstep (k : ℕ) :
      (gaussianReal 0 1).entropy (fun x ↦ v k x ^ 2) ≤
        2 * ∫ x, deriv (v k) x ^ 2 ∂gaussianReal 0 1 := by
    have hdv_lp : MemLp (fun x ↦ ‖fderiv ℝ (v k) x‖) 2 (gaussianReal 0 1) :=
      MemLp.of_bound ((hv_smooth k).continuous_fderiv (by simp)).norm.aestronglyMeasurable B
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
          exact hdv_bdd k x)
    have hv2_int : Integrable (fun x ↦ v k x ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound ((hv_smooth k).continuous.pow 2).aestronglyMeasurable (A ^ 2)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd k x) 2)
    obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2)).exists_bound_of_continuousOn
      continuous_mul_log.continuousOn
    have hv2log_int : Integrable (fun x ↦ v k x ^ 2 * Real.log (v k x ^ 2)) (gaussianReal 0 1) :=
      Integrable.of_bound
        (continuous_mul_log.comp ((hv_smooth k).continuous.pow 2)).aestronglyMeasurable K₀
        (.of_forall fun x ↦ hK₀ (v k x ^ 2) ⟨sq_nonneg _, by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd k x) 2⟩)
    have hlsi := logSobolevInequality_gaussianReal_zero_one.apply (v k) (hv_smooth k)
      hdv_lp hv2_int hv2log_int
    simpa only [mul_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using hlsi
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun k ↦ (gaussianReal 0 1).entropy (fun x ↦ v k x ^ 2)) atTop
      (𝓝 ((gaussianReal 0 1).entropy (fun x ↦ u x ^ 2))) :=
    tendsto_entropy_gaussianReal_of_dominated
      (fun k ↦ ((hv_smooth k).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (A ^ 2)) (integrable_const K)
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd k x) 2)
      (fun k ↦ .of_forall fun x ↦ hK (v k x ^ 2) ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd k x) 2⟩)
      (.of_forall fun x ↦ (hv_tend x).pow 2)
  have hlim_en : Tendsto (fun k ↦ ∫ x, deriv (v k) x ^ 2 ∂gaussianReal 0 1) atTop
      (𝓝 (∫ x, deriv u x ^ 2 ∂gaussianReal 0 1)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun k ↦ (((hv_smooth k).continuous_deriv (by simp)).pow 2).aestronglyMeasurable)
      (integrable_const (B ^ 2))
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdv_bdd k x) 2)
      (.of_forall fun x ↦ (hdv_tend x).pow 2)
  exact le_of_tendsto_of_tendsto' hlim_ent (hlim_en.const_mul 2) hstep

/-- Stage 2 of 1D $C^1$ Gaussian LSI: bounded `C¹` functions with `g' ∈ L²(γ)` via expanding
smooth cutoffs. -/
private lemma entropy_sq_le_two_integral_deriv_sq_of_contDiff_one_bdd {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hdg : MemLp (deriv g) 2 (gaussianReal 0 1)) :
    (gaussianReal 0 1).entropy (fun x ↦ g x ^ 2) ≤
      2 * ∫ x, deriv g x ^ 2 ∂gaussianReal 0 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (χ : ℝ → ℝ) := χ.contDiff
  obtain ⟨D, hD⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
    (hχc.continuous_deriv (by simp))
  have hD' (x : ℝ) : |deriv χ x| ≤ D := by simpa [Real.norm_eq_abs] using hD x
  let u : ℕ → ℝ → ℝ := fun k x ↦ χ (((k : ℝ) + 1)⁻¹ * x) * g x
  have hu_c1 (k : ℕ) : ContDiff ℝ 1 (u k) :=
    ((hχc.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).mul hg
  have hu_cs (k : ℕ) : HasCompactSupport (u k) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((k : ℝ) + 1)⁻¹ ≠ 0)).mul_right (f' := g)
  have hu_bdd (k : ℕ) (x : ℝ) : |u k x| ≤ M := by
    rw [abs_mul, abs_of_nonneg (χ.nonneg' _)]
    exact (mul_le_mul χ.le_one (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hu_tend (x : ℝ) : Tendsto (fun k ↦ u k x) atTop (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * x) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with k hk
    simp [u, χ.one_of_mem_closedBall hk]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun k ↦ (gaussianReal 0 1).entropy (fun x ↦ u k x ^ 2)) atTop
      (𝓝 ((gaussianReal 0 1).entropy (fun x ↦ g x ^ 2))) :=
    tendsto_entropy_gaussianReal_of_dominated
      (fun k ↦ ((hu_c1 k).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd k x) 2)
      (fun k ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd k x) 2⟩)
      (.of_forall fun x ↦ (hu_tend x).pow 2)
  have hdu_eq (k : ℕ) (x : ℝ) :
      deriv (u k) x = ((k : ℝ) + 1)⁻¹ * deriv χ (((k : ℝ) + 1)⁻¹ * x) * g x +
        χ (((k : ℝ) + 1)⁻¹ * x) * deriv g x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ χ (((k : ℝ) + 1)⁻¹ * z))
        (deriv χ (((k : ℝ) + 1)⁻¹ * x) * ((k : ℝ) + 1)⁻¹) x :=
      (hχc.differentiable (by simp) _).hasDerivAt.comp x
        (by simpa using (hasDerivAt_id x).const_mul ((k : ℝ) + 1)⁻¹)
    exact (h1.mul (hg.differentiable one_ne_zero x).hasDerivAt).deriv.trans (by ring)
  have hdg_sq : Integrable (fun x ↦ deriv g x ^ 2) (gaussianReal 0 1) := hdg.integrable_sq
  have hdu_tend (x : ℝ) : Tendsto (fun k ↦ deriv (u k) x ^ 2) atTop (𝓝 (deriv g x ^ 2)) := by
    refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * x) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with k hk
    have h1' : deriv χ (((k : ℝ) + 1)⁻¹ * x) = 0 := by
      have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 (((k : ℝ) + 1)⁻¹ * x)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hk] with y hy
        exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      rw [hev.deriv_eq, deriv_const]
    simp [hdu_eq k x, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hk), h1']
  have hlim_en : Tendsto (fun k ↦ ∫ x, deriv (u k) x ^ 2 ∂gaussianReal 0 1) atTop
      (𝓝 (∫ x, deriv g x ^ 2 ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * (D * M) ^ 2 + 2 * deriv g x ^ 2)
      (fun k ↦ (((hu_c1 k).continuous_deriv le_rfl).pow 2).aestronglyMeasurable)
      ((integrable_const _).add (hdg_sq.const_mul 2))
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall hdu_tend)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdu_eq k x]
    have hinv : |((k : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha : |((k : ℝ) + 1)⁻¹ * deriv χ (((k : ℝ) + 1)⁻¹ * x) * g x| ≤ D * M := by
      rw [abs_mul, abs_mul]
      calc |((k : ℝ) + 1)⁻¹| * |deriv χ (((k : ℝ) + 1)⁻¹ * x)| * |g x|
          ≤ 1 * D * M := mul_le_mul (mul_le_mul hinv (hD' _) (abs_nonneg _) zero_le_one)
            (hM x) (abs_nonneg _) (mul_nonneg zero_le_one ((abs_nonneg _).trans (hD' 0)))
        _ = D * M := by ring
    have hb : |χ (((k : ℝ) + 1)⁻¹ * x) * deriv g x| ≤ |deriv g x| := by
      rw [abs_mul, abs_of_nonneg (χ.nonneg' _)]
      exact (mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)).trans_eq (one_mul _)
    have ha2 : (((k : ℝ) + 1)⁻¹ * deriv χ (((k : ℝ) + 1)⁻¹ * x) * g x) ^ 2 ≤ (D * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : (χ (((k : ℝ) + 1)⁻¹ * x) * deriv g x) ^ 2 ≤ deriv g x ^ 2 := by
      rw [← sq_abs, ← sq_abs (deriv g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (((k : ℝ) + 1)⁻¹ * deriv χ (((k : ℝ) + 1)⁻¹ * x) * g x -
      χ (((k : ℝ) + 1)⁻¹ * x) * deriv g x)]
  exact le_of_tendsto_of_tendsto' hlim_ent (hlim_en.const_mul 2)
    fun k ↦ entropy_sq_le_two_integral_deriv_sq_of_contDiff_one_hasCompactSupport
      (hu_c1 k) (hu_cs k)

private def satBump1D (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSat1D (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBump1D u

private lemma contDiff_satBump1D : ContDiff ℝ (⊤ : ℕ∞) satBump1D :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSat1D (t : ℝ) : HasDerivAt smoothSat1D (satBump1D t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBump1D.continuous.intervalIntegrable 0 t)
    (contDiff_satBump1D.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump1D.continuous.continuousAt

private lemma contDiff_smoothSat1D : ContDiff ℝ (⊤ : ℕ∞) smoothSat1D :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat1D t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat1D t).deriv] using contDiff_satBump1D⟩

private lemma satBump1D_nonneg (u : ℝ) : 0 ≤ satBump1D u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump1D_le_one (u : ℝ) : satBump1D u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothSat1D_odd (t : ℝ) : smoothSat1D (-t) = -smoothSat1D t := by
  have hev (u : ℝ) : satBump1D (-u) = satBump1D u := by
    simp only [satBump1D, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump1D) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [smoothSat1D, hcomp, intervalIntegral.integral_symm]; rfl

private lemma abs_smoothSat1D_le (t : ℝ) : |smoothSat1D t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSat1D s ∧ smoothSat1D s ≤ min s 2 := by
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBump1D_nonneg u, le_min ?_ ?_⟩
    · exact (intervalIntegral.integral_mono_on hs
        (contDiff_satBump1D.continuous.intervalIntegrable 0 s)
        intervalIntegrable_const fun u _ ↦ satBump1D_le_one u).trans_eq (by simp)
    · rcases le_or_gt s 2 with hs2 | hs2
      · exact ((intervalIntegral.integral_mono_on hs
          (contDiff_satBump1D.continuous.intervalIntegrable 0 s)
          intervalIntegrable_const fun u _ ↦ satBump1D_le_one u).trans_eq (by simp)).trans hs2
      · have hzero : ∫ u in (2 : ℝ)..s, satBump1D u = 0 := by
          rw [intervalIntegral.integral_of_le hs2.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            simp [satBump1D,
              Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
        calc smoothSat1D s
            = (∫ u in (0 : ℝ)..2, satBump1D u) + ∫ u in (2 : ℝ)..s, satBump1D u :=
              (intervalIntegral.integral_add_adjacent_intervals
                (contDiff_satBump1D.continuous.intervalIntegrable (μ := volume) 0 2)
                (contDiff_satBump1D.continuous.intervalIntegrable (μ := volume) 2 s)).symm
          _ = smoothSat1D 2 := by rw [hzero, add_zero]; rfl
          _ ≤ 2 := (intervalIntegral.integral_mono_on zero_le_two
              (contDiff_satBump1D.continuous.intervalIntegrable 0 2)
              intervalIntegrable_const fun u _ ↦ satBump1D_le_one u).trans_eq (by simp)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show smoothSat1D t = -smoothSat1D (-t) by rw [smoothSat1D_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSat1D_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat1D t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat1D s = s := by
    rw [smoothSat1D, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      have hu1 : u ≤ 1 := hu.2.trans (abs_le.mp hs1).2
      simp [satBump1D, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat1D_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private lemma abs_mul_log_le_of_le_one_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.self_sub_one_le_mul_log ha],
        (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    have hmono := mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)
    linarith

/-- Full 1D Gaussian logarithmic Sobolev inequality for `C¹` functions `φ : ℝ → ℝ`: if
`ContDiff ℝ 1 φ`, `deriv φ ∈ L²(γ)`, and `φ²`, `φ² log(φ²) ∈ L¹(γ)`, then
`(gaussianReal 0 1).entropy (φ²) ≤ 2 * ∫ (φ')² dγ`. -/
private lemma entropy_sq_le_two_integral_deriv_sq_of_contDiff_one {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hdφ : MemLp (deriv φ) 2 (gaussianReal 0 1))
    (hφ2 : Integrable (fun x ↦ φ x ^ 2) (gaussianReal 0 1))
    (hφ2log : Integrable (fun x ↦ φ x ^ 2 * Real.log (φ x ^ 2)) (gaussianReal 0 1)) :
    (gaussianReal 0 1).entropy (fun x ↦ φ x ^ 2) ≤
      2 * ∫ x, deriv φ x ^ 2 ∂gaussianReal 0 1 := by
  let g : ℕ → ℝ → ℝ := fun k x ↦ ((k : ℝ) + 1) * smoothSat1D (φ x / ((k : ℝ) + 1))
  have hg_c1 (k : ℕ) : ContDiff ℝ 1 (g k) :=
    contDiff_const.mul ((contDiff_smoothSat1D.of_le (by simp)).comp (hφ.div_const _))
  have hg_bdd (k : ℕ) (x : ℝ) : |g k x| ≤ 2 * ((k : ℝ) + 1) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hk, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSat1D_le _).trans (min_le_right _ _)) hk.le
  have hg_abs_le (k : ℕ) (x : ℝ) : |g k x| ≤ |φ x| := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hk]
    calc ((k : ℝ) + 1) * |smoothSat1D (φ x / ((k : ℝ) + 1))|
        ≤ ((k : ℝ) + 1) * |φ x / ((k : ℝ) + 1)| :=
          mul_le_mul_of_nonneg_left ((abs_smoothSat1D_le _).trans (min_le_left _ _)) hk.le
      _ = |φ x| := by rw [abs_div, abs_of_pos hk, mul_div_cancel₀ _ hk.ne']
  have hg_deriv_le (k : ℕ) (x : ℝ) : |deriv (g k) x| ≤ |deriv φ x| := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hd : HasDerivAt (g k) (satBump1D (φ x / ((k : ℝ) + 1)) * deriv φ x) x :=
      (((hasDerivAt_smoothSat1D _).comp x
        ((hφ.differentiable one_ne_zero x).hasDerivAt.div_const _)).const_mul
          ((k : ℝ) + 1)).congr_deriv (by field_simp [hk.ne'])
    rw [hd.deriv, abs_mul, abs_of_nonneg (satBump1D_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (satBump1D_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  have hgk_tend (x : ℝ) : Tendsto (fun k ↦ g k x) atTop (𝓝 (φ x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|φ x|⌉₊] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have habs : |φ x / ((k : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hkpos, div_le_one hkpos]
      linarith [(Nat.le_ceil |φ x|).trans (Nat.cast_le.mpr hk)]
    simp [g, smoothSat1D_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hkpos.ne']
  have hstep (k : ℕ) :
      (gaussianReal 0 1).entropy (fun x ↦ g k x ^ 2) ≤
        2 * ∫ x, deriv φ x ^ 2 ∂gaussianReal 0 1 := by
    have hdg_k : MemLp (deriv (g k)) 2 (gaussianReal 0 1) :=
      hdφ.norm.mono' ((hg_c1 k).continuous_deriv le_rfl).aestronglyMeasurable
        (.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using hg_deriv_le k x)
    calc (gaussianReal 0 1).entropy (fun x ↦ g k x ^ 2)
        ≤ 2 * ∫ x, deriv (g k) x ^ 2 ∂gaussianReal 0 1 :=
          entropy_sq_le_two_integral_deriv_sq_of_contDiff_one_bdd (hg_c1 k) (hg_bdd k) hdg_k
      _ ≤ 2 * ∫ x, deriv φ x ^ 2 ∂gaussianReal 0 1 :=
          mul_le_mul_of_nonneg_left (integral_mono hdg_k.integrable_sq hdφ.integrable_sq fun x ↦ by
            rw [← sq_abs, ← sq_abs (deriv φ x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_deriv_le k x) 2) zero_le_two
  have hlim_ent : Tendsto (fun k ↦ (gaussianReal 0 1).entropy (fun x ↦ g k x ^ 2)) atTop
      (𝓝 ((gaussianReal 0 1).entropy (fun x ↦ φ x ^ 2))) :=
    tendsto_entropy_gaussianReal_of_dominated
      (fun k ↦ ((hg_c1 k).continuous.pow 2).aestronglyMeasurable) hφ2
      (hφ2log.abs.add (integrable_const 1))
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (φ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le k x) 2)
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_of_le_one_add (sq_nonneg _) (by
          rw [← sq_abs, ← sq_abs (φ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le k x) 2))
      (.of_forall fun x ↦ (hgk_tend x).pow 2)
  exact le_of_tendsto hlim_ent (.of_forall hstep)

/-- **Gaussian Logarithmic Sobolev Inequality on $W^{1,2}(\gamma^{\otimes n})$**: for any
continuously differentiable function `g : (Fin n → ℝ) → ℝ` in
`MemW12GaussianPi n g (stdGaussianPi n)` such that `g(x)² log(g(x)²)` is integrable under
`stdGaussianPi n`,
`entropy (stdGaussianPi n) (fun x ↦ (g x) ^ 2) ≤ 2 * ∫ x, gradNormSq n g x ∂(stdGaussianPi n)`. -/
theorem gaussian_logSobolev_W12_pi {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MemW12GaussianPi n g (stdGaussianPi n))
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : ∀ i, Continuous (fun x ↦ partialDeriv i g x))
    (hg_log_int : Integrable (fun x ↦ (g x) ^ 2 * Real.log ((g x) ^ 2)) (stdGaussianPi n)) :
    entropy (stdGaussianPi n) (fun x ↦ (g x) ^ 2) ≤
      2 * ∫ x, gradNormSq n g x ∂(stdGaussianPi n) := by
  let μ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 1
  rw [stdGaussianPi_def] at hg hg_log_int
  have hg2_int : Integrable (fun x ↦ (g x) ^ 2) (Measure.pi μ) := hg.1.integrable_sq
  have hgrad_sq_int (i : Fin n) :
      Integrable (fun x ↦ (partialDeriv i g x) ^ 2) (Measure.pi μ) :=
    (hg.2 i).integrable_sq
  have hcoord (i : Fin n) :
      ∫ x, (gaussianReal 0 1).entropy (fun y ↦ g (Function.update x i y) ^ 2) ∂(Measure.pi μ) ≤
        2 * ∫ x, (partialDeriv i g x) ^ 2 ∂(Measure.pi μ) := by
    have hmp_upd := TauCeti.measurePreserving_update_prod_pi μ i
    have hg2_slice : ∀ᵐ x ∂(Measure.pi μ),
        Integrable (fun y ↦ g (Function.update x i y) ^ 2) (gaussianReal 0 1) :=
      (hmp_upd.integrable_comp_of_integrable hg2_int).prod_right_ae
    have hg2log_slice : ∀ᵐ x ∂(Measure.pi μ),
        Integrable (fun y ↦ g (Function.update x i y) ^ 2 *
          Real.log (g (Function.update x i y) ^ 2)) (gaussianReal 0 1) :=
      (hmp_upd.integrable_comp_of_integrable hg_log_int).prod_right_ae
    have hslice_le : ∀ᵐ x ∂(Measure.pi μ),
        (gaussianReal 0 1).entropy (fun y ↦ g (Function.update x i y) ^ 2) ≤
          2 * ∫ y, (partialDeriv i g (Function.update x i y)) ^ 2 ∂(gaussianReal 0 1) := by
      filter_upwards [hg2_slice, hg2log_slice,
        TauCeti.ae_memLp_pi_update μ i (hg.2 i)] with x hx2 hx2log hx_grad
      let φ : ℝ → ℝ := fun y ↦ g (Function.update x i y)
      have hφ_hasDeriv (y : ℝ) : HasDerivAt φ (partialDeriv i g (Function.update x i y)) y :=
        (hg_diff (Function.update x i y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_update x i y)
      have hφ_deriv : deriv φ = fun y ↦ partialDeriv i g (Function.update x i y) :=
        funext fun y ↦ (hφ_hasDeriv y).deriv
      have hφ_c1 : ContDiff ℝ 1 φ :=
        contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hφ_hasDeriv y).differentiableAt, by
          rw [hφ_deriv]
          exact (hg_grad_cont i).comp (continuous_const.update i continuous_id)⟩
      have hdφ_lp : MemLp (deriv φ) 2 (gaussianReal 0 1) := by
        rwa [hφ_deriv]
      have hlsi := entropy_sq_le_two_integral_deriv_sq_of_contDiff_one hφ_c1 hdφ_lp hx2 hx2log
      simpa only [φ, hφ_deriv] using hlsi
    have hLHS_int : Integrable
        (fun x ↦ (gaussianReal 0 1).entropy (fun y ↦ g (Function.update x i y) ^ 2))
        (Measure.pi μ) :=
      Measure.integrable_entropy_update_pi μ (fun _ ↦ sq_nonneg _) hg2_int hg_log_int i
    have hRHS_int : Integrable
        (fun x ↦ 2 * ∫ y, (partialDeriv i g (Function.update x i y)) ^ 2 ∂(gaussianReal 0 1))
        (Measure.pi μ) :=
      ((hmp_upd.integrable_comp_of_integrable (hgrad_sq_int i)).integral_prod_left).const_mul 2
    calc ∫ x, (gaussianReal 0 1).entropy (fun y ↦ g (Function.update x i y) ^ 2) ∂(Measure.pi μ)
        ≤ ∫ x, 2 * ∫ y, (partialDeriv i g (Function.update x i y)) ^ 2
            ∂(gaussianReal 0 1) ∂(Measure.pi μ) :=
          integral_mono_ae hLHS_int hRHS_int hslice_le
      _ = 2 * ∫ x, ∫ y, (partialDeriv i g (Function.update x i y)) ^ 2
            ∂(gaussianReal 0 1) ∂(Measure.pi μ) :=
          integral_const_mul 2 _
      _ = 2 * ∫ x, (partialDeriv i g x) ^ 2 ∂(Measure.pi μ) := by
          rw [TauCeti.integral_integral_update_pi μ i (hgrad_sq_int i)]
  rw [entropy_eq_measure_entropy, stdGaussianPi_def]
  calc (Measure.pi μ).entropy (fun x ↦ (g x) ^ 2)
      ≤ ∑ i : Fin n, ∫ x, (gaussianReal 0 1).entropy
          (fun y ↦ g (Function.update x i y) ^ 2) ∂(Measure.pi μ) :=
        Measure.entropy_pi_le μ (fun _ ↦ sq_nonneg _) hg2_int hg_log_int
    _ ≤ ∑ i : Fin n, 2 * ∫ x, (partialDeriv i g x) ^ 2 ∂(Measure.pi μ) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 2 * ∑ i : Fin n, ∫ x, (partialDeriv i g x) ^ 2 ∂(Measure.pi μ) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫ x, gradNormSq n g x ∂(Measure.pi μ) := by
        simp_rw [gradNormSq_def]
        rw [integral_finsetSum Finset.univ fun i _ ↦ hgrad_sq_int i]

/-! ### 6. Herbst CGF Bound and Gaussian Lipschitz Concentration -/

/-- **Herbst cumulant-generating function bound** for `L`-Lipschitz functions under the standard
Gaussian measure `stdGaussianE n`:
`log (∫ x, exp (lam * (f x - ∫ y, f y ∂(stdGaussianE n))) ∂(stdGaussianE n)) ≤ lam ^ 2 * L ^ 2 / 2`.
-/
theorem lipschitz_cgf_bound {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (lam : ℝ) :
    Real.log (∫ x, Real.exp (lam * (f x - ∫ y, f y ∂(stdGaussianE n))) ∂(stdGaussianE n)) ≤
      lam ^ 2 * (L : ℝ) ^ 2 / 2 := by
  have hsub := ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    (E := E n) hf
  have hmgf := hsub.mgf_le lam
  rw [stdGaussianE_def]
  have hpos : 0 < ∫ x, Real.exp (lam * (f x - ∫ y, f y ∂(stdGaussian (E n))))
      ∂(stdGaussian (E n)) :=
    integral_exp_pos (hsub.integrable_exp_mul lam)
  rw [Real.log_le_iff_le_exp hpos]
  simpa only [mgf, NNReal.coe_pow, mul_comm (lam ^ 2)] using hmgf

private lemma gaussian_lipschitz_one_sided {n : ℕ} {g : E n → ℝ} {L : ℝ≥0}
    (hL : 0 < L) (hg : LipschitzWith L g) {t : ℝ} (ht : 0 < t) :
    let μ := stdGaussianE n
    (μ {x | t ≤ g x - ∫ y, g y ∂μ}).toReal ≤ Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  intro μ
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  let lam : ℝ := t / (L : ℝ) ^ 2
  have hlam : 0 < lam := div_pos ht (sq_pos_of_pos hL_pos)
  have hsub := ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    (E := E n) hg
  have hint : Integrable (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂μ))) μ := by
    simpa only [μ, stdGaussianE_def] using hsub.integrable_exp_mul lam
  have hmgf : ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂μ)) ∂μ ≤
      Real.exp (lam ^ 2 * (L : ℝ) ^ 2 / 2) :=
    (Real.log_le_iff_le_exp (integral_exp_pos hint)).mp (lipschitz_cgf_bound hg lam)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x ↦ (Real.exp_pos _).le) hint (Real.exp (lam * t))
  have hmeas_le : (μ {x | t ≤ g x - ∫ y, g y ∂μ}).toReal ≤
      (μ {x | Real.exp (lam * t) ≤ Real.exp (lam * (g x - ∫ y, g y ∂μ))}).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam.le))
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
  have hdiv : (μ {x | t ≤ g x - ∫ y, g y ∂μ}).toReal ≤
      Real.exp (lam ^ 2 * (L : ℝ) ^ 2 / 2) / Real.exp (lam * t) :=
    (le_div_iff₀' hexp_pos).mpr
      ((mul_le_mul_of_nonneg_left hmeas_le hexp_pos.le).trans (hmarkov.trans hmgf))
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  dsimp [lam]; field_simp; ring

/-- **Gaussian Lipschitz Concentration** on `EuclideanSpace ℝ (Fin n)`: for any `L`-Lipschitz
function `f : EuclideanSpace ℝ (Fin n) → ℝ` (`0 < L`) and any `t > 0`,
`ℙ(|f(X) - 𝔼[f(X)]| ≥ t) ≤ 2 * exp (-t² / (2 * L²))`. -/
theorem gaussian_lipschitz_concentration {n : ℕ} {f : (EuclideanSpace ℝ (Fin n)) → ℝ} {L : ℝ≥0}
    (hL : 0 < L)
    (hf : LipschitzWith L f)
    (t : ℝ) (ht : 0 < t) :
    let μ := stdGaussianE n
    (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  intro μ
  have hneg_lip : LipschitzWith L (-f) := lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa [Pi.neg_apply, Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le_mul x y
  have hsub : {x | t ≤ |f x - ∫ y, f y ∂μ|} ⊆
      {x | t ≤ f x - ∫ y, f y ∂μ} ∪ {x | t ≤ (-f) x - ∫ y, (-f) y ∂μ} := by
    intro x hx
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hx) with hpos | hneg
    · exact Or.inl hpos
    · refine Or.inr ?_
      have hint_neg : ∫ y, (-f) y ∂μ = -(∫ y, f y ∂μ) := integral_neg f
      change t ≤ (-f) x - ∫ y, (-f) y ∂μ
      rw [Pi.neg_apply, hint_neg]
      linarith
  have hμ_le : (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal ≤
      (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal +
        (μ {x | t ≤ (-f) x - ∫ y, (-f) y ∂μ}).toReal := by
    have h1 := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
    calc (μ {x | t ≤ |f x - ∫ y, f y ∂μ|}).toReal
        ≤ (μ {x | t ≤ f x - ∫ y, f y ∂μ} + μ {x | t ≤ (-f) x - ∫ y, (-f) y ∂μ}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
      _ = (μ {x | t ≤ f x - ∫ y, f y ∂μ}).toReal +
            (μ {x | t ≤ (-f) x - ∫ y, (-f) y ∂μ}).toReal :=
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)
  linarith [gaussian_lipschitz_one_sided hL hf ht, gaussian_lipschitz_one_sided hL hneg_lip ht]

/-- **Gaussian Lipschitz Concentration on `Fin n → ℝ`** under `stdGaussianPi n`: for any function
`f : (Fin n → ℝ) → ℝ` that is `L`-Lipschitz with respect to the Euclidean `ℓ²` metric
(`f ∘ WithLp.ofLp` is `L`-Lipschitz on `E n`) and any `t ≥ 0`,
`(stdGaussianPi n {x | t ≤ |f x - ∫ y, f y ∂(stdGaussianPi n)|}).toReal ≤ 2 * exp (-t² / (2 * L²))`.
-/
theorem gaussian_lipschitz_concentration_pi {n : ℕ} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L (fun x : E n ↦ f x.ofLp))
    (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussianPi n {x | t ≤ |f x - ∫ y, f y ∂(stdGaussianPi n)|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  simpa only [stdGaussianPi_def, Measure.real] using
    ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
      (ι := Fin n) hf ht

end Papers.arxiv_2602_02285
