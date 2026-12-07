module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.Setup
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Uniform Ergodicity, Covariance Summability, and Poisson Correctors (`arxiv-2609.39144`)

Formalization of the Markov-chain consequences of uniform ergodicity in Junghoon Seo,
*Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Uniform decay of centered observables (`lem:mixing-decay`)**:
  `abs_integral_sub_le_mul_tvDist`, `norm_kernelPow_integral_le`.
- **Absolute covariance summability (`main.tex` L661--685)**:
  `GammaLag_nat_eq_integral_kernelPow`, `nuclearNorm_GammaLag_zero_le`,
  `nuclearNorm_GammaLag_le`, `nuclearNorm_GammaLag_neg_le`, `summable_nuclearNorm_GammaLag`,
  `cGamma_le`, `summable_GammaLag`, `sigmaM_eq_tsum_symm`.
- **Noise and covariance Poisson correctors (`lem:poisson`)**: `noiseCorrectorBound`,
  `noiseCorrector`, `measurable_noiseCorrector`, `norm_noiseCorrector_le`,
  `noiseCorrector_sub_kernel_eq`, `martingaleDiff`, `measurable_martingaleDiff`,
  `norm_martingaleDiff_le`, `martingaleDiff_add_sub_eq`, `condExp_martingaleDiff_eq_zero`,
  `condCovMatrix`, `condCovMatrix_eq_integral_sub`, `measurable_condCovMatrix`,
  `isSymm_condCovMatrix`, `posSemidef_condCovMatrix`, `nuclearNorm_condCovMatrix_le`,
  `condExp_martingaleDiff_outer_eq`, `integral_condCovMatrix_eq_sigmaM`, `covCorrector`,
  `measurable_covCorrector`, `nuclearNorm_covCorrector_le`, `covCorrector_sub_kernel_eq`.

## Source correspondence

- Section 1 & Section 2 (`main.tex` L55--60, L128): `\eqref{eq:long-run-covariance}`
  (`sigmaM_eq_tsum_symm`) and `\eqref{eq:Cgamma}` (`cGamma_le`).
- Section 3 (`main.tex` L228--251): `lem:poisson` (`noiseCorrector` `L232`, `condCovMatrix` `L236`,
  `covCorrector` `L238`), `\eqref{eq:D-def}` (`L235`), and `\eqref{eq:mart-cob}` (`L248--251`).
- Appendix C (`app:poisson`, `main.tex` L569--790): `lem:mixing-decay` (`L577--610`, TV bound
  `L598--602`), unlabelled absolute covariance summability lemma (`L661--685`, `L664--668`,
  `L673--675`, `L684`), and `lem:poisson` proofs (`L686--790`: `\eqref{eq:v-bound}` `L698--700`,
  `L703--718`, `\eqref{eq:D-bound-app}` `L726--728`, `L731--735`, `\eqref{eq:sigmam-C}`
  `L765--766`, `L771--785`).

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_39144

/-! ### 1. Total-Variation Integral Bound and Matrix Helpers -/

section Helpers

private lemma integrable_of_meas_bdd {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : α → E} (hf : Measurable f) {C : ℝ}
    (hb : ∀ a, ‖f a‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall hb)

private lemma norm_integral_le_of_prob {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} {C : ℝ} (hb : ∀ a, ‖f a‖ ≤ C) : ‖∫ a, f a ∂μ‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hb)

private lemma integrableOn_Ioc_measureReal_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    IntegrableOn (fun t : ℝ ↦ μ.real {a | t ≤ f a}) (Set.Ioc 0 1) volume := by
  have hanti : Antitone (fun t : ℝ ↦ μ.real {a | t ≤ f a}) := fun _ _ hst ↦
    measureReal_mono fun _ ha ↦ hst.trans ha
  refine IntegrableOn.of_bound measure_Ioc_lt_top hanti.measurable.aestronglyMeasurable
    (μ.real Set.univ) (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

private lemma integral_sub_integral_le_tvDist_of_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : α → ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ 1) :
    ∫ x, q x ∂μ - ∫ x, q x ∂ν ≤ MeasureTheory.tvDist μ ν := by
  let qpos : α → ℝ := fun x ↦ max (q x) 0
  let qneg : α → ℝ := fun x ↦ max (-q x) 0
  have hmp : Measurable qpos := hq_meas.max measurable_const
  have hmn : Measurable qneg := hq_meas.neg.max measurable_const
  have hp0 : ∀ x, 0 ≤ qpos x := fun x ↦ le_max_right _ _
  have hn0 : ∀ x, 0 ≤ qneg x := fun x ↦ le_max_right _ _
  have hp1 : ∀ x, qpos x ≤ 1 := fun x ↦ max_le (abs_le.mp (hq_bdd x)).2 zero_le_one
  have hn1 : ∀ x, qneg x ≤ 1 := fun x ↦
    max_le (neg_le.mpr (abs_le.mp (hq_bdd x)).1) zero_le_one
  have hsplit : ∀ x, q x = qpos x - qneg x := fun x ↦ by
    rcases le_total 0 (q x) with hx | hx
    · simp [qpos, qneg, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [qpos, qneg, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hint : ∀ (f : α → ℝ) (m : Measure α), [IsFiniteMeasure m] →
      Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → Integrable f m :=
    fun f m _ hm hf0 hf1 ↦ integrable_of_meas_bdd hm fun x ↦ by
      rw [Real.norm_of_nonneg (hf0 x)]; exact hf1 x
  have hintp_μ := hint qpos μ hmp hp0 hp1
  have hintp_ν := hint qpos ν hmp hp0 hp1
  have hintn_μ := hint qneg μ hmn hn0 hn1
  have hintn_ν := hint qneg ν hmn hn0 hn1
  let dp : ℝ → ℝ := fun t ↦ μ.real {a | t ≤ qpos a} - ν.real {a | t ≤ qpos a}
  let dn : ℝ → ℝ := fun t ↦ μ.real {a | t ≤ qneg a} - ν.real {a | t ≤ qneg a}
  have hint_dp : IntegrableOn dp (Set.Ioc 0 1) volume :=
    (integrableOn_Ioc_measureReal_le μ qpos).sub (integrableOn_Ioc_measureReal_le ν qpos)
  have hint_dn : IntegrableOn dn (Set.Ioc 0 1) volume :=
    (integrableOn_Ioc_measureReal_le μ qneg).sub (integrableOn_Ioc_measureReal_le ν qneg)
  have hrew : ∫ x, q x ∂μ - ∫ x, q x ∂ν = ∫ t in Set.Ioc (0 : ℝ) 1, (dp t - dn t) := by
    simp_rw [hsplit]
    have h1 := hintp_μ.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall hp0) (Eventually.of_forall hp1)
    have h2 := hintp_ν.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall hp0) (Eventually.of_forall hp1)
    have h3 := hintn_μ.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall hn0) (Eventually.of_forall hn1)
    have h4 := hintn_ν.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall hn0) (Eventually.of_forall hn1)
    rw [integral_sub hintp_μ hintn_μ, integral_sub hintp_ν hintn_ν, h1, h2, h3, h4,
      sub_sub_sub_comm, ← integral_sub (integrableOn_Ioc_measureReal_le μ qpos)
        (integrableOn_Ioc_measureReal_le ν qpos),
      ← integral_sub (integrableOn_Ioc_measureReal_le μ qneg)
        (integrableOn_Ioc_measureReal_le ν qneg)]
    exact (integral_sub hint_dp hint_dn).symm
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1, dp t - dn t ≤ MeasureTheory.tvDist μ ν := fun t _ ↦ by
    have hA : MeasurableSet {a | t ≤ qpos a} := measurableSet_le measurable_const hmp
    have hB : MeasurableSet {a | t ≤ qneg a} := measurableSet_le measurable_const hmn
    linarith [(abs_le.mp (abs_measureReal_sub_le_half_tvDist (μ := μ) (ν := ν) hA)).2,
      (abs_le.mp (abs_measureReal_sub_le_half_tvDist (μ := μ) (ν := ν) hB)).1]
  have hmono := setIntegral_mono_on (hint_dp.sub hint_dn) (integrableOn_const (by simp))
    measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
    one_mul] at hmono
  simp only [Pi.sub_apply] at hmono
  linarith

/-- Total variation bound for bounded measurable scalar integrals against probability measures:
`|∫ q dμ - ∫ q dν| ≤ B * tvDist μ ν` whenever `|q| ≤ B` everywhere. -/
theorem abs_integral_sub_le_mul_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : α → ℝ} {B : ℝ} (hq_meas : Measurable q) (hq_bdd : ∀ x, |q x| ≤ B) :
    |∫ x, q x ∂μ - ∫ x, q x ∂ν| ≤ B * MeasureTheory.tvDist μ ν := by
  have ⟨x₀⟩ := MeasureTheory.Measure.nonempty_of_neZero μ
  have hB0 : 0 ≤ B := (abs_nonneg (q x₀)).trans (hq_bdd x₀)
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · have hq0 : q = 0 := funext fun x ↦ abs_nonpos_iff.mp (hq_bdd x)
    simp [hq0]
  · let q' : α → ℝ := fun x ↦ B⁻¹ * q x
    have hq'_meas : Measurable q' := measurable_const.mul hq_meas
    have hq'_bdd : ∀ x, |q' x| ≤ 1 := fun x ↦ by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hBpos.le)]
      calc B⁻¹ * |q x| ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hq_bdd x) (by positivity)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    have hpos := integral_sub_integral_le_tvDist_of_one (μ := μ) (ν := ν) hq'_meas hq'_bdd
    have hneg := integral_sub_integral_le_tvDist_of_one (μ := μ) (ν := ν) hq'_meas.neg
      (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hq'_bdd x)
    have hlin : ∫ x, q' x ∂μ - ∫ x, q' x ∂ν = B⁻¹ * (∫ x, q x ∂μ - ∫ x, q x ∂ν) := by
      simp only [q', integral_const_mul, mul_sub]
    have hlin_neg : ∫ x, (-q') x ∂μ - ∫ x, (-q') x ∂ν =
        -(B⁻¹ * (∫ x, q x ∂μ - ∫ x, q x ∂ν)) := by
      simp only [Pi.neg_apply, integral_neg, ← hlin]; ring
    rw [hlin] at hpos; rw [hlin_neg] at hneg
    have habs : |B⁻¹ * (∫ x, q x ∂μ - ∫ x, q x ∂ν)| ≤ MeasureTheory.tvDist μ ν :=
      abs_le.mpr ⟨by linarith, hpos⟩
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hBpos.le), inv_mul_le_iff₀ hBpos] at habs
    simpa only [mul_comm B] using habs

private def traceMulCLM {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (Gᵀ * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl }

private lemma abs_traceMulCLM_le {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : ‖G‖ ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℝ) : |traceMulCLM G X| ≤ Matrix.nuclearNorm X :=
  (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G X).trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (Matrix.nuclearNorm_nonneg X)

private def matEntryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def vecEntryCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def vecMulVecRightCLM {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.vecMulVec u v
      map_add' := fun _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
      map_smul' := fun _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring }

private def vecMulVecLeftCLM {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Matrix.vecMulVec u v
      map_add' := fun _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
      map_smul' := fun _ _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring }

private lemma nuclearNorm_vecMulVec_euclidean {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix.nuclearNorm (Matrix.vecMulVec u v) = ‖u‖ * ‖v‖ := by
  rw [Matrix.nuclearNorm_vecMulVec]

private lemma measurable_vecMulVec_euclidean {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ Matrix.vecMulVec (f a) (g a) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((vecEntryCLM i).continuous.measurable.comp hf).mul
      ((vecEntryCLM j).continuous.measurable.comp hg)

private lemma integrable_vecMulVec_euclidean {α : Type*} [MeasurableSpace α] {d : ℕ}
    {μ : Measure α} [IsFiniteMeasure μ] {f g : α → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (hA : ∀ a, ‖f a‖ ≤ A) (hB : ∀ a, ‖g a‖ ≤ B) :
    Integrable (fun a ↦ Matrix.vecMulVec (f a) (g a)) μ :=
  integrable_of_meas_bdd (measurable_vecMulVec_euclidean hf hg) fun a ↦
    (Matrix.l2_opNorm_le_nuclearNorm _).trans <| by
      rw [nuclearNorm_vecMulVec_euclidean]
      exact mul_le_mul (hA a) (hB a) (norm_nonneg _) ((norm_nonneg _).trans (hA a))

private lemma nuclearNorm_integral_le_integral_nuclearNorm {d : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {F : α → Matrix (Fin d) (Fin d) ℝ}
    (hF : Integrable F μ) (hFn : Integrable (fun a ↦ Matrix.nuclearNorm (F a)) μ) :
    Matrix.nuclearNorm (∫ a, F a ∂μ) ≤ ∫ a, Matrix.nuclearNorm (F a) ∂μ := by
  obtain ⟨G, hG, hGeq⟩ := Matrix.exists_polar_factor_trace_eq (∫ a, F a ∂μ)
  rw [← hGeq]
  change traceMulCLM G (∫ a, F a ∂μ) ≤ _
  rw [← (traceMulCLM G).integral_comp_comm hF]
  exact integral_mono_ae ((traceMulCLM G).integrable_comp hF) hFn
    (Eventually.of_forall fun a ↦ (le_abs_self _).trans (abs_traceMulCLM_le hG (F a)))

private lemma condExp_fun_sub {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Ω → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω - g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω - μ[g | m] ω :=
  condExp_sub hf hg m

end Helpers

/-! ### 2. Uniform Decay of Centered Observables -/

section MixingDecay

/-- Uniform geometric decay of centered observables: if `g : Z → E` is bounded measurable into
a finite-dimensional real normed space with `∫ g dπ = 0`, then
`‖∫ u, g u ∂(P ^ k) z‖ ≤ 2 * C_Z * ρ ^ k * B` for every `k : ℕ` and `z : Z`. -/
theorem norm_kernelPow_integral_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : Z → E} (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ z, ‖g z‖ ≤ B)
    (hg_mean : ∫ z, g z ∂π = 0) (k : ℕ) (z : Z) :
    ‖∫ u, g u ∂(P ^ k) z‖ ≤ 2 * C_Z * ρ ^ k * B := by
  have ⟨z₀⟩ := MeasureTheory.Measure.nonempty_of_neZero π
  have hB0 : 0 ≤ B := (norm_nonneg (g z₀)).trans (hg_bdd z₀)
  have hCZ0 : 0 ≤ C_Z := C_Z_nonneg hnoise
  have hρ0 : 0 ≤ ρ := hnoise.hρ.1.le
  by_cases h0 : ‖∫ u, g u ∂(P ^ k) z‖ = 0
  · rw [h0]; positivity
  · obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector ℝ (∫ u, g u ∂(P ^ k) z) h0
    have hint_Pk : Integrable g ((P ^ k) z) := integrable_of_meas_bdd hg_meas hg_bdd
    have hint_pi : Integrable g π := integrable_of_meas_bdd hg_meas hg_bdd
    have hℓ_Pk : ℓ (∫ u, g u ∂(P ^ k) z) = ∫ u, ℓ (g u) ∂(P ^ k) z :=
      (ℓ.integral_comp_comm hint_Pk).symm
    have hℓ_pi : ∫ u, ℓ (g u) ∂π = 0 := by
      rw [ℓ.integral_comp_comm hint_pi, hg_mean, map_zero]
    have hℓ_bdd : ∀ u, |ℓ (g u)| ≤ B := fun u ↦ by
      calc |ℓ (g u)| = ‖ℓ (g u)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ‖ * ‖g u‖ := ℓ.le_opNorm (g u)
        _ = ‖g u‖ := by rw [hℓ_norm, one_mul]
        _ ≤ B := hg_bdd u
    have htv := abs_integral_sub_le_mul_tvDist (μ := (P ^ k) z) (ν := π)
      (ℓ.continuous.measurable.comp hg_meas) hℓ_bdd
    simp only [Function.comp_apply, hℓ_pi, sub_zero] at htv
    calc ‖∫ u, g u ∂(P ^ k) z‖
        = ℓ (∫ u, g u ∂(P ^ k) z) := by simpa using hℓ_eq.symm
      _ = ∫ u, ℓ (g u) ∂(P ^ k) z := hℓ_Pk
      _ ≤ |∫ u, ℓ (g u) ∂(P ^ k) z| := le_abs_self _
      _ ≤ B * MeasureTheory.tvDist ((P ^ k) z) π := htv
      _ ≤ B * (2 * C_Z * ρ ^ k) := mul_le_mul_of_nonneg_left (hnoise.hTV k z) hB0
      _ = 2 * C_Z * ρ ^ k * B := by ring

private lemma nuclearNorm_kernelPow_integral_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {g : Z → Matrix (Fin d) (Fin d) ℝ} (hg_meas : Measurable g) {B : ℝ}
    (hg_bdd : ∀ z, Matrix.nuclearNorm (g z) ≤ B)
    (hg_mean : ∫ z, g z ∂π = 0) (k : ℕ) (z : Z) :
    Matrix.nuclearNorm (∫ u, g u ∂(P ^ k) z) ≤ 2 * C_Z * ρ ^ k * B := by
  have ⟨z₀⟩ := MeasureTheory.Measure.nonempty_of_neZero π
  have hB0 : 0 ≤ B := (Matrix.nuclearNorm_nonneg (g z₀)).trans (hg_bdd z₀)
  have hg_op : ∀ u, ‖g u‖ ≤ B := fun u ↦ (Matrix.l2_opNorm_le_nuclearNorm _).trans (hg_bdd u)
  obtain ⟨G, hG, hGeq⟩ := Matrix.exists_polar_factor_trace_eq (∫ u, g u ∂(P ^ k) z)
  have hPk_int : Integrable g ((P ^ k) z) := integrable_of_meas_bdd hg_meas hg_op
  have hpi_int : Integrable g π := integrable_of_meas_bdd hg_meas hg_op
  have hq_meas : Measurable fun u ↦ traceMulCLM G (g u) :=
    (traceMulCLM G).continuous.measurable.comp hg_meas
  have hq_bdd : ∀ u, |traceMulCLM G (g u)| ≤ B :=
    fun u ↦ (abs_traceMulCLM_le hG (g u)).trans (hg_bdd u)
  have hq_mean : ∫ u, traceMulCLM G (g u) ∂π = 0 := by
    rw [(traceMulCLM G).integral_comp_comm hpi_int, hg_mean, map_zero]
  have htv := abs_integral_sub_le_mul_tvDist (μ := (P ^ k) z) (ν := π) hq_meas hq_bdd
  rw [hq_mean, sub_zero] at htv
  calc Matrix.nuclearNorm (∫ u, g u ∂(P ^ k) z)
      = traceMulCLM G (∫ u, g u ∂(P ^ k) z) := hGeq.symm
    _ = ∫ u, traceMulCLM G (g u) ∂(P ^ k) z := ((traceMulCLM G).integral_comp_comm hPk_int).symm
    _ ≤ |∫ u, traceMulCLM G (g u) ∂(P ^ k) z| := le_abs_self _
    _ ≤ B * MeasureTheory.tvDist ((P ^ k) z) π := htv
    _ ≤ B * (2 * C_Z * ρ ^ k) := mul_le_mul_of_nonneg_left (hnoise.hTV k z) hB0
    _ = 2 * C_Z * ρ ^ k * B := by ring

end MixingDecay

/-! ### 3. Absolute Covariance Summability -/

section CovarianceSummability

private lemma condExp_eval_add_markovChainLaw {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : Z → E} (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ z, ‖g z‖ ≤ B) (n ℓ : ℕ) :
    (TauCeti.Probability.markovChainLaw π P)[
        fun ω : ℕ → Z ↦ g (ω (n + ℓ)) | MeasureTheory.Filtration.piLE n]
      =ᵐ[TauCeti.Probability.markovChainLaw π P]
        fun ω : ℕ → Z ↦ ∫ u, g u ∂(P ^ ℓ) (ω n) := by
  have hf_int : Integrable (fun y : ℕ → Z ↦ g (y ℓ))
      (TauCeti.Probability.markovChainLaw ((P ^ n : Kernel Z Z) ∘ₘ π) P) :=
    integrable_of_meas_bdd (hg_meas.comp (measurable_pi_apply ℓ)) fun y ↦ hg_bdd (y ℓ)
  have hcond := MeasureTheory.Measure.condExp_shift_iterate_markovChainLaw π P n hf_int
  have hshift : (fun x : ℕ → Z ↦ g ((TauCeti.Probability.shift Z)^[n] x ℓ)) =
      fun x : ℕ → Z ↦ g (x (n + ℓ)) := by
    funext x; rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm ℓ n]
  have hrhs : ∀ z : Z, (∫ y : ℕ → Z, g (y ℓ) ∂TauCeti.Probability.markovChainLaw
      (Measure.dirac z) P) = ∫ u, g u ∂(P ^ ℓ) z := fun z ↦ by
    rw [← integral_map (measurable_pi_apply ℓ).aemeasurable
        hg_meas.stronglyMeasurable.aestronglyMeasurable,
      MeasureTheory.Measure.markovChainLaw_map_eval, Measure.dirac_bind (P ^ ℓ).measurable]
  rw [hshift] at hcond
  filter_upwards [hcond] with ω hω
  exact hω.trans (hrhs (ω n))

/-- Lag-`ℓ` autocovariance identity: `Γ_ℓ = ∫ z, ξ(z) (P^ℓ ξ)(z)ᵀ dπ` for `ℓ ≥ 0`. -/
theorem GammaLag_nat_eq_integral_kernelPow {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (ℓ : ℕ) :
    GammaLag P π ξ (ℓ : ℤ) =
      ∫ z, Matrix.vecMulVec (ξ z) (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) ∂π := by
  let μ := TauCeti.Probability.markovChainLaw π P
  have hb0 : 0 ≤ b := b_nonneg hnoise
  have hξ_bdd_i : ∀ (i : Fin d) (z : Z), ‖ξ z i‖ ≤ b := fun i z ↦ by
    rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans (hnoise.hξ_bdd z)
  have hξ_meas_i : ∀ i : Fin d, Measurable fun z : Z ↦ ξ z i := fun i ↦
    (vecEntryCLM i).continuous.measurable.comp hnoise.hξ_meas
  have hker_sm : StronglyMeasurable fun z : Z ↦
      (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) :=
    hnoise.hξ_meas.stronglyMeasurable.integral_kernel
  have hker_bdd : ∀ z : Z, ‖(∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d))‖ ≤ b :=
    fun z ↦ norm_integral_le_of_prob hnoise.hξ_bdd
  have houter_int : Integrable (fun ω : ℕ → Z ↦ Matrix.vecMulVec (ξ (ω 0)) (ξ (ω ℓ))) μ :=
    integrable_vecMulVec_euclidean (hnoise.hξ_meas.comp (measurable_pi_apply 0))
      (hnoise.hξ_meas.comp (measurable_pi_apply ℓ))
      (fun ω ↦ hnoise.hξ_bdd (ω 0)) (fun ω ↦ hnoise.hξ_bdd (ω ℓ))
  have hrhs_int : Integrable
      (fun z : Z ↦ Matrix.vecMulVec (ξ z)
        (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d))) π :=
    integrable_vecMulVec_euclidean hnoise.hξ_meas hker_sm.measurable hnoise.hξ_bdd hker_bdd
  rw [GammaLag_nonneg]
  ext i j
  change matEntryCLM i j (∫ ω, Matrix.vecMulVec (ξ (ω 0)) (ξ (ω ℓ)) ∂μ) =
    matEntryCLM i j (∫ z, Matrix.vecMulVec (ξ z)
      (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) ∂π)
  rw [← (matEntryCLM i j).integral_comp_comm houter_int,
    ← (matEntryCLM i j).integral_comp_comm hrhs_int]
  change ∫ ω, ξ (ω 0) i * ξ (ω ℓ) j ∂μ =
    ∫ z, ξ z i * (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) j ∂π
  have hU_sm : StronglyMeasurable[MeasureTheory.Filtration.piLE 0]
      (fun ω : ℕ → Z ↦ ξ (ω 0) i) :=
    (hξ_meas_i i).stronglyMeasurable.comp_measurable (MeasureTheory.Filtration.adapted_piLE 0)
  have hV_int : Integrable (fun ω : ℕ → Z ↦ ξ (ω ℓ) j) μ :=
    integrable_of_meas_bdd ((hξ_meas_i j).comp (measurable_pi_apply ℓ)) fun ω ↦ hξ_bdd_i j (ω ℓ)
  have hUV_int : Integrable (fun ω : ℕ → Z ↦ ξ (ω 0) i * ξ (ω ℓ) j) μ :=
    integrable_of_meas_bdd (((hξ_meas_i i).comp (measurable_pi_apply 0)).mul
      ((hξ_meas_i j).comp (measurable_pi_apply ℓ))) fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hξ_bdd_i i (ω 0))
        (by simpa [Real.norm_eq_abs] using hξ_bdd_i j (ω ℓ)) (abs_nonneg _) hb0
  have hpull : μ[fun ω : ℕ → Z ↦ ξ (ω 0) i * ξ (ω ℓ) j | MeasureTheory.Filtration.piLE 0]
      =ᵐ[μ] fun ω : ℕ → Z ↦ ξ (ω 0) i *
        μ[fun ω : ℕ → Z ↦ ξ (ω ℓ) j | MeasureTheory.Filtration.piLE 0] ω :=
    condExp_mul_of_stronglyMeasurable_left (m := MeasureTheory.Filtration.piLE 0)
      hU_sm hUV_int hV_int
  have hcond_j := condExp_eval_add_markovChainLaw P π (hξ_meas_i j) (hξ_bdd_i j) 0 ℓ
  simp only [Nat.zero_add] at hcond_j
  have htower : ∫ ω, ξ (ω 0) i * ξ (ω ℓ) j ∂μ =
      ∫ ω, ξ (ω 0) i * (∫ u, ξ u j ∂(P ^ ℓ) (ω 0)) ∂μ := by
    rw [← integral_condExp (μ := μ) (m := MeasureTheory.Filtration.piLE 0)
      (MeasureTheory.Filtration.le _ 0)]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hcond_j] with ω hp hc
    change μ[fun ω ↦ ξ (ω 0) i * ξ (ω ℓ) j | MeasureTheory.Filtration.piLE 0] ω = _
    rw [hp]
    exact congrArg (ξ (ω 0) i * ·) hc
  have hvec_j : ∀ z : Z, (∫ u, ξ u j ∂(P ^ ℓ) z) =
      (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) j := fun z ↦
    (vecEntryCLM j).integral_comp_comm
      (integrable_of_meas_bdd (μ := (P ^ ℓ) z) hnoise.hξ_meas hnoise.hξ_bdd)
  have hm : AEStronglyMeasurable (fun z : Z ↦
        ξ z i * (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) j)
      (μ.map (fun ω : ℕ → Z ↦ ω 0)) :=
    ((hξ_meas_i i).mul ((vecEntryCLM j).continuous.measurable.comp
      hker_sm.measurable)).aestronglyMeasurable
  rw [htower]
  simp_rw [hvec_j]
  calc ∫ ω, ξ (ω 0) i * (∫ u, ξ u ∂(P ^ ℓ) (ω 0) : EuclideanSpace ℝ (Fin d)) j ∂μ
      = ∫ z, ξ z i * (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) j
          ∂(μ.map (fun ω : ℕ → Z ↦ ω 0)) :=
        (integral_map (φ := fun ω : ℕ → Z ↦ ω 0) (measurable_pi_apply 0).aemeasurable hm).symm
    _ = ∫ z, ξ z i * (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) j ∂π := by
        rw [TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- Lag-`0` nuclear norm bound: `‖Γ_0‖_* ≤ b^2`. -/
theorem nuclearNorm_GammaLag_zero_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Matrix.nuclearNorm (GammaLag P π ξ 0) ≤ b ^ 2 := by
  have h0 := GammaLag_nat_eq_integral_kernelPow hnoise 0
  simp only [Nat.cast_zero, pow_zero, Kernel.one_def, Kernel.id_apply] at h0
  have hdir : ∀ z : Z, (∫ u, ξ u ∂Measure.dirac z : EuclideanSpace ℝ (Fin d)) = ξ z := fun z ↦
    integral_dirac' _ _ hnoise.hξ_meas.stronglyMeasurable
  simp_rw [hdir] at h0
  rw [h0]
  have hint_mat := integrable_vecMulVec_euclidean (μ := π) hnoise.hξ_meas hnoise.hξ_meas
    hnoise.hξ_bdd hnoise.hξ_bdd
  have hint_norm : Integrable (fun z ↦ Matrix.nuclearNorm (Matrix.vecMulVec (ξ z) (ξ z))) π :=
    integrable_of_meas_bdd (C := b ^ 2)
      (Matrix.continuous_nuclearNorm.measurable.comp
        (measurable_vecMulVec_euclidean hnoise.hξ_meas hnoise.hξ_meas))
      fun z ↦ by
        rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg _), nuclearNorm_vecMulVec_euclidean]
        nlinarith [hnoise.hξ_bdd z, norm_nonneg (ξ z)]
  calc Matrix.nuclearNorm (∫ z, Matrix.vecMulVec (ξ z) (ξ z) ∂π)
      ≤ ∫ z, Matrix.nuclearNorm (Matrix.vecMulVec (ξ z) (ξ z)) ∂π :=
        nuclearNorm_integral_le_integral_nuclearNorm π hint_mat hint_norm
    _ ≤ ∫ _ : Z, b ^ 2 ∂π :=
        integral_mono_ae hint_norm (integrable_const _) (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [nuclearNorm_vecMulVec_euclidean]
          nlinarith [hnoise.hξ_bdd z, norm_nonneg (ξ z)])
    _ = b ^ 2 := by simp

private lemma nuclearNorm_GammaLag_nat_le_all {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (ℓ : ℕ) :
    Matrix.nuclearNorm (GammaLag P π ξ (ℓ : ℤ)) ≤ 2 * b ^ 2 * C_Z * ρ ^ ℓ := by
  have hb0 : 0 ≤ b := b_nonneg hnoise
  rw [GammaLag_nat_eq_integral_kernelPow hnoise ℓ]
  have hker_sm : StronglyMeasurable fun z : Z ↦
      (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) :=
    hnoise.hξ_meas.stronglyMeasurable.integral_kernel
  have hker_bdd : ∀ z : Z, ‖(∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d))‖ ≤ b :=
    fun z ↦ norm_integral_le_of_prob hnoise.hξ_bdd
  have hint_mat := integrable_vecMulVec_euclidean (μ := π) hnoise.hξ_meas hker_sm.measurable
    hnoise.hξ_bdd hker_bdd
  have hpt : ∀ z : Z, Matrix.nuclearNorm (Matrix.vecMulVec (ξ z)
        (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d))) ≤ 2 * b ^ 2 * C_Z * ρ ^ ℓ := fun z ↦ by
    rw [nuclearNorm_vecMulVec_euclidean]
    calc ‖ξ z‖ * ‖(∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d))‖
        ≤ b * (2 * C_Z * ρ ^ ℓ * b) := mul_le_mul (hnoise.hξ_bdd z)
          (norm_kernelPow_integral_le hnoise hnoise.hξ_meas hnoise.hξ_bdd hnoise.hξ_mean ℓ z)
          (norm_nonneg _) hb0
      _ = 2 * b ^ 2 * C_Z * ρ ^ ℓ := by ring
  have hint : Integrable (fun z ↦ Matrix.nuclearNorm (Matrix.vecMulVec (ξ z)
      (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)))) π :=
    integrable_of_meas_bdd
      (Matrix.continuous_nuclearNorm.measurable.comp
        (measurable_vecMulVec_euclidean hnoise.hξ_meas hker_sm.measurable))
      fun z ↦ by rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg _)]; exact hpt z
  calc Matrix.nuclearNorm (∫ z, Matrix.vecMulVec (ξ z)
        (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d)) ∂π)
      ≤ ∫ z, Matrix.nuclearNorm (Matrix.vecMulVec (ξ z)
          (∫ u, ξ u ∂(P ^ ℓ) z : EuclideanSpace ℝ (Fin d))) ∂π :=
        nuclearNorm_integral_le_integral_nuclearNorm π hint_mat hint
    _ ≤ ∫ _ : Z, 2 * b ^ 2 * C_Z * ρ ^ ℓ ∂π :=
        integral_mono_ae hint (integrable_const _) (Eventually.of_forall hpt)
    _ = 2 * b ^ 2 * C_Z * ρ ^ ℓ := by simp

/-- Geometric nuclear-norm bound for positive-lag autocovariance matrices:
`‖Γ_ℓ‖_* ≤ 2 b^2 C_Z ρ^ℓ` for `ℓ ≥ 1`. -/
theorem nuclearNorm_GammaLag_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {ℓ : ℕ} (_ : 1 ≤ ℓ) :
    Matrix.nuclearNorm (GammaLag P π ξ (ℓ : ℤ)) ≤ 2 * b ^ 2 * C_Z * ρ ^ ℓ :=
  nuclearNorm_GammaLag_nat_le_all hnoise ℓ

/-- Geometric nuclear-norm bound for negative-lag autocovariance matrices:
`‖Γ_{-ℓ}‖_* ≤ 2 b^2 C_Z ρ^ℓ` for `ℓ ≥ 1`. -/
theorem nuclearNorm_GammaLag_neg_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Matrix.nuclearNorm (GammaLag P π ξ (-(ℓ : ℤ))) ≤ 2 * b ^ 2 * C_Z * ρ ^ ℓ := by
  rw [GammaLag_neg P π ξ hnoise (ℓ : ℤ), Matrix.nuclearNorm_transpose]
  exact nuclearNorm_GammaLag_le hnoise hℓ

/-- Absolute nuclear-norm summability of the autocovariance sequence `Γ_ℓ` over `ℤ`. -/
theorem summable_nuclearNorm_GammaLag {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Summable fun ℓ : ℤ ↦ Matrix.nuclearNorm (GammaLag P π ξ ℓ) := by
  have hgeom : Summable fun ℓ : ℕ ↦ (2 * b ^ 2 * C_Z) * ρ ^ ℓ :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  have hnat : Summable fun ℓ : ℕ ↦ Matrix.nuclearNorm (GammaLag P π ξ (ℓ : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Matrix.nuclearNorm_nonneg _)
      (fun ℓ ↦ by simpa [mul_assoc] using nuclearNorm_GammaLag_nat_le_all hnoise ℓ) hgeom
  have hneg : Summable fun ℓ : ℕ ↦ Matrix.nuclearNorm (GammaLag P π ξ (-(ℓ : ℤ))) := by
    simpa only [GammaLag_neg P π ξ hnoise, Matrix.nuclearNorm_transpose] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩

/-- Explicit geometric bound on `C_Γ = ∑_{ℓ ∈ ℤ} ‖Γ_ℓ‖_*` depending only on `b, C_Z, ρ`:
`C_Γ ≤ b^2 + 4 b^2 C_Z ρ / (1 - ρ)`. -/
theorem cGamma_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    cGamma P π ξ ≤ b ^ 2 + 4 * b ^ 2 * C_Z * ρ / (1 - ρ) := by
  let f : ℕ → ℝ := fun ℓ ↦ Matrix.nuclearNorm (GammaLag P π ξ ((ℓ : ℤ) + 1))
  let g : ℕ → ℝ := fun ℓ ↦ Matrix.nuclearNorm (GammaLag P π ξ (-((ℓ : ℤ) + 1)))
  have hsum := summable_nuclearNorm_GammaLag hnoise
  have hpos : Summable f := by
    simpa [f, Int.natCast_add] using
      (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hsum).1
  have hneg : Summable g := by
    simpa [g, Int.natCast_add] using
      (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hsum).2
  have hpos_neg : Summable fun ℓ : ℕ ↦ f ℓ + g ℓ := hpos.add hneg
  have hgeom : Summable fun ℓ : ℕ ↦ (4 * b ^ 2 * C_Z * ρ) * ρ ^ ℓ :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  have hterm : ∀ ℓ : ℕ, f ℓ + g ℓ ≤ (4 * b ^ 2 * C_Z * ρ) * ρ ^ ℓ := fun ℓ ↦ by
    have h1 := nuclearNorm_GammaLag_le hnoise (Nat.le_add_left 1 ℓ)
    have h2 := nuclearNorm_GammaLag_neg_le hnoise (Nat.le_add_left 1 ℓ)
    simp only [Int.natCast_add, Int.natCast_one] at h1 h2
    calc f ℓ + g ℓ
        ≤ 2 * b ^ 2 * C_Z * ρ ^ (ℓ + 1) + 2 * b ^ 2 * C_Z * ρ ^ (ℓ + 1) := add_le_add h1 h2
      _ = (4 * b ^ 2 * C_Z * ρ) * ρ ^ ℓ := by rw [pow_succ']; ring
  have htsum_tail : ∑' ℓ : ℕ, (f ℓ + g ℓ) ≤ 4 * b ^ 2 * C_Z * ρ / (1 - ρ) := by
    calc ∑' ℓ : ℕ, (f ℓ + g ℓ)
        ≤ ∑' ℓ : ℕ, (4 * b ^ 2 * C_Z * ρ) * ρ ^ ℓ := hpos_neg.tsum_le_tsum hterm hgeom
      _ = (4 * b ^ 2 * C_Z * ρ) * (1 - ρ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2]
      _ = 4 * b ^ 2 * C_Z * ρ / (1 - ρ) := (div_eq_mul_inv _ _).symm
  have hre : cGamma P π ξ = Matrix.nuclearNorm (GammaLag P π ξ 0) + ∑' ℓ : ℕ, (f ℓ + g ℓ) := by
    calc cGamma P π ξ
        = ∑' ℓ : ℤ, Matrix.nuclearNorm (GammaLag P π ξ ℓ) := cGamma_def P π ξ
      _ = (∑' ℓ : ℕ, f ℓ) + Matrix.nuclearNorm (GammaLag P π ξ 0) + ∑' ℓ : ℕ, g ℓ :=
          tsum_of_add_one_of_neg_add_one hpos hneg
      _ = Matrix.nuclearNorm (GammaLag P π ξ 0) + ((∑' ℓ : ℕ, f ℓ) + ∑' ℓ : ℕ, g ℓ) := by
          rw [add_right_comm, add_comm _ (Matrix.nuclearNorm (GammaLag P π ξ 0))]
      _ = Matrix.nuclearNorm (GammaLag P π ξ 0) + ∑' ℓ : ℕ, (f ℓ + g ℓ) := by
          rw [← hpos.tsum_add hneg]
  rw [hre]
  exact add_le_add (nuclearNorm_GammaLag_zero_le hnoise) htsum_tail

/-- Unconditional summability of the autocovariance matrices `Γ_ℓ` over `ℤ`. -/
theorem summable_GammaLag {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Summable fun ℓ : ℤ ↦ GammaLag P π ξ ℓ :=
  Summable.of_norm_bounded (summable_nuclearNorm_GammaLag hnoise)
    fun ℓ ↦ Matrix.l2_opNorm_le_nuclearNorm (GammaLag P π ξ ℓ)

/-- Symmetric series identity for the long-run covariance:
`Σ_M = Γ_0 + ∑_{ℓ ≥ 0} (Γ_{ℓ+1} + Γ_{ℓ+1}ᵀ)`. -/
theorem sigmaM_eq_tsum_symm {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    sigmaM P π ξ =
      GammaLag P π ξ 0 + ∑' ℓ : ℕ, (GammaLag P π ξ (ℓ + 1) + (GammaLag P π ξ (ℓ + 1))ᵀ) := by
  have hsum := summable_GammaLag hnoise
  have hpos : Summable fun ℓ : ℕ ↦ GammaLag P π ξ ((ℓ : ℤ) + 1) := by
    simpa [Int.natCast_add] using (summable_nat_add_iff 1).mpr
      (summable_int_iff_summable_nat_and_neg.mp hsum).1
  have hneg : Summable fun ℓ : ℕ ↦ GammaLag P π ξ (-((ℓ : ℤ) + 1)) := by
    simpa [Int.natCast_add] using (summable_nat_add_iff 1).mpr
      (summable_int_iff_summable_nat_and_neg.mp hsum).2
  rw [sigmaM_def, tsum_of_add_one_of_neg_add_one hpos hneg,
    add_right_comm _ (GammaLag P π ξ 0), add_comm _ (GammaLag P π ξ 0), ← hpos.tsum_add hneg]
  congr 1
  refine tsum_congr fun ℓ ↦ ?_
  rw [GammaLag_neg P π ξ hnoise ((ℓ : ℤ) + 1)]

end CovarianceSummability

/-! ### 4. Noise and Covariance Poisson Correctors -/

section PoissonEquations

private lemma measurable_poissonSeries {Z E : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : Z → E} (hg_meas : Measurable g)
    (hsum : ∀ z : Z, Summable fun j : ℕ ↦ ∫ u, g u ∂(P ^ j) z) :
    Measurable fun z : Z ↦ ∑' j : ℕ, ∫ u, g u ∂(P ^ j) z := by
  have hterm : ∀ j : ℕ, Measurable fun z : Z ↦ ∫ u, g u ∂(P ^ j) z := fun j ↦
    hg_meas.stronglyMeasurable.integral_kernel.measurable
  exact measurable_of_tendsto_metrizable
    (f := fun N z ↦ ∑ j ∈ Finset.range N, ∫ u, g u ∂(P ^ j) z)
    (fun N ↦ Finset.measurable_sum _ fun j _ ↦ hterm j)
    (tendsto_pi_nhds.mpr fun z ↦ (hsum z).hasSum.tendsto_sum_nat)

private lemma poissonSeries_sub_kernel_eq {Z E : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : Z → E} (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ u, ‖g u‖ ≤ B)
    (M : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdec : ∀ j z, ‖∫ u, g u ∂(P ^ j) z‖ ≤ M * ρ ^ j)
    (hsum : ∀ z, Summable fun j : ℕ ↦ ∫ u, g u ∂(P ^ j) z) (z : Z) :
    (∑' j : ℕ, ∫ u, g u ∂(P ^ j) z) -
        ∫ u, (∑' j : ℕ, ∫ w, g w ∂(P ^ j) u) ∂P z = g z := by
  let F : ℕ → Z → E := fun j u ↦ ∫ w, g w ∂(P ^ j) u
  have hF_meas : ∀ j : ℕ, Measurable (F j) := fun j ↦
    hg_meas.stronglyMeasurable.integral_kernel.measurable
  have hF_int : ∀ j : ℕ, Integrable (F j) (P z) := fun j ↦
    integrable_of_meas_bdd (hF_meas j) (hdec j)
  have hgeom : Summable fun j : ℕ ↦ M * ρ ^ j :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hF_sum_norm : Summable fun j : ℕ ↦ ∫ u, ‖F j u‖ ∂P z :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ by
        calc ∫ u, ‖F j u‖ ∂P z ≤ ∫ _ : Z, M * ρ ^ j ∂P z :=
              integral_mono_ae (hF_int j).norm (integrable_const _)
                (Eventually.of_forall (hdec j))
          _ = M * ρ ^ j := by simp) hgeom
  have hint_swap : ∫ u, (∑' j : ℕ, F j u) ∂P z = ∑' j : ℕ, ∫ u, F j u ∂P z :=
    (integral_tsum_of_summable_integral_norm hF_int hF_sum_norm).symm
  have hkern_step : ∀ j : ℕ, ∫ u, F j u ∂P z = ∫ u, g u ∂(P ^ (j + 1)) z := fun j ↦ by
    have hint_g : Integrable g (((P ^ j) ∘ₖ P) z) := integrable_of_meas_bdd hg_meas hg_bdd
    have hcomp := Kernel.integral_comp hint_g
    have hpow : ((P ^ j) ∘ₖ P) = P ^ (j + 1) := by rw [pow_succ]; rfl
    simpa only [F, hpow] using hcomp.symm
  have hF0 : ∫ u, g u ∂(P ^ 0) z = g z := by
    simp [pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' _ _ hg_meas.stronglyMeasurable]
  rw [hint_swap]
  simp_rw [hkern_step]
  rw [(hsum z).tsum_eq_zero_add, hF0, add_sub_cancel_right]

/-- Uniform bound constant `v_V = 2 b C_Z / (1 - ρ)` for the noise Poisson corrector `V`. -/
def noiseCorrectorBound (b C_Z ρ : ℝ) : ℝ := 2 * b * C_Z / (1 - ρ)

theorem noiseCorrectorBound_def (b C_Z ρ : ℝ) :
    noiseCorrectorBound b C_Z ρ = 2 * b * C_Z / (1 - ρ) := by
  unfold noiseCorrectorBound; rfl

theorem noiseCorrectorBound_nonneg {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    0 ≤ noiseCorrectorBound b C_Z ρ := by
  have hb0 : 0 ≤ b := b_nonneg hnoise
  have hCZ0 : 0 ≤ C_Z := C_Z_nonneg hnoise
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hnoise.hρ.2
  rw [noiseCorrectorBound_def]
  positivity

/-- First Poisson corrector `V(z) = ∑_{j ≥ 0} (P^j ξ)(z)`. -/
def noiseCorrector {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (z : Z) :
    EuclideanSpace ℝ (Fin d) :=
  ∑' j : ℕ, ∫ u, ξ u ∂(P ^ j) z

theorem noiseCorrector_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    noiseCorrector P ξ = fun z ↦ ∑' j : ℕ, ∫ u, ξ u ∂(P ^ j) z := by
  unfold noiseCorrector; rfl

@[simp]
theorem noiseCorrector_apply {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (z : Z) :
    noiseCorrector P ξ z = ∑' j : ℕ, ∫ u, ξ u ∂(P ^ j) z := by
  unfold noiseCorrector; rfl

private lemma summable_noiseCorrector_terms {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    Summable fun j : ℕ ↦ ∫ u, ξ u ∂(P ^ j) z := by
  have hgeom : Summable fun j : ℕ ↦ (2 * C_Z * b) * ρ ^ j :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  calc ‖∫ u, ξ u ∂(P ^ j) z‖ ≤ 2 * C_Z * ρ ^ j * b :=
        norm_kernelPow_integral_le hnoise hnoise.hξ_meas hnoise.hξ_bdd hnoise.hξ_mean j z
    _ = (2 * C_Z * b) * ρ ^ j := by ring

/-- Measurability of the noise Poisson corrector `V : Z → ℝ^d`. -/
theorem measurable_noiseCorrector {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Measurable (noiseCorrector P ξ) := by
  rw [noiseCorrector_def]
  exact measurable_poissonSeries hnoise.hξ_meas (summable_noiseCorrector_terms hnoise)

/-- Uniform norm bound `‖V(z)‖ ≤ v_V = 2 b C_Z / (1 - ρ)`. -/
theorem norm_noiseCorrector_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    ‖noiseCorrector P ξ z‖ ≤ noiseCorrectorBound b C_Z ρ := by
  have hgeom : Summable fun j : ℕ ↦ (2 * C_Z * b) * ρ ^ j :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  have hnorm_sum : Summable fun j : ℕ ↦ ‖∫ u, ξ u ∂(P ^ j) z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (norm_kernelPow_integral_le hnoise hnoise.hξ_meas hnoise.hξ_bdd
        hnoise.hξ_mean j z).trans_eq (by ring)) hgeom
  rw [noiseCorrector_apply, noiseCorrectorBound_def]
  calc ‖∑' j : ℕ, ∫ u, ξ u ∂(P ^ j) z‖
      ≤ ∑' j : ℕ, ‖∫ u, ξ u ∂(P ^ j) z‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, (2 * C_Z * b) * ρ ^ j :=
        hnorm_sum.tsum_le_tsum (fun j ↦ (norm_kernelPow_integral_le hnoise hnoise.hξ_meas
          hnoise.hξ_bdd hnoise.hξ_mean j z).trans_eq (by ring)) hgeom
    _ = 2 * b * C_Z / (1 - ρ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2, div_eq_mul_inv]
        ring

/-- First Poisson equation `V(z) - (PV)(z) = ξ(z)`. -/
theorem noiseCorrector_sub_kernel_eq {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    noiseCorrector P ξ z - ∫ u, noiseCorrector P ξ u ∂P z = ξ z := by
  simp only [noiseCorrector_apply]
  exact poissonSeries_sub_kernel_eq hnoise.hξ_meas hnoise.hξ_bdd (2 * C_Z * b)
    hnoise.hρ.1.le hnoise.hρ.2 (fun j u ↦
      (norm_kernelPow_integral_le hnoise hnoise.hξ_meas hnoise.hξ_bdd
        hnoise.hξ_mean j u).trans_eq (by ring))
    (summable_noiseCorrector_terms hnoise) z

/-- Martingale difference increment `D_{k+1} = V(Z_{k+1}) - PV(Z_k)`. -/
def martingaleDiff {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  noiseCorrector P ξ (ω (k + 1)) - ∫ u, noiseCorrector P ξ u ∂P (ω k)

theorem martingaleDiff_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) (k : ℕ) :
    martingaleDiff P ξ ω k =
      noiseCorrector P ξ (ω (k + 1)) - ∫ u, noiseCorrector P ξ u ∂P (ω k) := by
  unfold martingaleDiff; rfl

@[simp]
theorem martingaleDiff_apply {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Z) (k : ℕ) :
    martingaleDiff P ξ ω k =
      noiseCorrector P ξ (ω (k + 1)) - ∫ u, noiseCorrector P ξ u ∂P (ω k) := by
  unfold martingaleDiff; rfl

/-- Measurability of `ω ↦ D_{k+1}(ω)` on path space `ℕ → Z`. -/
theorem measurable_martingaleDiff {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (k : ℕ) :
    Measurable fun ω : ℕ → Z ↦ martingaleDiff P ξ ω k := by
  have hV := measurable_noiseCorrector hnoise
  have hPV : Measurable fun z : Z ↦ ∫ u, noiseCorrector P ξ u ∂P z :=
    hV.stronglyMeasurable.integral_kernel.measurable
  exact (hV.comp (measurable_pi_apply (k + 1))).sub (hPV.comp (measurable_pi_apply k))

/-- Uniform increment bound `‖D_{k+1}‖ ≤ 2 v_V`. -/
theorem norm_martingaleDiff_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (ω : ℕ → Z) (k : ℕ) :
    ‖martingaleDiff P ξ ω k‖ ≤ 2 * noiseCorrectorBound b C_Z ρ := by
  have hPV := norm_integral_le_of_prob (μ := P (ω k)) (norm_noiseCorrector_le hnoise)
  rw [martingaleDiff_apply]
  calc ‖noiseCorrector P ξ (ω (k + 1)) - ∫ u, noiseCorrector P ξ u ∂P (ω k)‖
      ≤ ‖noiseCorrector P ξ (ω (k + 1))‖ + ‖∫ u, noiseCorrector P ξ u ∂P (ω k)‖ :=
        norm_sub_le _ _
    _ ≤ noiseCorrectorBound b C_Z ρ + noiseCorrectorBound b C_Z ρ :=
        add_le_add (norm_noiseCorrector_le hnoise (ω (k + 1))) hPV
    _ = 2 * noiseCorrectorBound b C_Z ρ := by ring

/-- Exact coboundary identity `ξ(Z_k) = D_{k+1} + V(Z_k) - V(Z_{k+1})`. -/
theorem martingaleDiff_add_sub_eq {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (ω : ℕ → Z) (k : ℕ) :
    ξ (ω k) =
      martingaleDiff P ξ ω k + noiseCorrector P ξ (ω k) - noiseCorrector P ξ (ω (k + 1)) := by
  rw [martingaleDiff_apply, ← noiseCorrector_sub_kernel_eq hnoise (ω k)]
  abel

/-- Martingale difference property `𝔼[D_{k+1} | ℱ_k] = 0`. -/
theorem condExp_martingaleDiff_eq_zero {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw π P)[
        fun ω ↦ martingaleDiff P ξ ω k | MeasureTheory.Filtration.piLE k]
      =ᵐ[TauCeti.Probability.markovChainLaw π P] 0 := by
  let μ := TauCeti.Probability.markovChainLaw π P
  have hV_meas := measurable_noiseCorrector hnoise
  have hV_bdd := norm_noiseCorrector_le hnoise
  have hPV_sm : StronglyMeasurable fun z : Z ↦ ∫ u, noiseCorrector P ξ u ∂P z :=
    hV_meas.stronglyMeasurable.integral_kernel
  have hPV_bdd : ∀ z : Z, ‖∫ u, noiseCorrector P ξ u ∂P z‖ ≤ noiseCorrectorBound b C_Z ρ :=
    fun z ↦ norm_integral_le_of_prob hV_bdd
  have h1 : μ[fun ω ↦ noiseCorrector P ξ (ω (k + 1)) | MeasureTheory.Filtration.piLE k]
      =ᵐ[μ] fun ω ↦ ∫ u, noiseCorrector P ξ u ∂P (ω k) := by
    simpa only [pow_one] using condExp_eval_add_markovChainLaw P π hV_meas hV_bdd k 1
  have hV_int : Integrable (fun ω ↦ noiseCorrector P ξ (ω (k + 1))) μ :=
    integrable_of_meas_bdd (hV_meas.comp (measurable_pi_apply (k + 1))) fun ω ↦ hV_bdd (ω (k + 1))
  have hPV_pi : StronglyMeasurable[MeasureTheory.Filtration.piLE k]
      (fun ω : ℕ → Z ↦ ∫ u, noiseCorrector P ξ u ∂P (ω k)) :=
    hPV_sm.comp_measurable (MeasureTheory.Filtration.adapted_piLE k)
  have hPV_int : Integrable (fun ω : ℕ → Z ↦ ∫ u, noiseCorrector P ξ u ∂P (ω k)) μ :=
    integrable_of_meas_bdd (hPV_sm.measurable.comp (measurable_pi_apply k)) fun ω ↦ hPV_bdd (ω k)
  have h2 : μ[fun ω : ℕ → Z ↦ ∫ u, noiseCorrector P ξ u ∂P (ω k) |
        MeasureTheory.Filtration.piLE k] =ᵐ[μ]
      fun ω : ℕ → Z ↦ ∫ u, noiseCorrector P ξ u ∂P (ω k) :=
    EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (MeasureTheory.Filtration.le _ k) hPV_pi hPV_int)
  have hsub := condExp_fun_sub (m := MeasureTheory.Filtration.piLE k) hV_int hPV_int
  have hmd : (fun ω ↦ martingaleDiff P ξ ω k) =
      fun ω ↦ noiseCorrector P ξ (ω (k + 1)) - ∫ u, noiseCorrector P ξ u ∂P (ω k) := by
    funext ω; exact martingaleDiff_apply P ξ ω k
  rw [hmd]
  filter_upwards [hsub, h1, h2] with ω hs ha hb
  simp only [Pi.zero_apply] at hs ha hb ⊢
  rw [hs, ha, hb, sub_self]

/-- Conditional covariance matrix `𝒞(z) = P(VVᵀ)(z) - (PV)(z)(PV)(z)ᵀ`. -/
def condCovMatrix {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (z : Z) :
    Matrix (Fin d) (Fin d) ℝ :=
  (∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z) -
    Matrix.vecMulVec (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))
      (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))

theorem condCovMatrix_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    condCovMatrix P ξ = fun z ↦
      (∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z) -
        Matrix.vecMulVec (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))
          (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) := by
  unfold condCovMatrix; rfl

@[simp]
theorem condCovMatrix_apply {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (z : Z) :
    condCovMatrix P ξ z =
      (∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z) -
        Matrix.vecMulVec (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))
          (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) := by
  unfold condCovMatrix; rfl

/-- Centered integral representation `𝒞(z) = ∫ (V(u) - PV(z))(V(u) - PV(z))ᵀ P(z, du)`. -/
theorem condCovMatrix_eq_integral_sub {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    condCovMatrix P ξ z =
      ∫ u, Matrix.vecMulVec
        (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)
        (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z) ∂P z := by
  have hV_meas := measurable_noiseCorrector hnoise
  have hV_bdd := norm_noiseCorrector_le hnoise
  have hV_int : Integrable (noiseCorrector P ξ) (P z) := integrable_of_meas_bdd hV_meas hV_bdd
  have hVV_int : Integrable
      (fun u ↦ Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u)) (P z) :=
    integrable_vecMulVec_euclidean hV_meas hV_meas hV_bdd hV_bdd
  let m : EuclideanSpace ℝ (Fin d) := ∫ w, noiseCorrector P ξ w ∂P z
  have hVm_int : Integrable (fun u ↦ Matrix.vecMulVec (noiseCorrector P ξ u) m) (P z) :=
    (vecMulVecLeftCLM m).integrable_comp hV_int
  have hmV_int : Integrable (fun u ↦ Matrix.vecMulVec m (noiseCorrector P ξ u)) (P z) :=
    (vecMulVecRightCLM m).integrable_comp hV_int
  have hmm_int : Integrable (fun _ : Z ↦ Matrix.vecMulVec m m) (P z) := integrable_const _
  have h12 : Integrable (fun u ↦
      Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) -
        Matrix.vecMulVec (noiseCorrector P ξ u) m) (P z) := hVV_int.sub hVm_int
  have h34 : Integrable (fun u ↦
      Matrix.vecMulVec m (noiseCorrector P ξ u) - Matrix.vecMulVec m m) (P z) :=
    hmV_int.sub hmm_int
  have hVm_eq : ∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) m ∂P z = Matrix.vecMulVec m m :=
    (vecMulVecLeftCLM m).integral_comp_comm hV_int
  have hmV_eq : ∫ u, Matrix.vecMulVec m (noiseCorrector P ξ u) ∂P z = Matrix.vecMulVec m m :=
    (vecMulVecRightCLM m).integral_comp_comm hV_int
  have hmm_eq : ∫ _ : Z, Matrix.vecMulVec m m ∂P z = Matrix.vecMulVec m m := by simp
  have hexpand : ∀ u : Z,
      Matrix.vecMulVec (noiseCorrector P ξ u - m) (noiseCorrector P ξ u - m) =
        (Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) -
          Matrix.vecMulVec (noiseCorrector P ξ u) m) -
          (Matrix.vecMulVec m (noiseCorrector P ξ u) - Matrix.vecMulVec m m) := fun u ↦ by
    ext i j; simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, PiLp.sub_apply]; ring
  rw [integral_congr_ae (Eventually.of_forall hexpand),
    integral_sub h12 h34, integral_sub hVV_int hVm_int, integral_sub hmV_int hmm_int,
    hVm_eq, hmV_eq, hmm_eq, sub_self, sub_zero, condCovMatrix_apply]

/-- Measurability of `z ↦ 𝒞(z)`. -/
theorem measurable_condCovMatrix {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Measurable (condCovMatrix P ξ) := by
  have hV := measurable_noiseCorrector hnoise
  have hVV := measurable_vecMulVec_euclidean hV hV
  have hPV : Measurable fun z : Z ↦ (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) :=
    hV.stronglyMeasurable.integral_kernel.measurable
  have hPVV : Measurable fun z : Z ↦
      ∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z :=
    hVV.stronglyMeasurable.integral_kernel.measurable
  rw [condCovMatrix_def]
  exact hPVV.sub (measurable_vecMulVec_euclidean hPV hPV)

private lemma integrable_condCovDiff {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    Integrable (fun u ↦ Matrix.vecMulVec (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)
      (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)) (P z) := by
  have hm := norm_integral_le_of_prob (μ := P z) (norm_noiseCorrector_le hnoise)
  have hsub_bdd : ∀ u, ‖noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z‖ ≤
      2 * noiseCorrectorBound b C_Z ρ := fun u ↦
    (norm_sub_le _ _).trans (by linarith [norm_noiseCorrector_le hnoise u, hm])
  have hsub_m : Measurable fun u : Z ↦
      noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z :=
    (measurable_noiseCorrector hnoise).sub measurable_const
  exact integrable_vecMulVec_euclidean hsub_m hsub_m hsub_bdd hsub_bdd

/-- Symmetry of `𝒞(z)`. -/
theorem isSymm_condCovMatrix {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    (condCovMatrix P ξ z).IsSymm := by
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hdiff_int := integrable_condCovDiff hnoise z
  rw [Matrix.IsSymm, condCovMatrix_eq_integral_sub hnoise z]
  change trCLM _ = _
  rw [← trCLM.integral_comp_comm hdiff_int]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  ext i j
  simp [trCLM, Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of `𝒞(z)`. -/
theorem posSemidef_condCovMatrix {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    (condCovMatrix P ξ z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_condCovMatrix hnoise z), fun x ↦ ?_⟩
  let quadCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ x ⬝ᵥ A *ᵥ x
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hdiff_int := integrable_condCovDiff hnoise z
  rw [star_trivial, condCovMatrix_eq_integral_sub hnoise z]
  change 0 ≤ quadCLM _
  rw [← quadCLM.integral_comp_comm hdiff_int]
  refine integral_nonneg fun u ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z
  have hsq : quadCLM (Matrix.vecMulVec v v) = (x ⬝ᵥ v.ofLp) ^ 2 := by
    simp only [quadCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change 0 ≤ quadCLM (Matrix.vecMulVec v v)
  rw [hsq]
  exact sq_nonneg _

/-- Uniform nuclear-norm bound `‖𝒞(z)‖_* ≤ 4 v_V^2`. -/
theorem nuclearNorm_condCovMatrix_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    Matrix.nuclearNorm (condCovMatrix P ξ z) ≤ 4 * noiseCorrectorBound b C_Z ρ ^ 2 := by
  rw [condCovMatrix_eq_integral_sub hnoise z]
  have hm := norm_integral_le_of_prob (μ := P z) (norm_noiseCorrector_le hnoise)
  have hpt : ∀ u : Z,
      Matrix.nuclearNorm (Matrix.vecMulVec
        (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)
        (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)) ≤
        4 * noiseCorrectorBound b C_Z ρ ^ 2 := fun u ↦ by
    rw [nuclearNorm_vecMulVec_euclidean]
    have hbd : ‖noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z‖ ≤
        2 * noiseCorrectorBound b C_Z ρ :=
      (norm_sub_le _ _).trans (by linarith [norm_noiseCorrector_le hnoise u, hm])
    nlinarith [norm_nonneg (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)]
  have hsub_m : Measurable fun u : Z ↦
      noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z :=
    (measurable_noiseCorrector hnoise).sub measurable_const
  have hint : Integrable (fun u ↦ Matrix.nuclearNorm (Matrix.vecMulVec
      (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)
      (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z))) (P z) :=
    integrable_of_meas_bdd
      (Matrix.continuous_nuclearNorm.measurable.comp
        (measurable_vecMulVec_euclidean hsub_m hsub_m))
      fun u ↦ by rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg _)]; exact hpt u
  calc Matrix.nuclearNorm (∫ u, Matrix.vecMulVec
        (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)
        (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z) ∂P z)
      ≤ ∫ u, Matrix.nuclearNorm (Matrix.vecMulVec
          (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)
          (noiseCorrector P ξ u - ∫ w, noiseCorrector P ξ w ∂P z)) ∂P z :=
        nuclearNorm_integral_le_integral_nuclearNorm (P z) (integrable_condCovDiff hnoise z) hint
    _ ≤ ∫ _ : Z, 4 * noiseCorrectorBound b C_Z ρ ^ 2 ∂P z :=
        integral_mono_ae hint (integrable_const _) (Eventually.of_forall hpt)
    _ = 4 * noiseCorrectorBound b C_Z ρ ^ 2 := by simp

private lemma abs_mul_le_sq {x y C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    ‖x * y‖ ≤ C ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg x).trans hx
  rw [Real.norm_eq_abs, abs_mul]
  rw [Real.norm_eq_abs] at hx hy
  simpa [sq] using mul_le_mul hx hy (abs_nonneg _) hC

private lemma condExp_sub_mul_sub_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} {B : ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hY₁ : StronglyMeasurable[m] Y₁) (hY₂ : StronglyMeasurable[m] Y₂)
    (hbX₁ : ∀ ω, ‖X₁ ω‖ ≤ B) (hbX₂ : ∀ ω, ‖X₂ ω‖ ≤ B)
    (hbY₁ : ∀ ω, ‖Y₁ ω‖ ≤ B) (hbY₂ : ∀ ω, ‖Y₂ ω‖ ≤ B)
    (hc₁ : μ[X₁ | m] =ᵐ[μ] Y₁) (hc₂ : μ[X₂ | m] =ᵐ[μ] Y₂) :
    μ[fun ω ↦ (X₁ ω - Y₁ ω) * (X₂ ω - Y₂ ω) | m] =ᵐ[μ]
      fun ω ↦ μ[fun ω ↦ X₁ ω * X₂ ω | m] ω - Y₁ ω * Y₂ ω := by
  have hX₁_int : Integrable X₁ μ := integrable_of_meas_bdd hX₁ hbX₁
  have hX₂_int : Integrable X₂ μ := integrable_of_meas_bdd hX₂ hbX₂
  have hY₁_m : Measurable Y₁ := (hY₁.mono hm).measurable
  have hY₂_m : Measurable Y₂ := (hY₂.mono hm).measurable
  have hXX_int : Integrable (fun ω ↦ X₁ ω * X₂ ω) μ :=
    integrable_of_meas_bdd (hX₁.mul hX₂) fun ω ↦ abs_mul_le_sq (hbX₁ ω) (hbX₂ ω)
  have hXY_int : Integrable (fun ω ↦ X₁ ω * Y₂ ω) μ :=
    integrable_of_meas_bdd (hX₁.mul hY₂_m) fun ω ↦ abs_mul_le_sq (hbX₁ ω) (hbY₂ ω)
  have hYX_int : Integrable (fun ω ↦ Y₁ ω * X₂ ω) μ :=
    integrable_of_meas_bdd (hY₁_m.mul hX₂) fun ω ↦ abs_mul_le_sq (hbY₁ ω) (hbX₂ ω)
  have hYY_int : Integrable (fun ω ↦ Y₁ ω * Y₂ ω) μ :=
    integrable_of_meas_bdd (hY₁_m.mul hY₂_m) fun ω ↦ abs_mul_le_sq (hbY₁ ω) (hbY₂ ω)
  have h12_int : Integrable (fun ω ↦ X₁ ω * X₂ ω - X₁ ω * Y₂ ω) μ := hXX_int.sub hXY_int
  have h34_int : Integrable (fun ω ↦ Y₁ ω * X₂ ω - Y₁ ω * Y₂ ω) μ := hYX_int.sub hYY_int
  have hce := condExp_fun_sub (m := m) h12_int h34_int
  have hce12 := condExp_fun_sub (m := m) hXX_int hXY_int
  have hce34 := condExp_fun_sub (m := m) hYX_int hYY_int
  have hpull1 : μ[fun ω ↦ X₁ ω * Y₂ ω | m] =ᵐ[μ] fun ω ↦ μ[X₁ | m] ω * Y₂ ω :=
    condExp_mul_of_stronglyMeasurable_right hY₂ hXY_int hX₁_int
  have hpull2 : μ[fun ω ↦ Y₁ ω * X₂ ω | m] =ᵐ[μ] fun ω ↦ Y₁ ω * μ[X₂ | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hY₁ hYX_int hX₂_int
  have hself : μ[fun ω ↦ Y₁ ω * Y₂ ω | m] =ᵐ[μ] fun ω ↦ Y₁ ω * Y₂ ω :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm (hY₁.mul hY₂) hYY_int)
  have hexp : (fun ω ↦ (X₁ ω - Y₁ ω) * (X₂ ω - Y₂ ω)) =
      fun ω ↦ (X₁ ω * X₂ ω - X₁ ω * Y₂ ω) - (Y₁ ω * X₂ ω - Y₁ ω * Y₂ ω) := by
    funext ω; ring
  rw [hexp]
  filter_upwards [hce, hce12, hce34, hpull1, hpull2, hc₁, hc₂, hself] with
    ω hc hc12 hc34 hp1 hp2 h1 h2 hs
  rw [hc, hc12, hc34, hp1, hp2, hs, h1, h2]
  ring

/-- Conditional second moment of `D_{k+1}`: `𝔼[D_{k+1} D_{k+1}ᵀ | ℱ_k] = 𝒞(Z_k)`. -/
theorem condExp_martingaleDiff_outer_eq {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (k : ℕ) :
    (TauCeti.Probability.markovChainLaw π P)[
        fun ω ↦ Matrix.vecMulVec (martingaleDiff P ξ ω k) (martingaleDiff P ξ ω k) |
        MeasureTheory.Filtration.piLE k]
      =ᵐ[TauCeti.Probability.markovChainLaw π P] fun ω ↦ condCovMatrix P ξ (ω k) := by
  let μ := TauCeti.Probability.markovChainLaw π P
  have hV_meas := measurable_noiseCorrector hnoise
  have hV_bdd := norm_noiseCorrector_le hnoise
  have hPV_sm : StronglyMeasurable fun z : Z ↦
      (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) :=
    hV_meas.stronglyMeasurable.integral_kernel
  have hPV_bdd : ∀ z, ‖(∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))‖ ≤
      noiseCorrectorBound b C_Z ρ := fun z ↦ norm_integral_le_of_prob hV_bdd
  have hD_meas := measurable_martingaleDiff hnoise k
  have hDD_int : Integrable (fun ω : ℕ → Z ↦
      Matrix.vecMulVec (martingaleDiff P ξ ω k) (martingaleDiff P ξ ω k)) μ :=
    integrable_vecMulVec_euclidean (μ := μ) hD_meas hD_meas
      (fun ω ↦ norm_martingaleDiff_le hnoise ω k) (fun ω ↦ norm_martingaleDiff_le hnoise ω k)
  have hV_m : ∀ a : Fin d, Measurable fun z : Z ↦ noiseCorrector P ξ z a := fun a ↦
    (vecEntryCLM a).continuous.measurable.comp hV_meas
  have hV_b : ∀ (a : Fin d) z, ‖noiseCorrector P ξ z a‖ ≤ noiseCorrectorBound b C_Z ρ :=
    fun a z ↦ by rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ a).trans (hV_bdd z)
  let X : Fin d → (ℕ → Z) → ℝ := fun a ω ↦ noiseCorrector P ξ (ω (k + 1)) a
  let Y : Fin d → (ℕ → Z) → ℝ := fun a ω ↦
    (∫ u, noiseCorrector P ξ u ∂P (ω k) : EuclideanSpace ℝ (Fin d)) a
  have hPV_sm_a : ∀ a : Fin d, StronglyMeasurable[MeasureTheory.Filtration.piLE k] (Y a) :=
    fun a ↦ ((vecEntryCLM a).continuous.measurable.comp
      hPV_sm.measurable).stronglyMeasurable.comp_measurable
      (MeasureTheory.Filtration.adapted_piLE k)
  have hPV_b : ∀ (a : Fin d) z,
      ‖(∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) a‖ ≤
        noiseCorrectorBound b C_Z ρ :=
    fun a z ↦ by rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ a).trans (hPV_bdd z)
  have hc_coord : ∀ a : Fin d,
      μ[X a | MeasureTheory.Filtration.piLE k] =ᵐ[μ] Y a := fun a ↦ by
    have htmp := condExp_eval_add_markovChainLaw P π (hV_m a) (hV_b a) k 1
    simp only [pow_one] at htmp
    filter_upwards [htmp] with ω hω
    exact hω.trans ((vecEntryCLM a).integral_comp_comm (integrable_of_meas_bdd hV_meas hV_bdd))
  have hX_m : ∀ a : Fin d, Measurable (X a) := fun a ↦
    (hV_m a).comp (measurable_pi_apply (k + 1))
  have hentry : ∀ i j : Fin d,
      (fun ω : ℕ → Z ↦ μ[fun ω ↦ Matrix.vecMulVec (martingaleDiff P ξ ω k)
        (martingaleDiff P ξ ω k) | MeasureTheory.Filtration.piLE k] ω i j)
      =ᵐ[μ] fun ω : ℕ → Z ↦ condCovMatrix P ξ (ω k) i j := fun i j ↦ by
    have hcomm := (matEntryCLM i j).comp_condExp_comm hDD_int
      (m := MeasureTheory.Filtration.piLE k)
    have hsub := condExp_sub_mul_sub_eq (MeasureTheory.Filtration.le _ k)
      (hX_m i) (hX_m j) (hPV_sm_a i) (hPV_sm_a j)
      (fun ω ↦ hV_b i (ω (k + 1))) (fun ω ↦ hV_b j (ω (k + 1)))
      (fun ω ↦ hPV_b i (ω k)) (fun ω ↦ hPV_b j (ω k)) (hc_coord i) (hc_coord j)
    have hVV_m : Measurable fun z : Z ↦ noiseCorrector P ξ z i * noiseCorrector P ξ z j :=
      (hV_m i).mul (hV_m j)
    have hc1 : μ[fun ω : ℕ → Z ↦ X i ω * X j ω | MeasureTheory.Filtration.piLE k] =ᵐ[μ]
        fun ω : ℕ → Z ↦ ∫ u, noiseCorrector P ξ u i * noiseCorrector P ξ u j ∂P (ω k) := by
      simpa only [pow_one, X] using condExp_eval_add_markovChainLaw P π hVV_m
        (fun z ↦ abs_mul_le_sq (hV_b i z) (hV_b j z)) k 1
    have hVV_entry : ∀ z : Z, (∫ u, Matrix.vecMulVec (noiseCorrector P ξ u)
        (noiseCorrector P ξ u) ∂P z) i j =
        ∫ u, noiseCorrector P ξ u i * noiseCorrector P ξ u j ∂P z := fun z ↦
      ((matEntryCLM i j).integral_comp_comm
        (integrable_vecMulVec_euclidean (μ := P z) hV_meas hV_meas hV_bdd hV_bdd)).symm
    have hD_entry : (fun ω : ℕ → Z ↦ Matrix.vecMulVec (martingaleDiff P ξ ω k)
          (martingaleDiff P ξ ω k) i j) =
        fun ω : ℕ → Z ↦ (X i ω - Y i ω) * (X j ω - Y j ω) := by
      funext ω
      simp [martingaleDiff_apply, Matrix.vecMulVec_apply, X, Y]
    filter_upwards [hcomm, hsub, hc1] with ω hω hs h1
    have hω' : μ[fun ω ↦ Matrix.vecMulVec (martingaleDiff P ξ ω k)
          (martingaleDiff P ξ ω k) | MeasureTheory.Filtration.piLE k] ω i j =
        μ[fun ω ↦ Matrix.vecMulVec (martingaleDiff P ξ ω k)
          (martingaleDiff P ξ ω k) i j | MeasureTheory.Filtration.piLE k] ω :=
      hω
    rw [hω', hD_entry, hs, h1, condCovMatrix_apply, Matrix.sub_apply, hVV_entry (ω k),
      Matrix.vecMulVec_apply]
  have hae := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j
  filter_upwards [hae] with ω hω
  ext i j
  exact hω i j

/-- Mean conditional covariance identity `∫ 𝒞 dπ = Σ_M`. -/
theorem integral_condCovMatrix_eq_sigmaM {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    ∫ z, condCovMatrix P ξ z ∂π = sigmaM P π ξ := by
  have hb0 : 0 ≤ b := b_nonneg hnoise
  have hV_meas := measurable_noiseCorrector hnoise
  have hV_bdd := norm_noiseCorrector_le hnoise
  have hPV_sm : StronglyMeasurable fun z : Z ↦
      (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) :=
    hV_meas.stronglyMeasurable.integral_kernel
  have hPV_bdd : ∀ z, ‖(∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))‖ ≤
      noiseCorrectorBound b C_Z ρ := fun z ↦ norm_integral_le_of_prob hV_bdd
  have hF_norm_le : ∀ j z, ‖Matrix.vecMulVec (ξ z)
      (∫ u, ξ u ∂(P ^ j) z : EuclideanSpace ℝ (Fin d))‖ ≤ (2 * b ^ 2 * C_Z) * ρ ^ j :=
    fun j z ↦ (Matrix.l2_opNorm_le_nuclearNorm _).trans <| by
      rw [nuclearNorm_vecMulVec_euclidean]
      calc ‖ξ z‖ * ‖(∫ u, ξ u ∂(P ^ j) z : EuclideanSpace ℝ (Fin d))‖
          ≤ b * (2 * C_Z * ρ ^ j * b) := mul_le_mul (hnoise.hξ_bdd z)
            (norm_kernelPow_integral_le hnoise hnoise.hξ_meas hnoise.hξ_bdd hnoise.hξ_mean j z)
            (norm_nonneg _) hb0
        _ = (2 * b ^ 2 * C_Z) * ρ ^ j := by ring
  have hF_int : ∀ j : ℕ, Integrable (fun z : Z ↦
      Matrix.vecMulVec (ξ z) (∫ u, ξ u ∂(P ^ j) z : EuclideanSpace ℝ (Fin d))) π := fun j ↦
    integrable_of_meas_bdd
      (measurable_vecMulVec_euclidean hnoise.hξ_meas
        hnoise.hξ_meas.stronglyMeasurable.integral_kernel.measurable)
      (hF_norm_le j)
  have hgeom : Summable fun j : ℕ ↦ (2 * b ^ 2 * C_Z) * ρ ^ j :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  have hF_sum : Summable fun j : ℕ ↦ ∫ z, ‖Matrix.vecMulVec (ξ z)
      (∫ u, ξ u ∂(P ^ j) z : EuclideanSpace ℝ (Fin d))‖ ∂π :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ by
        calc ∫ z, ‖Matrix.vecMulVec (ξ z)
                (∫ u, ξ u ∂(P ^ j) z : EuclideanSpace ℝ (Fin d))‖ ∂π
            ≤ ∫ _ : Z, (2 * b ^ 2 * C_Z) * ρ ^ j ∂π :=
              integral_mono_ae (hF_int j).norm (integrable_const _)
                (Eventually.of_forall (hF_norm_le j))
          _ = (2 * b ^ 2 * C_Z) * ρ ^ j := by simp) hgeom
  have htsum_ξV : ∑' j : ℕ, GammaLag P π ξ (j : ℤ) =
      ∫ z, Matrix.vecMulVec (ξ z) (noiseCorrector P ξ z) ∂π := by
    have h1 := integral_tsum_of_summable_integral_norm hF_int hF_sum
    simp_rw [← GammaLag_nat_eq_integral_kernelPow hnoise] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hcomm := (vecMulVecRightCLM (ξ z)).map_tsum (summable_noiseCorrector_terms hnoise z)
    simpa [noiseCorrector_apply, vecMulVecRightCLM] using hcomm.symm
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ
      ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hξV_int := integrable_vecMulVec_euclidean (μ := π) hnoise.hξ_meas hV_meas
    hnoise.hξ_bdd hV_bdd
  have hVξ_int := integrable_vecMulVec_euclidean (μ := π) hV_meas hnoise.hξ_meas
    hV_bdd hnoise.hξ_bdd
  have hξξ_int := integrable_vecMulVec_euclidean (μ := π) hnoise.hξ_meas hnoise.hξ_meas
    hnoise.hξ_bdd hnoise.hξ_bdd
  have htsum_Vξ : (∑' j : ℕ, GammaLag P π ξ (j : ℤ))ᵀ =
      ∫ z, Matrix.vecMulVec (noiseCorrector P ξ z) (ξ z) ∂π := by
    rw [htsum_ξV]
    change trCLM _ = _
    rw [← trCLM.integral_comp_comm hξV_int]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ext i j; simp [trCLM, Matrix.vecMulVec_apply, mul_comm]
  have hsum_nat : Summable fun j : ℕ ↦ GammaLag P π ξ (j : ℤ) :=
    (summable_int_iff_summable_nat_and_neg.mp (summable_GammaLag hnoise)).1
  have hsum_succ : Summable fun ℓ : ℕ ↦ GammaLag P π ξ ((ℓ : ℤ) + 1) := by
    simpa [Int.natCast_add] using (summable_nat_add_iff 1).mpr hsum_nat
  have hΓ0 : GammaLag P π ξ 0 = ∫ z, Matrix.vecMulVec (ξ z) (ξ z) ∂π := by
    have h0 := GammaLag_nat_eq_integral_kernelPow hnoise 0
    simp only [Nat.cast_zero, pow_zero, Kernel.one_def, Kernel.id_apply] at h0
    have hdir : ∀ z : Z, (∫ u, ξ u ∂Measure.dirac z : EuclideanSpace ℝ (Fin d)) = ξ z := fun z ↦
      integral_dirac' _ _ hnoise.hξ_meas.stronglyMeasurable
    simpa [hdir] using h0
  have hsigmaM_eq : sigmaM P π ξ =
      (∑' j : ℕ, GammaLag P π ξ (j : ℤ)) + (∑' j : ℕ, GammaLag P π ξ (j : ℤ))ᵀ -
        GammaLag P π ξ 0 := by
    rw [sigmaM_eq_tsum_symm hnoise, hsum_nat.tsum_eq_zero_add]
    have htr : (GammaLag P π ξ 0 + ∑' ℓ : ℕ, GammaLag P π ξ ((ℓ : ℤ) + 1))ᵀ =
        (GammaLag P π ξ 0)ᵀ + ∑' ℓ : ℕ, (GammaLag P π ξ ((ℓ : ℤ) + 1))ᵀ := by
      change trCLM (GammaLag P π ξ 0 + ∑' ℓ : ℕ, GammaLag P π ξ ((ℓ : ℤ) + 1)) =
        trCLM (GammaLag P π ξ 0) + ∑' ℓ : ℕ, trCLM (GammaLag P π ξ ((ℓ : ℤ) + 1))
      rw [map_add, trCLM.map_tsum hsum_succ]
    have hΓ0_symm : (GammaLag P π ξ 0)ᵀ = GammaLag P π ξ 0 :=
      (GammaLag_neg P π ξ hnoise 0).symm.trans (by simp)
    have hsum_tr : Summable fun ℓ : ℕ ↦ (GammaLag P π ξ ((ℓ : ℤ) + 1))ᵀ :=
      trCLM.summable hsum_succ
    simp only [Nat.cast_zero, Int.natCast_add, Int.natCast_one] at htr hsum_succ ⊢
    rw [htr, hΓ0_symm, hsum_succ.tsum_add hsum_tr]
    abel
  have hVV_int := integrable_vecMulVec_euclidean (μ := π) hV_meas hV_meas hV_bdd hV_bdd
  have hPVPV_int := integrable_vecMulVec_euclidean (μ := π) hPV_sm.measurable hPV_sm.measurable
    hPV_bdd hPV_bdd
  have hinv_VV : ∫ z, Matrix.vecMulVec (noiseCorrector P ξ z) (noiseCorrector P ξ z) ∂π =
      ∫ z, (∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z) ∂π := by
    have hcomp : P ∘ₘ π = π := hnoise.hinv.def
    have hbind : P ∘ₘ π = π.bind (fun z ↦ P z) := rfl
    have hint_bind : Integrable
        (fun z ↦ Matrix.vecMulVec (noiseCorrector P ξ z) (noiseCorrector P ξ z))
        (π.bind (fun z ↦ P z)) := by rwa [← hbind, hcomp]
    conv_lhs => rw [← hcomp, hbind]
    exact MeasureTheory.Measure.integral_bind P.measurable.aemeasurable hint_bind
  have hPVV_int : Integrable (fun z : Z ↦
      ∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z) π :=
    integrable_of_meas_bdd (C := noiseCorrectorBound b C_Z ρ ^ 2)
      ((measurable_vecMulVec_euclidean hV_meas
        hV_meas).stronglyMeasurable.integral_kernel.measurable)
      fun z ↦ (norm_integral_le_of_prob fun u ↦
        (Matrix.l2_opNorm_le_nuclearNorm _).trans <| by
          rw [nuclearNorm_vecMulVec_euclidean]
          nlinarith [hV_bdd u, norm_nonneg (noiseCorrector P ξ u)])
  have hsub_id : ∀ z : Z,
      Matrix.vecMulVec (ξ z) (noiseCorrector P ξ z) +
        Matrix.vecMulVec (noiseCorrector P ξ z) (ξ z) - Matrix.vecMulVec (ξ z) (ξ z) =
      Matrix.vecMulVec (noiseCorrector P ξ z) (noiseCorrector P ξ z) -
        Matrix.vecMulVec (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))
          (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) := fun z ↦ by
    rw [← noiseCorrector_sub_kernel_eq hnoise z]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, PiLp.sub_apply]
    ring
  have hξV_add : Integrable (fun z ↦ Matrix.vecMulVec (ξ z) (noiseCorrector P ξ z) +
      Matrix.vecMulVec (noiseCorrector P ξ z) (ξ z)) π := hξV_int.add hVξ_int
  calc ∫ z, condCovMatrix P ξ z ∂π
      = ∫ z, (∫ u, Matrix.vecMulVec (noiseCorrector P ξ u) (noiseCorrector P ξ u) ∂P z) ∂π -
          ∫ z, Matrix.vecMulVec (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))
            (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d)) ∂π :=
        integral_sub hPVV_int hPVPV_int
    _ = ∫ z, (Matrix.vecMulVec (noiseCorrector P ξ z) (noiseCorrector P ξ z) -
          Matrix.vecMulVec (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))
            (∫ u, noiseCorrector P ξ u ∂P z : EuclideanSpace ℝ (Fin d))) ∂π := by
        rw [← hinv_VV, ← integral_sub hVV_int hPVPV_int]
    _ = ∫ z, (Matrix.vecMulVec (ξ z) (noiseCorrector P ξ z) +
          Matrix.vecMulVec (noiseCorrector P ξ z) (ξ z) - Matrix.vecMulVec (ξ z) (ξ z)) ∂π :=
        integral_congr_ae (Eventually.of_forall fun z ↦ (hsub_id z).symm)
    _ = (∫ z, Matrix.vecMulVec (ξ z) (noiseCorrector P ξ z) ∂π) +
          (∫ z, Matrix.vecMulVec (noiseCorrector P ξ z) (ξ z) ∂π) -
          ∫ z, Matrix.vecMulVec (ξ z) (ξ z) ∂π := by
        rw [integral_sub hξV_add hξξ_int, integral_add hξV_int hVξ_int]
    _ = sigmaM P π ξ := by rw [← htsum_ξV, ← htsum_Vξ, ← hΓ0, hsigmaM_eq]

/-- Second Poisson corrector `W(z) = ∑_{j ≥ 0} P^j(𝒞 - Σ_M)(z)`. -/
def covCorrector {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (z : Z) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' j : ℕ, ∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z

theorem covCorrector_def {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    covCorrector P π ξ = fun z ↦
      ∑' j : ℕ, ∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z := by
  unfold covCorrector; rfl

@[simp]
theorem covCorrector_apply {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (z : Z) :
    covCorrector P π ξ z =
      ∑' j : ℕ, ∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z := by
  unfold covCorrector; rfl

private lemma nuclearNorm_condCovMatrix_sub_sigmaM_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (u : Z) :
    Matrix.nuclearNorm (condCovMatrix P ξ u - sigmaM P π ξ) ≤
      8 * noiseCorrectorBound b C_Z ρ ^ 2 := by
  have hC_bdd := nuclearNorm_condCovMatrix_le hnoise
  have hC_mat : Integrable (condCovMatrix P ξ) π :=
    integrable_of_meas_bdd (measurable_condCovMatrix hnoise) fun z ↦
      (Matrix.l2_opNorm_le_nuclearNorm _).trans (hC_bdd z)
  have hC_int : Integrable (fun z ↦ Matrix.nuclearNorm (condCovMatrix P ξ z)) π :=
    integrable_of_meas_bdd (Matrix.continuous_nuclearNorm.measurable.comp
      (measurable_condCovMatrix hnoise)) fun z ↦ by
      rw [Real.norm_of_nonneg (Matrix.nuclearNorm_nonneg _)]; exact hC_bdd z
  have hsig_le : Matrix.nuclearNorm (sigmaM P π ξ) ≤ 4 * noiseCorrectorBound b C_Z ρ ^ 2 := by
    rw [← integral_condCovMatrix_eq_sigmaM hnoise]
    calc Matrix.nuclearNorm (∫ z, condCovMatrix P ξ z ∂π)
        ≤ ∫ z, Matrix.nuclearNorm (condCovMatrix P ξ z) ∂π :=
          nuclearNorm_integral_le_integral_nuclearNorm π hC_mat hC_int
      _ ≤ ∫ _ : Z, 4 * noiseCorrectorBound b C_Z ρ ^ 2 ∂π :=
          integral_mono_ae hC_int (integrable_const _) (Eventually.of_forall hC_bdd)
      _ = 4 * noiseCorrectorBound b C_Z ρ ^ 2 := by simp
  calc Matrix.nuclearNorm (condCovMatrix P ξ u - sigmaM P π ξ)
      ≤ Matrix.nuclearNorm (condCovMatrix P ξ u) + Matrix.nuclearNorm (sigmaM P π ξ) := by
        simpa only [sub_eq_add_neg, Matrix.nuclearNorm_neg] using
          Matrix.nuclearNorm_add_le (condCovMatrix P ξ u) (-sigmaM P π ξ)
    _ ≤ 4 * noiseCorrectorBound b C_Z ρ ^ 2 + 4 * noiseCorrectorBound b C_Z ρ ^ 2 :=
        add_le_add (hC_bdd u) hsig_le
    _ = 8 * noiseCorrectorBound b C_Z ρ ^ 2 := by ring

private lemma integral_condCovMatrix_sub_sigmaM_eq_zero {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    ∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂π = 0 := by
  have hC_int : Integrable (condCovMatrix P ξ) π :=
    integrable_of_meas_bdd (measurable_condCovMatrix hnoise) fun u ↦
      (Matrix.l2_opNorm_le_nuclearNorm _).trans (nuclearNorm_condCovMatrix_le hnoise u)
  rw [integral_sub hC_int (integrable_const _), integral_condCovMatrix_eq_sigmaM hnoise,
    integral_const, probReal_univ, one_smul, sub_self]

private lemma summable_covCorrector_terms {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    Summable fun j : ℕ ↦ ∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z := by
  have hgeom : Summable fun j : ℕ ↦ (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2) * ρ ^ j :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  calc ‖∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z‖
      ≤ Matrix.nuclearNorm (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) :=
        Matrix.l2_opNorm_le_nuclearNorm _
    _ ≤ 2 * C_Z * ρ ^ j * (8 * noiseCorrectorBound b C_Z ρ ^ 2) :=
        nuclearNorm_kernelPow_integral_le hnoise
          ((measurable_condCovMatrix hnoise).sub measurable_const)
          (nuclearNorm_condCovMatrix_sub_sigmaM_le hnoise)
          (integral_condCovMatrix_sub_sigmaM_eq_zero hnoise) j z
    _ = (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2) * ρ ^ j := by ring

/-- Measurability of the covariance Poisson corrector `W : Z → ℝ^{d × d}`. -/
theorem measurable_covCorrector {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) :
    Measurable (covCorrector P π ξ) := by
  rw [covCorrector_def]
  exact measurable_poissonSeries ((measurable_condCovMatrix hnoise).sub measurable_const)
    (summable_covCorrector_terms hnoise)

/-- Uniform nuclear-norm bound for `W` depending only on `b, C_Z, ρ`:
`‖W(z)‖_* ≤ 16 C_Z v_V^2 / (1 - ρ)`. -/
theorem nuclearNorm_covCorrector_le {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    Matrix.nuclearNorm (covCorrector P π ξ z) ≤
      16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ) := by
  have hg_meas : Measurable fun u : Z ↦ condCovMatrix P ξ u - sigmaM P π ξ :=
    (measurable_condCovMatrix hnoise).sub measurable_const
  have hg_mean := integral_condCovMatrix_sub_sigmaM_eq_zero hnoise
  have hgeom : Summable fun j : ℕ ↦ (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2) * ρ ^ j :=
    (summable_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2).mul_left _
  have hdec : ∀ j : ℕ,
      Matrix.nuclearNorm (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) ≤
        (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2) * ρ ^ j := fun j ↦
    (nuclearNorm_kernelPow_integral_le hnoise hg_meas
      (nuclearNorm_condCovMatrix_sub_sigmaM_le hnoise) hg_mean j z).trans_eq (by ring)
  have hnorm_sum : Summable fun j : ℕ ↦
      Matrix.nuclearNorm (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) :=
    Summable.of_nonneg_of_le (fun _ ↦ Matrix.nuclearNorm_nonneg _) hdec hgeom
  obtain ⟨G, hG, hGeq⟩ := Matrix.exists_polar_factor_trace_eq (covCorrector P π ξ z)
  have hsum_G : Summable fun j : ℕ ↦
      traceMulCLM G (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) :=
    (traceMulCLM G).summable (summable_covCorrector_terms hnoise z)
  have hcomm : traceMulCLM G (covCorrector P π ξ z) =
      ∑' j : ℕ, traceMulCLM G (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) := by
    rw [covCorrector_apply]
    exact (traceMulCLM G).map_tsum (summable_covCorrector_terms hnoise z)
  calc Matrix.nuclearNorm (covCorrector P π ξ z)
      = traceMulCLM G (covCorrector P π ξ z) := hGeq.symm
    _ = ∑' j : ℕ, traceMulCLM G (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) := hcomm
    _ ≤ ∑' j : ℕ, Matrix.nuclearNorm (∫ u, (condCovMatrix P ξ u - sigmaM P π ξ) ∂(P ^ j) z) :=
        hsum_G.tsum_le_tsum (fun j ↦ (le_abs_self _).trans (abs_traceMulCLM_le hG _)) hnorm_sum
    _ ≤ ∑' j : ℕ, (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2) * ρ ^ j :=
        hnorm_sum.tsum_le_tsum hdec hgeom
    _ = 16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hnoise.hρ.1.le hnoise.hρ.2, div_eq_mul_inv]

/-- Second Poisson equation `W(z) - (PW)(z) = 𝒞(z) - Σ_M`. -/
theorem covCorrector_sub_kernel_eq {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (z : Z) :
    covCorrector P π ξ z - ∫ u, covCorrector P π ξ u ∂P z =
      condCovMatrix P ξ z - sigmaM P π ξ := by
  have hg_meas : Measurable fun u : Z ↦ condCovMatrix P ξ u - sigmaM P π ξ :=
    (measurable_condCovMatrix hnoise).sub measurable_const
  simp only [covCorrector_apply]
  exact poissonSeries_sub_kernel_eq hg_meas
    (fun u ↦ (Matrix.l2_opNorm_le_nuclearNorm _).trans
      (nuclearNorm_condCovMatrix_sub_sigmaM_le hnoise u))
    (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2) hnoise.hρ.1.le hnoise.hρ.2
    (fun j u ↦ (Matrix.l2_opNorm_le_nuclearNorm _).trans <|
      (nuclearNorm_kernelPow_integral_le hnoise hg_meas
        (nuclearNorm_condCovMatrix_sub_sigmaM_le hnoise)
        (integral_condCovMatrix_sub_sigmaM_eq_zero hnoise) j u).trans_eq (by ring))
    (summable_covCorrector_terms hnoise) z

end PoissonEquations

end Papers.arxiv_2609_39144
