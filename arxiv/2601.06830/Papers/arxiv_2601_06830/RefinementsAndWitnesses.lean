module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Esteban G. Tabak, "Constrained
   Density Estimation via Optimal Transport", arXiv:2601.06830 (v2),
   https://arxiv.org/abs/2601.06830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06830.Formulation
public import Papers.arxiv_2601_06830.IndicatorAndGeometry
public import Papers.arxiv_2601_06830.SingleRelu
public import Papers.arxiv_2601_06830.MultiRelu
public import Papers.arxiv_2601_06830.MultiReluDuality
public import Papers.arxiv_2601_06830.AlgorithmAndFinance
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Support
import TauCeti.Probability.Distributions.LogNormal.Basic

/-!
# Refinements and Intended-Domain Joint Non-Vacuity Witnesses

This module proves refinements of the constrained optimal transport and Kullback–Leibler
density estimation results from *Constrained Density Estimation via Optimal Transport*
(`arXiv:2601.06830v2`), together with concrete intended-domain joint non-vacuity witnesses on
non-degenerate Gaussian and Lebesgue priors, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.klSingleRelu_gamma_unique`: uniqueness of the exponential-tilting
  Lagrange multiplier `γ` for a non-`ρ`-a.e.-constant single-ReLU constraint.
* `Papers.arxiv_2601_06830.singleReluUpMap_boundedSupport_optimal`: bounded-support `(a, b]`
  optimality of the shifted map `stepShiftMap a lam` when `ω - lam / 2 ≤ a`.
* `Papers.arxiv_2601_06830.klMultiRelu_minimizer`,
  `Papers.arxiv_2601_06830.klMultiRelu_normalization_and_piecewise`: multi-ReLU KL optimality,
  piecewise normalization decomposition, and tilted expectation identities.
* `Papers.arxiv_2601_06830.map_dualOptimalMap_Ioo_eq`,
  `Papers.arxiv_2601_06830.map_dualOptimalMap_singleton_strike`,
  `Papers.arxiv_2601_06830.map_dualOptimalMap_Iio_eq`,
  `Papers.arxiv_2601_06830.map_dualOptimalMap_Ioi_eq`: pushforward decomposition of the
  multi-ReLU dual-optimal transport map across open strike intervals, strike atoms, and tails.
* `Papers.arxiv_2601_06830.armijo_iterate_strictAnti`: strict descent across multi-step
  corrected Armijo iterates.
* `Papers.arxiv_2601_06830.gaussianReal_hasFiniteMoment_two`,
  `Papers.arxiv_2601_06830.witness_singleRelu_and_indicator_gaussian`,
  `Papers.arxiv_2601_06830.witness_smoothDensityConstraints`,
  `Papers.arxiv_2601_06830.witness_2d_productGaussian`,
  `Papers.arxiv_2601_06830.witness_multiRelu_logNormal`: intended-domain joint non-vacuity
  witnesses on 1D/2D Gaussians, Lebesgue restrictions, and log-normal priors.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 3.2, `sol:lambda` (lines 299–303): `klSingleRelu_gamma_unique`.
  * Appendix B, Remark 1 on bounded support `(a, b]` (lines 1077–1078):
    `singleReluUpMap_boundedSupport_optimal`.
  * Section 3.3, eqs. (13)–(15) (`sol:mu_kl_divergence_relu`, `eq:Z_K`, `sol:lambda_k`,
    lines 374–393): `klMultiRelu_minimizer`, `klMultiRelu_normalization_and_piecewise`,
    `klMultiRelu_normalization_sum_piecewise`.
  * Section 3.3 and Appendix C (`prop:relu_K`, lines 395–451, 1092–1482):
    `map_dualOptimalMap_Ioo_eq`, `map_dualOptimalMap_singleton_strike`,
    `map_dualOptimalMap_Iio_eq`, `map_dualOptimalMap_Ioi_eq`.
  * Section 5, `alg:step_size_test` and Algorithm 1 (lines 559–589): `armijo_iterate_strictAntiOn`,
    `armijo_iterate_strictAnti`.
  * Section 6 (`sec:case_study`, lines 689–723): `witness_multiRelu_logNormal` jointly instantiates
    the `K = 3` multi-ReLU duality theorem on `logNormalMeasure 1 1` and `logNormalMeasure 2 1`.

## Formalization Notes

* Eq. (15) (`sol:lambda_k`, line 391) truncates the exponential sum inside the `k`-th expectation
  at `i ≤ k`; `klMultiRelu_normalization_and_piecewise` and
  `klMultiRelu_normalization_sum_piecewise` state the exact full-sum identities
  (`lagrangianPot ω lam`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal BigOperators

/-! ### 1. Uniqueness of the KL single-ReLU multiplier -/

section KLSingleReluUniqueness

/-- Uniqueness of the exponential-tilting multiplier `γ`: if two multipliers `γ₁, γ₂` make
`exp (γ_i * reluPayoff ω x)` integrable, tilt `ρ` to probability measures satisfying the same
`reluPayoff ω` expectation `fBar`, and `reluPayoff ω` is not `ρ`-a.e. constant, then `γ₁ = γ₂`. -/
theorem klSingleRelu_gamma_unique {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {ω fBar γ₁ γ₂ : ℝ}
    (hexp₁ : Integrable (fun x ↦ Real.exp (γ₁ * reluPayoff ω x)) ρ)
    (hexp₂ : Integrable (fun x ↦ Real.exp (γ₂ * reluPayoff ω x)) ρ)
    (hfeas₁ : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
      (ρ.tilted (fun x ↦ γ₁ * reluPayoff ω x)))
    (hfeas₂ : ExpectationConstrained (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
      (ρ.tilted (fun x ↦ γ₂ * reluPayoff ω x)))
    (hnonconst : ¬ ∃ c : ℝ, reluPayoff ω =ᵐ[ρ] fun _ ↦ c) :
    γ₁ = γ₂ := by
  let f : ℝ → ℝ := reluPayoff ω
  let g₁ : ℝ → ℝ := fun x ↦ γ₁ * f x
  let g₂ : ℝ → ℝ := fun x ↦ γ₂ * f x
  let μ₁ : Measure ℝ := ρ.tilted g₁
  let μ₂ : Measure ℝ := ρ.tilted g₂
  let Z₁ : ℝ := ∫ x, Real.exp (g₁ x) ∂ρ
  let Z₂ : ℝ := ∫ x, Real.exp (g₂ x) ∂ρ
  have hμ₁_prob : IsProbabilityMeasure μ₁ := hfeas₁.isProbabilityMeasure
  have hμ₂_prob : IsProbabilityMeasure μ₂ := hfeas₂.isProbabilityMeasure
  have hμ₁_ac : μ₁ ≪ ρ := tilted_absolutelyContinuous ρ g₁
  have hμ₂_ac : μ₂ ≪ ρ := tilted_absolutelyContinuous ρ g₂
  have hμ₁_ac_μ₂ : μ₁ ≪ μ₂ := hμ₁_ac.trans (absolutelyContinuous_tilted hexp₂)
  have hf_meas : Measurable f := measurable_reluPayoff ω
  have hg₁_meas : Measurable g₁ := measurable_const.mul hf_meas
  have hg₂_meas : Measurable g₂ := measurable_const.mul hf_meas
  have hllr₁ : llr μ₁ ρ =ᵐ[μ₁] fun x ↦ g₁ x - Real.log Z₁ := by
    refine hμ₁_ac.ae_eq ?_
    filter_upwards [llr_tilted_left Measure.AbsolutelyContinuous.rfl hexp₁ hg₁_meas.aemeasurable,
      llr_self ρ] with x hx h0
    rw [hx, h0, Pi.zero_apply, add_zero]
  have hllr₂ : llr μ₂ ρ =ᵐ[μ₂] fun x ↦ g₂ x - Real.log Z₂ := by
    refine hμ₂_ac.ae_eq ?_
    filter_upwards [llr_tilted_left Measure.AbsolutelyContinuous.rfl hexp₂ hg₂_meas.aemeasurable,
      llr_self ρ] with x hx h0
    rw [hx, h0, Pi.zero_apply, add_zero]
  have hg₁_int₁ : Integrable g₁ μ₁ := (hfeas₁.integrable 0).const_mul γ₁
  have hg₂_int₁ : Integrable g₂ μ₁ := (hfeas₁.integrable 0).const_mul γ₂
  have hg₁_int₂ : Integrable g₁ μ₂ := (hfeas₂.integrable 0).const_mul γ₁
  have hg₂_int₂ : Integrable g₂ μ₂ := (hfeas₂.integrable 0).const_mul γ₂
  have hllr₁_int : Integrable (llr μ₁ ρ) μ₁ :=
    (hg₁_int₁.sub (integrable_const _)).congr hllr₁.symm
  have hllr₂_int : Integrable (llr μ₂ ρ) μ₂ :=
    (hg₂_int₂.sub (integrable_const _)).congr hllr₂.symm
  have hf_eq₁ : ∫ x, f x ∂μ₁ = fBar := hfeas₁.integral_eq 0
  have hf_eq₂ : ∫ x, f x ∂μ₂ = fBar := hfeas₂.integral_eq 0
  have hllr₁_val : ∫ x, llr μ₁ ρ x ∂μ₁ = γ₁ * fBar - Real.log Z₁ := by
    rw [integral_congr_ae hllr₁, integral_sub hg₁_int₁ (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    simp only [g₁, integral_const_mul, hf_eq₁]
  have hllr₂_val : ∫ x, llr μ₂ ρ x ∂μ₂ = γ₂ * fBar - Real.log Z₂ := by
    rw [integral_congr_ae hllr₂, integral_sub hg₂_int₂ (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    simp only [g₂, integral_const_mul, hf_eq₂]
  have h₁₂_int : Integrable (llr μ₁ μ₂) μ₁ :=
    integrable_llr_tilted_right hμ₁_ac hg₂_int₁ hllr₁_int hexp₂
  have h₂₁_int : Integrable (llr μ₂ μ₁) μ₂ :=
    integrable_llr_tilted_right hμ₂_ac hg₁_int₂ hllr₂_int hexp₁
  have h₁₂_val : ∫ x, llr μ₁ μ₂ x ∂μ₁ = (γ₁ - γ₂) * fBar - Real.log Z₁ + Real.log Z₂ := by
    rw [integral_llr_tilted_right hμ₁_ac hg₂_int₁ hexp₂ hllr₁_int, hllr₁_val]
    simp only [g₂, integral_const_mul, hf_eq₁]
    ring
  have h₂₁_val : ∫ x, llr μ₂ μ₁ x ∂μ₂ = (γ₂ - γ₁) * fBar - Real.log Z₂ + Real.log Z₁ := by
    rw [integral_llr_tilted_right hμ₂_ac hg₁_int₂ hexp₁ hllr₂_int, hllr₂_val]
    simp only [g₁, integral_const_mul, hf_eq₂]
    ring
  have h₁₂_nn : 0 ≤ ∫ x, llr μ₁ μ₂ x ∂μ₁ := by
    simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hμ₁_ac_μ₂ h₁₂_int
  have h₂₁_nn : 0 ≤ ∫ x, llr μ₂ μ₁ x ∂μ₂ := by
    simpa [probReal_univ] using
      integral_llr_add_sub_measure_univ_nonneg
        (hμ₂_ac.trans (absolutelyContinuous_tilted hexp₁)) h₂₁_int
  have h₁₂_zero : ∫ x, llr μ₁ μ₂ x ∂μ₁ = 0 := by linarith [h₁₂_val, h₂₁_val]
  have hkl_zero : klDiv μ₁ μ₂ = 0 := by
    rw [klDiv_of_ac_of_integrable hμ₁_ac_μ₂ h₁₂_int, h₁₂_zero, probReal_univ, probReal_univ,
      add_sub_cancel_right, ENNReal.ofReal_zero]
  have hμ_eq : μ₁ = μ₂ := klDiv_eq_zero_iff.mp hkl_zero
  have hrn₁ : μ₁.rnDeriv ρ =ᵐ[ρ] fun x ↦ ENNReal.ofReal (Real.exp (g₁ x) / Z₁) :=
    rnDeriv_tilted_left_self hg₁_meas.aemeasurable
  have hrn₂ : μ₂.rnDeriv ρ =ᵐ[ρ] fun x ↦ ENNReal.ofReal (Real.exp (g₂ x) / Z₂) :=
    rnDeriv_tilted_left_self hg₂_meas.aemeasurable
  have hZ₁_pos : 0 < Z₁ := integral_exp_pos hexp₁
  have hZ₂_pos : 0 < Z₂ := integral_exp_pos hexp₂
  by_contra hne
  have hdiff : γ₁ - γ₂ ≠ 0 := sub_ne_zero.mpr hne
  apply hnonconst
  refine ⟨(Real.log Z₁ - Real.log Z₂) / (γ₁ - γ₂), ?_⟩
  filter_upwards [hrn₁, hrn₂] with x hx₁ hx₂
  have h_ofReal : ENNReal.ofReal (Real.exp (g₁ x) / Z₁) =
      ENNReal.ofReal (Real.exp (g₂ x) / Z₂) := by
    rw [← hx₁, ← hx₂, hμ_eq]
  have h_div : Real.exp (g₁ x) / Z₁ = Real.exp (g₂ x) / Z₂ :=
    (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Real.exp_pos _).le hZ₁_pos.le)
      (div_nonneg (Real.exp_pos _).le hZ₂_pos.le)).mp h_ofReal
  have h_log := congrArg Real.log h_div
  rw [Real.log_div (Real.exp_pos _).ne' hZ₁_pos.ne',
    Real.log_div (Real.exp_pos _).ne' hZ₂_pos.ne',
    Real.log_exp, Real.log_exp] at h_log
  have h_mul : f x * (γ₁ - γ₂) = Real.log Z₁ - Real.log Z₂ := by
    dsimp only [g₁, g₂] at h_log
    linarith
  exact eq_div_of_mul_eq hdiff h_mul

end KLSingleReluUniqueness

/-! ### 2. Bounded-support optimality for single ReLU -/

section BoundedSupport

/-- On a prior supported on `(a, b]`, if `0 ≤ lam` and `ω - lam / 2 ≤ a`, then the boundary-shift
map `stepShiftMap a lam` agrees `ρ`-a.e. with both `singleReluUpMap ω lam` and `fun x ↦ x + lam`.
Consequently, whenever it attains the constraint expectation `fBar`, it is a constrained Monge
minimizer and its pushforward is a constrained Kantorovich minimizer. -/
theorem singleReluUpMap_boundedSupport_optimal {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : TauCeti.HasFiniteMoment 2 ρ) {a b ω fBar lam : ℝ}
    (hsupp : ρ (Set.Ioc a b)ᶜ = 0) (hlam : 0 ≤ lam) (ha : ω - lam / 2 ≤ a)
    (hcon : ∫ x, reluPayoff ω (stepShiftMap a lam x) ∂ρ = fBar) :
    stepShiftMap a lam =ᵐ[ρ] singleReluUpMap ω lam ∧
      stepShiftMap a lam =ᵐ[ρ] (fun x ↦ x + lam) ∧
      IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω) (fun _ ↦ fBar)
        (stepShiftMap a lam) ∧
      IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff ω)
        (fun _ ↦ fBar) (ρ.map (stepShiftMap a lam)) := by
  have hae_mem : ∀ᵐ x ∂ρ, x ∈ Set.Ioc a b := ae_iff.mpr hsupp
  have hae_up : stepShiftMap a lam =ᵐ[ρ] singleReluUpMap ω lam := by
    filter_upwards [hae_mem] with x hx
    have hax : a ≤ x := hx.1.le
    rw [stepShiftMap_def, singleReluUpMap_def, stepShiftMap_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hax h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (ha.trans hax) h)]
  have hae_shift : stepShiftMap a lam =ᵐ[ρ] fun x ↦ x + lam := by
    filter_upwards [hae_mem] with x hx
    rw [stepShiftMap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx.1.le h)]
  have hcon_up : ∫ x, reluPayoff ω (singleReluUpMap ω lam x) ∂ρ = fBar := by
    rw [← hcon]
    exact integral_congr_ae (hae_up.symm.fun_comp (reluPayoff ω))
  have hopt := singleReluUpMap_optimal hρ hlam hcon_up
  refine ⟨hae_up, hae_shift, hopt.1.congr hae_up, ?_⟩
  rw [Measure.map_congr hae_up]
  exact hopt.2

end BoundedSupport

/-! ### 3. Multi-ReLU KL solution and piecewise decomposition -/

section KLMultiRelu

private lemma setIntegral_Iio_split {K : ℕ} (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    {ρ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g ρ) :
    ∀ m (hm : m < K),
      ∫ x in Set.Iio (ω ⟨m, hm⟩), g x ∂ρ =
        (∫ x in Set.Iio (ω ⟨0, hK⟩), g x ∂ρ) +
          ∑ j : Fin m,
            ∫ x in Set.Ico (ω ⟨j.1, Nat.lt_trans j.isLt hm⟩)
              (ω ⟨j.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt j.isLt) hm⟩), g x ∂ρ
  | 0, _ => by simp
  | m + 1, hm => by
    have hm' : m < K := Nat.lt_of_succ_lt hm
    have ih := setIntegral_Iio_split hK hω hg m hm'
    have hle : ω ⟨m, hm'⟩ ≤ ω ⟨m + 1, hm⟩ := hω (Fin.mk_le_mk.mpr (Nat.le_succ m))
    have hunion : Set.Iio (ω ⟨m + 1, hm⟩) =
        Set.Iio (ω ⟨m, hm'⟩) ∪ Set.Ico (ω ⟨m, hm'⟩) (ω ⟨m + 1, hm⟩) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      exact ⟨fun hx ↦ (lt_or_ge x (ω ⟨m, hm'⟩)).imp_right fun hge ↦ ⟨hge, hx⟩,
        fun hx ↦ hx.elim (fun h ↦ h.trans_le hle) And.right⟩
    have hdisj : Disjoint (Set.Iio (ω ⟨m, hm'⟩))
        (Set.Ico (ω ⟨m, hm'⟩) (ω ⟨m + 1, hm⟩)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ absurd hx1 (not_lt.mpr hx2.1)
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hg.integrableOn hg.integrableOn,
      ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

private lemma integral_piecewise_strikes {K : ℕ} (hK : 0 < K) {ω : Fin K → ℝ} (hω : Monotone ω)
    {ρ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g ρ) :
    ∫ x, g x ∂ρ =
      (∫ x in Set.Iio (ω ⟨0, hK⟩), g x ∂ρ) +
        (∑ j : Fin (K - 1),
          ∫ x in Set.Ico (ω ⟨j.1, Nat.lt_of_succ_lt (Nat.lt_sub_iff_add_lt.mp j.isLt)⟩)
            (ω ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩), g x ∂ρ) +
        ∫ x in Set.Ici (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩), g x ∂ρ := by
  have hm : K - 1 < K := Nat.sub_lt hK one_pos
  rw [← integral_add_compl (s := Set.Iio (ω ⟨K - 1, hm⟩)) measurableSet_Iio hg,
    Set.compl_Iio, setIntegral_Iio_split hK hω hg (K - 1) hm]

/-- **Multi-ReLU KL optimality**: the exponential tilt of `ρ` by `lagrangianPot ω lam` minimizes
`klDiv · ρ` among all probability measures satisfying the multi-ReLU expectation constraints. -/
theorem klMultiRelu_minimizer {K : ℕ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (ω fBar lam : Fin K → ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (lagrangianPot ω lam x)) ρ)
    (hfeas : ExpectationConstrained (multiRelu ω) fBar (ρ.tilted (lagrangianPot ω lam))) :
    IsKlMinimizer ρ (multiRelu ω) fBar (ρ.tilted (lagrangianPot ω lam)) := by
  have hpot : lagrangianPot ω lam = fun x ↦ ∑ k : Fin K, lam k * multiRelu ω k x :=
    funext (lagrangianPot_def ω lam)
  rw [hpot] at hexp hfeas ⊢
  exact isKlMinimizer_expTilt (measurable_multiRelu ω) hexp hfeas

/-- Piecewise decomposition of the normalization constant `Z_K = ∫ exp (lagrangianPot ω lam x) ∂ρ`
across `(-∞, ω_0)`, `[ω_j, ω_{j+1})`, and `[ω_{K-1}, ∞)`, together with the tilted expectation
formula for each ReLU observable `multiRelu ω k`. -/
theorem klMultiRelu_normalization_and_piecewise {K : ℕ} (hK : 0 < K)
    {ρ : Measure ℝ} {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) (hexp : Integrable (fun x ↦ Real.exp (lagrangianPot ω lam x)) ρ) :
    (∫ x, Real.exp (lagrangianPot ω lam x) ∂ρ =
      ρ.real (Set.Iio (ω ⟨0, hK⟩)) +
        (∑ j : Fin (K - 1),
          ∫ x in Set.Ico (ω ⟨j.1, Nat.lt_of_succ_lt (Nat.lt_sub_iff_add_lt.mp j.isLt)⟩)
            (ω ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩),
            Real.exp (cumSlope lam (j.1 + 1) * x -
              ∑ i : Fin K, if i.1 < j.1 + 1 then lam i * ω i else 0) ∂ρ) +
        ∫ x in Set.Ici (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩),
          Real.exp (cumSlope lam K * x - ∑ i : Fin K, lam i * ω i) ∂ρ) ∧
      ∀ k : Fin K,
        ∫ y, multiRelu ω k y ∂(ρ.tilted (lagrangianPot ω lam)) =
          (∫ x in Set.Ici (ω k), Real.exp (lagrangianPot ω lam x) * (x - ω k) ∂ρ) /
            ∫ x, Real.exp (lagrangianPot ω lam x) ∂ρ := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [integral_piecewise_strikes hK hω hexp]
    congr 1
    · congr 1
      · rw [setIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
          rw [lagrangianPot_eq_zero_of_le hK hω lam (Set.mem_Iio.mp hx).le, Real.exp_zero],
          setIntegral_const, smul_eq_mul, mul_one]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1 + 1 < K := Nat.lt_sub_iff_add_lt.mp j.isLt
        refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
        rw [lagrangianPot_eq_on_Icc hω lam hj ⟨hx.1, hx.2.le⟩]
    · refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
      rw [lagrangianPot_eq_of_ge hK hω lam hx]
  · rw [integral_tilted, ← integral_indicator measurableSet_Ici, ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : ω k ≤ x
    · simp [multiRelu_eq_sub_of_le hx, Set.indicator_of_mem (Set.mem_Ici.mpr hx),
        smul_eq_mul, div_mul_eq_mul_div]
    · simp [multiRelu_eq_zero_of_le (le_of_not_ge hx),
        Set.notMem_Ici.mpr (lt_of_not_ge hx), smul_eq_mul]

/-- Explicit difference form of the multi-ReLU KL normalization decomposition, writing each
interval exponent as `∑ i, lam i * (x - ω i)` over active strikes `i < j + 1`. -/
theorem klMultiRelu_normalization_sum_piecewise {K : ℕ} (hK : 0 < K)
    {ρ : Measure ℝ} {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) (hexp : Integrable (fun x ↦ Real.exp (lagrangianPot ω lam x)) ρ) :
    ∫ x, Real.exp (lagrangianPot ω lam x) ∂ρ =
      ρ.real (Set.Iio (ω ⟨0, hK⟩)) +
        (∑ j : Fin (K - 1),
          ∫ x in Set.Ico (ω ⟨j.1, Nat.lt_of_succ_lt (Nat.lt_sub_iff_add_lt.mp j.isLt)⟩)
            (ω ⟨j.1 + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩),
            Real.exp (∑ i : Fin K, if i.1 < j.1 + 1 then lam i * (x - ω i) else 0) ∂ρ) +
        ∫ x in Set.Ici (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩),
          Real.exp (∑ i : Fin K, lam i * (x - ω i)) ∂ρ := by
  rw [(klMultiRelu_normalization_and_piecewise hK hω lam hexp).1]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
    congr 1
    rw [cumSlope_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < j.1 + 1
    · simp [hi]; ring
    · simp [hi]
  · refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    congr 1
    rw [cumSlope_of_le lam le_rfl, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end KLMultiRelu

/-! ### 4. Multi-ReLU pushforward decomposition -/

section MultiReluPushforward

private lemma restrict_map_eq_map_restrict_of_preimage {ρ : Measure ℝ} {T g : ℝ → ℝ}
    {U : Set ℝ} (hT : Measurable T) (hg : Measurable g) (hU : MeasurableSet U)
    (heq : ∀ x ∈ T ⁻¹' U, T x = g x) :
    (ρ.map T).restrict U = (ρ.restrict (T ⁻¹' U)).map g := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply hT (hs.inter hU),
    Measure.map_apply hg hs, Measure.restrict_apply (hs.preimage hg)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff]
  exact ⟨fun ⟨hxs, hxU⟩ ↦ ⟨by rwa [← heq x hxU], hxU⟩,
    fun ⟨hxg, hxU⟩ ↦ ⟨by rwa [heq x hxU], hxU⟩⟩

/-- On each open strike interval `(ω_k, ω_{k+1})`, the restricted pushforward of
`dualOptimalMap ω lam` equals the pushforward of `ρ` restricted to `T ⁻¹' (ω_k, ω_{k+1})` along
the pure translation `x ↦ x + cumSlope lam (k + 1)`. -/
theorem map_dualOptimalMap_Ioo_eq {K : ℕ} {ρ : Measure ℝ} {ω : Fin K → ℝ} (hω : Monotone ω)
    (lam : Fin K → ℝ) {k : ℕ} (hk : k + 1 < K) :
    let T := dualOptimalMap ω lam
    let U := Set.Ioo (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩)
    (ρ.map T).restrict U = (ρ.restrict (T ⁻¹' U)).map (fun x ↦ x + cumSlope lam (k + 1)) := by
  intro T U
  refine restrict_map_eq_map_restrict_of_preimage (measurable_dualOptimalMap ω lam)
    (measurable_id.add_const _) measurableSet_Ioo fun x hx ↦ ?_
  have hmem : T x ∈ Set.Icc (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩) :=
    ⟨hx.1.le, hx.2.le⟩
  have hcl := dualOptimalMap_mem_Icc_eq_clampedShift hω lam hk hmem
  rw [clampedShift_def] at hcl
  have hlt1 : ω ⟨k, Nat.lt_of_succ_lt hk⟩ <
      min (ω ⟨k + 1, hk⟩) (x + cumSlope lam (k + 1)) := by
    by_contra hle
    have hle' := not_lt.mp hle
    have heq : T x = ω ⟨k, Nat.lt_of_succ_lt hk⟩ := hcl.trans (max_eq_left hle')
    exact absurd heq hx.1.ne'
  have hmax : T x = min (ω ⟨k + 1, hk⟩) (x + cumSlope lam (k + 1)) :=
    hcl.trans (max_eq_right hlt1.le)
  have hlt2 : x + cumSlope lam (k + 1) < ω ⟨k + 1, hk⟩ := by
    by_contra hle
    have hle' := not_lt.mp hle
    have heq : T x = ω ⟨k + 1, hk⟩ := hmax.trans (min_eq_left hle')
    exact absurd heq hx.2.ne
  exact hmax.trans (min_eq_right hlt2.le)

/-- Atomic mass accumulated by `dualOptimalMap ω lam` at each strike `ω k`: the pushforward mass
at `{ω k}` equals `ρ (T ⁻¹' {ω k})`, and its restriction to `{ω k}` is a pure Dirac atom. -/
theorem map_dualOptimalMap_singleton_strike {K : ℕ} (ρ : Measure ℝ) (ω lam : Fin K → ℝ)
    (k : Fin K) :
    let T := dualOptimalMap ω lam
    (ρ.map T) {ω k} = ρ (T ⁻¹' {ω k}) ∧
      (ρ.map T).restrict {ω k} = ρ (T ⁻¹' {ω k}) • Measure.dirac (ω k) := by
  intro T
  have hmass : (ρ.map T) {ω k} = ρ (T ⁻¹' {ω k}) :=
    Measure.map_apply (measurable_dualOptimalMap ω lam) (measurableSet_singleton (ω k))
  refine ⟨hmass, ?_⟩
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, ← hmass]
  by_cases hmem : ω k ∈ s
  · simp [hmem]
  · simp [hmem, Set.inter_singleton_eq_empty.mpr hmem]

/-- Left-tail identity for `dualOptimalMap ω lam`: restricting `ρ.map T` to `(-∞, ω_0)` agrees
with restricting `ρ` to `(-∞, ω_0) ∩ T ⁻¹' (-∞, ω_0)`. -/
theorem map_dualOptimalMap_Iio_eq {K : ℕ} (hK : 0 < K) {ρ : Measure ℝ} {ω : Fin K → ℝ}
    (hω : Monotone ω) (lam : Fin K → ℝ) :
    let T := dualOptimalMap ω lam
    let U := Set.Iio (ω ⟨0, hK⟩)
    (ρ.map T).restrict U = ρ.restrict (U ∩ T ⁻¹' U) := by
  intro T U
  have hsub : T ⁻¹' U ⊆ U := fun x hx ↦ by
    have hx' : T x < ω ⟨0, hK⟩ := hx
    dsimp only [T] at hx'
    have hle := dualOptimalMap_le_strike_eq hK hω lam hx'.le
    rw [hle, min_lt_iff] at hx'
    exact Set.mem_Iio.mpr (hx'.elim id fun h ↦ absurd h (lt_irrefl _))
  have hrec := restrict_map_eq_map_restrict_of_preimage (ρ := ρ) (measurable_dualOptimalMap ω lam)
    measurable_id measurableSet_Iio fun x hx ↦ by
      have hxlt : x < ω ⟨0, hK⟩ := hsub hx
      have hle := dualOptimalMap_le_strike_eq hK hω lam (Set.mem_Iio.mp hx).le
      exact hle.trans (min_eq_left hxlt.le)
  rw [Measure.map_id, ← Set.inter_eq_self_of_subset_right hsub] at hrec
  exact hrec

/-- Right-tail identity for `dualOptimalMap ω lam`: restricting `ρ.map T` to `(ω_{K-1}, ∞)`
equals the pushforward of `ρ.restrict (T ⁻¹' (ω_{K-1}, ∞))` along `x ↦ x + cumSlope lam K`. -/
theorem map_dualOptimalMap_Ioi_eq {K : ℕ} (hK : 0 < K) {ρ : Measure ℝ} {ω : Fin K → ℝ}
    (hω : Monotone ω) (lam : Fin K → ℝ) :
    let T := dualOptimalMap ω lam
    let U := Set.Ioi (ω ⟨K - 1, Nat.sub_lt hK one_pos⟩)
    (ρ.map T).restrict U = (ρ.restrict (T ⁻¹' U)).map (fun x ↦ x + cumSlope lam K) := by
  intro T U
  refine restrict_map_eq_map_restrict_of_preimage (measurable_dualOptimalMap ω lam)
    (measurable_id.add_const _) measurableSet_Ioi fun x hx ↦ ?_
  have hge := dualOptimalMap_ge_strike_eq hK hω lam (Set.mem_Ioi.mp hx).le
  have hlt : ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ < x + cumSlope lam K := by
    by_contra hle
    have heq : T x = ω ⟨K - 1, Nat.sub_lt hK one_pos⟩ := hge.trans (max_eq_right (not_lt.mp hle))
    exact absurd heq (Set.mem_Ioi.mp hx).ne'
  exact hge.trans (max_eq_left hlt.le)

end MultiReluPushforward

/-! ### 5. Multi-step Armijo descent -/

section ArmijoIterate

/-- Strict monotonicity (antitonicity) of objective values along a finite Armijo gradient-descent
trajectory on `{0, ..., T_max}`. -/
theorem armijo_iterate_strictAntiOn {E : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {L : E → ℝ} {y g : ℕ → E} {η : ℕ → ℝ} {α : ℝ} {T_max : ℕ}
    (hα : 0 < α) (hη : ∀ t < T_max, 0 < η t) (hg : ∀ t < T_max, g t ≠ 0)
    (hy : ∀ t < T_max, y (t + 1) = y t - η t • g t)
    (harm : ∀ t < T_max, L (y t - η t • g t) ≤ L (y t) - α * η t * ‖g t‖ ^ 2) :
    StrictAntiOn (fun t ↦ L (y t)) (Set.Iic T_max) := by
  have hstep : ∀ t < T_max, L (y (t + 1)) < L (y t) := fun t ht ↦ by
    rw [hy t ht]
    exact armijo_step_decreases (hη t ht) hα (hg t ht) (harm t ht)
  intro i hi j hj hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
  subst hk
  induction k with
  | zero => exact hstep i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hj)
  | succ k ih =>
    have hj' : i + k + 1 ≤ T_max := Nat.le_of_succ_le hj
    exact (hstep (i + k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj)).trans
      (ih hj' (by omega))

/-- Across any positive horizon `0 < T_max` of corrected Armijo steps, the final objective value
is strictly smaller than the initial value `L (y 0)`. -/
theorem armijo_iterate_strictAnti {E : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {L : E → ℝ} {y g : ℕ → E} {η : ℕ → ℝ} {α : ℝ} {T_max : ℕ}
    (hα : 0 < α) (hη : ∀ t < T_max, 0 < η t) (hg : ∀ t < T_max, g t ≠ 0)
    (hy : ∀ t < T_max, y (t + 1) = y t - η t • g t)
    (harm : ∀ t < T_max, L (y t - η t • g t) ≤ L (y t) - α * η t * ‖g t‖ ^ 2)
    (hT : 0 < T_max) :
    L (y T_max) < L (y 0) :=
  armijo_iterate_strictAntiOn hα hη hg hy harm (Set.mem_Iic.mpr (Nat.zero_le T_max))
    (Set.mem_Iic.mpr le_rfl) hT

end ArmijoIterate

/-! ### 6. Intended-domain joint non-vacuity witnesses -/

section JointWitnesses

/-- Every real Gaussian measure `gaussianReal m v` has finite second moment. -/
theorem gaussianReal_hasFiniteMoment_two (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (gaussianReal m v) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨(0 : ℝ), (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).2 ?_⟩
  exact_mod_cast memLp_id_gaussianReal 2

/-- Joint non-vacuity witness on the standard Gaussian `ρ = gaussianReal 0 1`: `ρ` is atomless,
full-support, finite-second-moment, assigns positive `priorReluExpectation ρ 0` and positive mass
to `[-1, 1]`, and jointly instantiates `lemma_monotone_map`, `prop_indicator_single_constraint`,
`isKlMinimizer_klIndicatorMeasure`, and `prop2_singleRelu_complete` in both upward and downward
regimes. -/
theorem witness_singleRelu_and_indicator_gaussian :
    let ρ : Measure ℝ := gaussianReal 0 1
    IsProbabilityMeasure ρ ∧ NullSingletonClass ρ ∧ TauCeti.HasFiniteMoment 2 ρ ∧
      ρ.support = Set.univ ∧ 0 < priorReluExpectation ρ 0 ∧ 0 < ρ (Set.Icc (-1) 1) ∧
      (∃ S : Set ℝ, MeasurableSet S ∧ ρ Sᶜ = 0 ∧ MonotoneOn (intervalProj (-1) 1) S) ∧
      (IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
          ρ (fun _ : Fin 1 ↦ indicatorOutside (-1) 1) (fun _ ↦ 0) (intervalProj (-1) 1) ∧
        IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
          ρ (fun _ : Fin 1 ↦ indicatorOutside (-1) 1) (fun _ ↦ 0)
          (ρ.map (intervalProj (-1) 1)) ∧
        IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
          ρ (fun _ : Fin 1 ↦ indicatorOutside (-1) 1) (fun _ ↦ 0) (intervalProj (-1) 1) ∧
        IsConstrainedKantorovichMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2))
          ρ (fun _ : Fin 1 ↦ indicatorOutside (-1) 1) (fun _ ↦ 0)
          (ρ.map (intervalProj (-1) 1))) ∧
      IsKlMinimizer ρ (fun _ : Fin 1 ↦ indicatorOutside (-1) 1) (fun _ ↦ 0)
        (klIndicatorMeasure ρ (-1) 1) ∧
      (∃! p : ℝ × ℝ, IsCandTwoSol ρ 0 (priorReluExpectation ρ 0 + 1) p.1 p.2 ∧ 0 < p.2 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 + 1) (singleReluUpMap 0 p.2) ∧
        IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 + 1) (ρ.map (singleReluUpMap 0 p.2))) ∧
      (∃! p : ℝ × ℝ, IsCandOneSol ρ 0 (priorReluExpectation ρ 0 / 2) p.1 p.2 ∧ p.2 < 0 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 / 2) (singleReluDownMap 0 p.2) ∧
        IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 / 2) (ρ.map (singleReluDownMap 0 p.2))) := by
  intro ρ
  have hprob : IsProbabilityMeasure ρ := instIsProbabilityMeasureGaussianReal 0 1
  have hns : NullSingletonClass ρ := nullSingletonClass_gaussianReal one_ne_zero
  have hmom : TauCeti.HasFiniteMoment 2 ρ := gaussianReal_hasFiniteMoment_two 0 1
  have hsupp : ρ.support = Set.univ := by
    simp [ρ, TauCeti.Probability.support_gaussianReal]
  have hint_relu : Integrable (reluPayoff 0) ρ := integrable_reluPayoff hmom 0
  have hprior : 0 < priorReluExpectation ρ 0 := by
    rw [priorReluExpectation_eq_integral]
    have hpos_sub : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, reluPayoff 0 x ∂ρ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (reluPayoff_nonneg 0))
        hint_relu.integrableOn).mpr ?_
      refine (measure_Ioo_pos_of_support_eq_univ hsupp (by norm_num : (0 : ℝ) < 1)).trans_le
        (measure_mono fun x hx ↦ ⟨?_, hx⟩)
      simp only [Function.mem_support, ne_eq]
      rw [reluPayoff_def, sub_zero, max_eq_left hx.1.le]
      exact hx.1.ne'
    exact hpos_sub.trans_le (setIntegral_le_integral hint_relu (.of_forall (reluPayoff_nonneg 0)))
  have hpos_Icc : 0 < ρ (Set.Icc (-1) 1) :=
    (measure_Ioo_pos_of_support_eq_univ hsupp (by norm_num : (-1 : ℝ) < 1)).trans_le
      (measure_mono Set.Ioo_subset_Icc_self)
  have hind := prop_indicator_single_constraint (ρ := ρ) (a := -1) (b := 1) (by norm_num)
  have hfin : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ (intervalProj (-1) 1) ≠ ⊤ := by
    have hmom_lt : ∫⁻ x, edist (0 : ℝ) x ^ (2 : ℝ) ∂ρ ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero (by simp) 0 ρ).mp hmom
    have hle : TauCeti.transportMapCost
        (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ (intervalProj (-1) 1) ≤
        ∫⁻ x, edist (0 : ℝ) x ^ (2 : ℝ) ∂ρ := by
      rw [TauCeti.transportMapCost_def]
      refine lintegral_mono fun x ↦ ?_
      dsimp only
      have hsq := sq_sub_intervalProj_le (a := -1) (b := 1) (by norm_num) (x := x) (y := 0)
        (by norm_num)
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.rpow_two,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, zero_sub, neg_sq]
      exact ENNReal.ofReal_le_ofReal (by simpa only [sub_zero] using hsq)
    exact ne_top_of_le_ne_top hmom_lt hle
  have hmono := lemma_monotone_map hind.1 hfin
  have hkl := isKlMinimizer_klIndicatorMeasure (ρ := ρ) (a := -1) (b := 1) hpos_Icc
  have hup := prop2_singleRelu_complete hmom hsupp (ω := 0)
    (fBar := priorReluExpectation ρ 0 + 1) (by positivity)
  have hup_sol : ∃! p : ℝ × ℝ,
      IsCandTwoSol ρ 0 (priorReluExpectation ρ 0 + 1) p.1 p.2 ∧ 0 < p.2 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 + 1) (singleReluUpMap 0 p.2) ∧
        IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 + 1) (ρ.map (singleReluUpMap 0 p.2)) := by
    rcases hup with ⟨h0, -⟩ | ⟨-, hlt, -⟩ | ⟨heq, -⟩ | ⟨-, hsol⟩
    · linarith
    · linarith
    · linarith
    · exact hsol
  have hdn := prop2_singleRelu_complete hmom hsupp (ω := 0)
    (fBar := priorReluExpectation ρ 0 / 2) (by positivity)
  have hdn_sol : ∃! p : ℝ × ℝ,
      IsCandOneSol ρ 0 (priorReluExpectation ρ 0 / 2) p.1 p.2 ∧ p.2 < 0 ∧
        IsConstrainedMongeMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 / 2) (singleReluDownMap 0 p.2) ∧
        IsConstrainedKantorovichMinimizer halfSqCost ρ (fun _ : Fin 1 ↦ reluPayoff 0)
          (fun _ ↦ priorReluExpectation ρ 0 / 2) (ρ.map (singleReluDownMap 0 p.2)) := by
    rcases hdn with ⟨h0, -⟩ | ⟨-, -, hsol⟩ | ⟨heq, -⟩ | ⟨hgt, -⟩
    · linarith
    · exact hsol
    · linarith
    · linarith
  exact ⟨hprob, hns, hmom, hsupp, hprior, hpos_Icc, hmono, hind, hkl, hup_sol, hdn_sol⟩

/-- Joint non-vacuity witness for `SmoothDensityConstraints` on `D = [0, 1]`, `M_delta = 1`,
`M_0 = 1`, `μ = volume.restrict [0, 1]`, instantiating both `measure_sq_le_mul` and
`measure_pos_of_pos`. -/
theorem witness_smoothDensityConstraints :
    let D : Set ℝ := Set.Icc 0 1
    let μ : Measure ℝ := volume.restrict D
    SmoothDensityConstraints volume D 1 1 μ ∧
      (∀ A : Set ℝ, volume A < ⊤ → (μ.real A) ^ 2 ≤ 1 * volume.real A) ∧
      (∀ A ⊆ D, 0 < volume A → volume A < ⊤ → 0 < μ A) ∧
      (μ.real (Set.Icc 0 (1 / 2))) ^ 2 ≤ 1 * volume.real (Set.Icc (0 : ℝ) (1 / 2)) ∧
      0 < μ (Set.Icc 0 (1 / 2)) := by
  intro D μ
  have hμ_wd : μ = volume.withDensity (D.indicator (1 : ℝ → ℝ≥0∞)) :=
    (withDensity_indicator_one measurableSet_Icc).symm
  have hrn : μ.rnDeriv volume =ᵐ[volume] D.indicator (1 : ℝ → ℝ≥0∞) := by
    rw [hμ_wd]
    exact Measure.rnDeriv_withDensity volume (measurable_const.indicator measurableSet_Icc)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hsq_ae : (fun y ↦ (μ.rnDeriv volume y).toReal ^ 2) =ᵐ[volume]
      D.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hrn] with y hy
    rw [hy]
    by_cases hyD : y ∈ D <;> simp [hyD]
  have hind_one : Integrable (D.indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (by simp [D])).integrable_indicator measurableSet_Icc
  have hvolD : volume.real D = 1 := by
    simp [D, Measure.real, Real.volume_Icc]
  have hsq_int : Integrable (fun y ↦ (μ.rnDeriv volume y).toReal ^ 2) volume :=
    hind_one.congr hsq_ae.symm
  have hsq_le : ∫ y, (μ.rnDeriv volume y).toReal ^ 2 ∂volume ≤ 1 := by
    rw [integral_congr_ae hsq_ae, integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul, mul_one, hvolD]
  have hac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hrn_D : μ.rnDeriv volume =ᵐ[μ] D.indicator (1 : ℝ → ℝ≥0∞) := hac.ae_eq hrn
  have hpos_ae : ∀ᵐ y ∂(volume.restrict D), 0 < μ.rnDeriv volume y := by
    filter_upwards [hrn_D, ae_restrict_mem measurableSet_Icc] with y hy hyD
    rw [hy, Set.indicator_of_mem hyD, Pi.one_apply]
    exact zero_lt_one
  have hlt_ae : ∀ᵐ y ∂(volume.restrict D), μ.rnDeriv volume y < ⊤ :=
    hac.ae_le (Measure.rnDeriv_lt_top μ volume)
  have hinv_ae : (fun y ↦ ((μ.rnDeriv volume y).toReal)⁻¹) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hrn_D, ae_restrict_mem measurableSet_Icc] with y hy hyD
    rw [hy, Set.indicator_of_mem hyD, Pi.one_apply, ENNReal.toReal_one, inv_one]
  have hinv_int : IntegrableOn (fun y ↦ ((μ.rnDeriv volume y).toReal)⁻¹) D volume :=
    (integrable_const (1 : ℝ)).congr hinv_ae.symm
  have hinv_le : ∫ y in D, ((μ.rnDeriv volume y).toReal)⁻¹ ∂volume ≤ 1 := by
    rw [integral_congr_ae hinv_ae, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_one, hvolD]
  have hsdc : SmoothDensityConstraints volume D 1 1 μ :=
    ⟨hac, hfin, hsq_int, hsq_le, hpos_ae, hlt_ae, hinv_int, hinv_le⟩
  have hsub_pos : 0 < volume (Set.Icc (0 : ℝ) (1 / 2)) := by
    rw [Real.volume_Icc]
    norm_num
  have hsub_fin : volume (Set.Icc (0 : ℝ) (1 / 2)) < ⊤ := by simp
  refine ⟨hsdc, fun A hA ↦ hsdc.measure_sq_le_mul hA,
    fun A hAD hpos hfinA ↦ hsdc.measure_pos_of_pos hAD hpos hfinA,
    hsdc.measure_sq_le_mul hsub_fin,
    hsdc.measure_pos_of_pos (Set.Icc_subset_Icc_right (by norm_num)) hsub_pos hsub_fin⟩

/-- Joint non-vacuity witness on the 2D standard product Gaussian `ρ2` in
`EuclideanSpace ℝ (Fin 2)`: proves `IsProbabilityMeasure ρ2` and instantiates both
`prop_disk_indicator` at `R = 1` and `prop_halfPlane_indicator` at `R = 0`. -/
theorem witness_2d_productGaussian :
    let ρ2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun z : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1, z.2])
    IsProbabilityMeasure ρ2 ∧
      (IsConstrainedMongeMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            edist z.1 z.2 ^ (2 : ℝ))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet 1)) (fun _ ↦ 0) (diskProj 1) ∧
        IsConstrainedKantorovichMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            edist z.1 z.2 ^ (2 : ℝ))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet 1)) (fun _ ↦ 0)
          (ρ2.map (diskProj 1)) ∧
        IsConstrainedMongeMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet 1)) (fun _ ↦ 0) (diskProj 1) ∧
        IsConstrainedKantorovichMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (diskSet 1)) (fun _ ↦ 0)
          (ρ2.map (diskProj 1))) ∧
      (IsConstrainedMongeMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            edist z.1 z.2 ^ (2 : ℝ))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet 0)) (fun _ ↦ 0)
          (halfPlaneProj 0) ∧
        IsConstrainedKantorovichMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            edist z.1 z.2 ^ (2 : ℝ))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet 0)) (fun _ ↦ 0)
          (ρ2.map (halfPlaneProj 0)) ∧
        IsConstrainedMongeMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet 0)) (fun _ ↦ 0)
          (halfPlaneProj 0) ∧
        IsConstrainedKantorovichMinimizer
          (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ρ2 (fun _ : Fin 1 ↦ setIndicatorOutside (halfPlaneSet 0)) (fun _ ↦ 0)
          (ρ2.map (halfPlaneProj 0))) := by
  intro ρ2
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.1, z.2]) := by
    have h1 : Measurable (fun z : ℝ × ℝ ↦ ![z.1, z.2]) :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd
    exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp h1
  have hprob : IsProbabilityMeasure ρ2 :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ⟨hprob, prop_disk_indicator (ρ := ρ2) zero_le_one, prop_halfPlane_indicator (ρ := ρ2) 0⟩

/-- Joint non-vacuity witness on the log-normal financial priors `ρ = logNormalMeasure 1 1` and
`ν = logNormalMeasure 2 1` with `K = 3` strikes `ω = ![2, 5, 10]`: verifies atomlessness and
finite second moment of `ρ`, strict no-arbitrage and uniform Slater feasibility of `ν`'s call
prices, existence of the global dual-optimal 3-ReLU transport map, and strong duality. -/
theorem witness_multiRelu_logNormal :
    let ρ : Measure ℝ := TauCeti.Probability.logNormalMeasure 1 1
    let ν : Measure ℝ := TauCeti.Probability.logNormalMeasure 2 1
    let ω : Fin 3 → ℝ := ![2, 5, 10]
    let fBar : Fin 3 → ℝ := fun k ↦ ∫ y, multiRelu ω k y ∂ν
    let cHalf : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)
    IsProbabilityMeasure ρ ∧ NullSingletonClass ρ ∧ TauCeti.HasFiniteMoment 2 ρ ∧
      ExpectationConstrained (multiRelu ω) fBar ν ∧
      IsStrictNoArbitragePrices ω fBar ∧ IsSlaterReluTarget ω fBar ∧
      ∃ lamStar : Fin 3 → ℝ,
        let T := dualOptimalMap ω lamStar
        IsMaxOn (dualFunctional ρ ω fBar) Set.univ lamStar ∧
          ExpectationConstrained (multiRelu ω) fBar (ρ.map T) ∧
          (IsConstrainedMongeMinimizer cHalf ρ (multiRelu ω) fBar T ∧
            IsConstrainedKantorovichMinimizer cHalf ρ (multiRelu ω) fBar (ρ.map T)) ∧
          Monotone T ∧
          ENNReal.ofReal (dualFunctional ρ ω fBar lamStar) =
            constrainedKantorovichCost cHalf ρ (multiRelu ω) fBar ∧
          ENNReal.ofReal (dualFunctional ρ ω fBar lamStar) =
            constrainedMongeCost cHalf ρ (multiRelu ω) fBar := by
  intro ρ ν ω fBar cHalf
  have hprob_ρ : IsProbabilityMeasure ρ := inferInstance
  have hprob_ν : IsProbabilityMeasure ν := inferInstance
  have hns_ρ : NullSingletonClass ρ := by
    refine ⟨fun x ↦ ?_⟩
    dsimp only [ρ]
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity 1 one_ne_zero]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  have hmom_ρ : TauCeti.HasFiniteMoment 2 ρ := hasFiniteMoment_two_logNormalMeasure 1 1
  have hmom_ν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_logNormalMeasure 2 1
  have hfeas_ν : ExpectationConstrained (multiRelu ω) fBar ν := by
    rw [expectationConstrained_iff]
    exact ⟨hprob_ν, fun k ↦ ⟨integrable_multiRelu_of_moment2 hmom_ν ω k, rfl⟩⟩
  have hω : StrictMono ω := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ω] <;> norm_num
  have hsupp_ν : ν.support = Set.Ici 0 :=
    TauCeti.Probability.support_logNormalMeasure 2 one_ne_zero
  have hpos_Ioo : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < ν (Set.Ioo a b) := fun {a b} ha hab ↦
    (Measure.mem_support_iff_forall _).mp
      (hsupp_ν ▸ (Set.mem_Ici.mpr (by linarith) : (a + b) / 2 ∈ Set.Ici (0 : ℝ)))
      (Set.Ioo a b) (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hω0 : ω 0 = 2 := rfl
  have hω1 : ω 1 = 5 := rfl
  have hω2 : ω 2 = 10 := rfl
  have hlo : 0 < ν (Set.Iio (ω 0)) := by
    rw [hω0]
    exact (hpos_Ioo le_rfl (by norm_num)).trans_le (measure_mono fun _ hx ↦ hx.2)
  have hmid : ∀ (k : ℕ) (hk : k + 1 < 3),
      0 < ν (Set.Ioo (ω ⟨k, Nat.lt_of_succ_lt hk⟩) (ω ⟨k + 1, hk⟩)) := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa [hω0, hω1] using hpos_Ioo (by norm_num) (by norm_num : (2 : ℝ) < 5)
    · simpa [hω1, hω2] using hpos_Ioo (by norm_num) (by norm_num : (5 : ℝ) < 10)
  have hhi : 0 < ν (Set.Ioi (ω 2)) := by
    rw [hω2]
    exact (hpos_Ioo (by norm_num) (by norm_num : (10 : ℝ) < 11)).trans_le
      (measure_mono fun _ hx ↦ hx.1)
  have hna : IsStrictNoArbitragePrices ω fBar :=
    isStrictNoArbitragePrices_of_open_support (by omega) hω hfeas_ν hlo hmid hhi
  have hslater : IsSlaterReluTarget ω fBar := isSlaterReluTarget_of_strictNoArbitrage hω hna
  obtain ⟨lamStar, hmax, hfeas, hopt, hmono⟩ :=
    exists_kRelu_optimalMap_of_strictNoArbitrage hmom_ρ hω hna
  obtain ⟨hd_k, hd_m⟩ := dualFunctional_eq_constrainedCost_of_isMaxOn hmom_ρ hmax
  exact ⟨hprob_ρ, hns_ρ, hmom_ρ, hfeas_ν, hna, hslater, lamStar, hmax, hfeas, hopt, hmono,
    hd_k, hd_m⟩

end JointWitnesses

end Papers.arxiv_2601_06830
