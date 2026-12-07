module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_10764.MetricsProgram

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Independence.Integration

/-!
# Mean-SIR Upper Bound, Spectral Harmonic Mean, Hierarchical Separability, and Cox Robustness

Formalizes Sections III-D, III-E (per-platform spatial processing), and III-F of
`arXiv:2607.10764v1` under standard Lean axioms.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- Theorem 3 (Section III-D, lines 1801–1855): `optimalMeanSIR`,
  `posDef_spatialCovarianceMatrix_of_span`, `posDef_spatialCovarianceMatrix_of_isCompact_of_span`,
  `meanSIR_le_optimalMeanSIR`, `meanSIR_eq_optimalMeanSIR_iff`,
  `meanSIR_upper_bound_of_isCompact_of_span`.
- Corollary 4 (Section III-D, lines 1857–1866): `spectralEnergyWeight`,
  `weightedEigenvalueHarmonicMean`, `optimalMeanSIR_eq_sum_eigenvalues`,
  `optimalMeanSIR_eq_div_weightedEigenvalueHarmonicMean`, `optimalMeanSIR_spectral_bounds`,
  `optimalMeanSIR_eq_div_minEigenvalue_iff`.
- Remark 5 and Table I (Sections II-A, III-E, lines 1043–1071, 2115–2183):
  `optimalMeanSIR_hierarchicalSteeringVec`, `optimalMeanSIR_dB_hierarchicalSteeringVec`,
  `optimalMeanSIR_hierarchicalSteeringVec_cancel`, `interPlatformSteeringVec`,
  `hierarchicalJointWeight`, `optimalMeanSIR_interPlatformSteeringVec_le_joint`.
- Section III-F (lines 2236–2291): `effectivePhaseVar`, `perAxisEffectivePhaseVar`,
  `integral_sum_sq_isotropicGaussian3`, `integral_exp_los_isotropicGaussian3`,
  `integral_sum_sq_perAxisGaussian3`, `integral_exp_los_perAxisGaussian3`,
  `abs_range_perturbation_sub_firstOrder_le`, `phasePerturbedVec`, `coxPhasePerturbedMatrix`,
  `coxPhasePerturbedMatrix_expectation`, `integral_re_quadForm_coxPhasePerturbedMatrix`,
  `integral_perturbed_target_power`, `cox_perturbed_sir_ratio_lower_bound`.

## Formalization Notes

Formalizes both the unit-LOS isotropic variance convention `effectivePhaseVar k σ_p =
(k * σ_p)^2 / 3` (where $\mathbb{E}[\|\xi\|^2] = \sigma_p^2$) and the per-axis variance
convention `perAxisEffectivePhaseVar k σ_p = (k * σ_p)^2` (where
$\mathbb{E}[\xi\xi^T] = \sigma_p^2 I_3$).
-/

public section

namespace Papers.arxiv_2607_10764

open MeasureTheory Matrix ProbabilityTheory Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace NNReal Topology

/-! ### 1. Mean-SIR Upper Bound (Section III-D) -/

section UpperBound
variable {M : ℕ} {Rg : Matrix (Fin M) (Fin M) ℂ}

/-- Optimal mean-SIR ceiling $\rho^\star = \mathrm{Re}(a_t^H R_g^{-1} a_t)$. -/
noncomputable def optimalMeanSIR (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t)).re
theorem optimalMeanSIR_def (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ) :
    optimalMeanSIR a_t Rg = (star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t)).re := by rfl

private theorem star_dotProduct_posDef_re_pos (hA : Rg.PosDef) {x : Fin M → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (Rg *ᵥ x)).re ∧ (star x ⬝ᵥ (Rg *ᵥ x)).im = 0 := by
  have hlt := Complex.lt_def.mp (hA.dotProduct_mulVec_pos hx)
  exact ⟨by simpa using hlt.1, by simpa using hlt.2.symm⟩

private theorem star_dotProduct_inv_eq_optimalMeanSIR (a_t : Fin M → ℂ) (hRg : Rg.PosDef) :
    star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t) = (optimalMeanSIR a_t Rg : ℂ) := by
  have hle := Complex.le_def.mp (hRg.inv.posSemidef.dotProduct_mulVec_nonneg a_t)
  exact Complex.ext (by simp [optimalMeanSIR_def]) (by simpa using hle.2.symm)

/-- For positive-definite $R_g$, `optimalMeanSIR a_t Rg` is non-negative. -/
theorem optimalMeanSIR_nonneg (a_t : Fin M → ℂ) (hRg : Rg.PosDef) : 0 ≤ optimalMeanSIR a_t Rg :=
  (RCLike.nonneg_iff.mp (hRg.inv.posSemidef.dotProduct_mulVec_nonneg a_t)).1

/-- For positive-definite $R_g$ and $a_t \neq 0$, `optimalMeanSIR a_t Rg` is strictly positive. -/
theorem optimalMeanSIR_pos {a_t : Fin M → ℂ} (hRg : Rg.PosDef) (ha : a_t ≠ 0) :
    0 < optimalMeanSIR a_t Rg := (star_dotProduct_posDef_re_pos hRg.inv ha).1

private theorem integrableOn_norm_dotProduct_sq_local {Q : Type*} [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ₀) (x : Fin M → ℂ) :
    IntegrableOn (fun q ↦ ‖star (a q) ⬝ᵥ x‖ ^ 2) G μ₀ := by
  have hc : IntegrableOn (fun q ↦ ((‖star (a q) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ)) G μ₀ := by
    have heq : (fun q ↦ ((‖star (a q) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ)) =
        fun q ↦ ∑ i : Fin M, ∑ j : Fin M, star (x i) * (a q i * star (a q j)) * x j := by
      ext q; rw [← quadForm_steeringOuterProd]; simp only [dotProduct, mulVec,
        steeringOuterProd_apply, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
      fun j _ ↦ ((ha i j).const_mul (star (x i))).mul_const (x j)
  exact Complex.reCLM.integrable_comp hc

/-- Strict positive definiteness of `spatialCovarianceMatrix a μ₀ G` when $a$ is continuous and
entrywise integrable on $G$, $\mu_0(G) \in (0, \infty)$, open sets meeting $G$ have positive
measure, and $a(G)$ spans $\mathbb{C}^M$. -/
theorem posDef_spatialCovarianceMatrix_of_span {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q}
    (ha_int : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ₀) (ha_cont : ContinuousOn a G)
    (hμG : 0 < μ₀.real G) (hopen : ∀ U : Set Q, IsOpen U → (U ∩ G).Nonempty → μ₀ (U ∩ G) ≠ 0)
    (hspan : Submodule.span ℂ (a '' G) = ⊤) : (spatialCovarianceMatrix a μ₀ G).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_spatialCovarianceMatrix a μ₀ G, fun x hx ↦ lt_of_le_of_ne
    ((posSemidef_spatialCovarianceMatrix ha_int).dotProduct_mulVec_nonneg x) fun hzero ↦ hx ?_⟩
  have hre0 : (star x ⬝ᵥ (spatialCovarianceMatrix a μ₀ G *ᵥ x)).re = 0 := by simp [← hzero]
  rw [re_quadForm_spatialCovarianceMatrix ha_int x, mul_eq_zero, inv_eq_zero,
    or_iff_right hμG.ne'] at hre0
  have hae : ∀ᵐ q ∂μ₀, q ∈ G → ‖star (a q) ⬝ᵥ x‖ ^ 2 = 0 :=
    ae_imp_of_ae_restrict ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrableOn_norm_dotProduct_sq_local ha_int x)).mp hre0)
  have hvanish : ∀ q ∈ G, star (a q) ⬝ᵥ x = 0 := fun q₀ hq₀ ↦ by
    by_contra hne
    have hg : Continuous fun v : Fin M → ℂ ↦ ‖star v ⬝ᵥ x‖ ^ 2 := by
      simp_rw [dotProduct, Pi.star_apply]; fun_prop
    obtain ⟨U, hUo, hqU, hUs⟩ := continuousOn_iff.mp (hg.comp_continuousOn ha_cont)
      q₀ hq₀ (Ioi 0) isOpen_Ioi (sq_pos_of_pos (norm_pos_iff.mpr hne))
    refine hopen U hUo ⟨q₀, hqU, hq₀⟩ (measure_mono_null (fun q hq ↦ ?_) (ae_iff.mp hae))
    simp only [mem_ofPred_eq, not_imp]; exact ⟨hq.2, (mem_Ioi.mp (hUs hq)).ne'⟩
  have hx0 : star x ⬝ᵥ x = 0 := Submodule.span_induction (p := fun v _ ↦ star x ⬝ᵥ v = 0)
    (by rintro _ ⟨q, hq, rfl⟩; simpa [dotProduct, mul_comm] using congrArg star (hvanish q hq))
    (dotProduct_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
    (fun c _ _ hv ↦ by rw [dotProduct_smul, hv, smul_zero]) (hspan ▸ Submodule.mem_top)
  rwa [(star_dotProduct_self_eq_vecNormSq x).1, Complex.ofReal_eq_zero,
    vecNormSq_eq_zero_iff] at hx0

/-- Compact-region specialization of `posDef_spatialCovarianceMatrix_of_span`. -/
theorem posDef_spatialCovarianceMatrix_of_isCompact_of_span {Q : Type*}
    [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q} (hG : IsCompact G)
    (ha_cont : ContinuousOn a G) (hμG : 0 < μ₀.real G)
    (hopen : ∀ U : Set Q, IsOpen U → (U ∩ G).Nonempty → μ₀ (U ∩ G) ≠ 0)
    (hspan : Submodule.span ℂ (a '' G) = ⊤) : (spatialCovarianceMatrix a μ₀ G).PosDef :=
  posDef_spatialCovarianceMatrix_of_span (fun i j ↦
    ((((continuous_apply i).comp_continuousOn ha_cont).mul
      (((continuous_apply j).comp_continuousOn ha_cont).star))).integrableOn_of_subset_isCompact
      hG hG.measurableSet Subset.rfl (fun htop ↦ hμG.ne' (by simp [Measure.real, htop])))
    ha_cont hμG hopen hspan

private theorem posDef_schur_residual_re (a_t w : Fin M → ℂ) (hRg : Rg.PosDef) :
    (star ((optimalMeanSIR a_t Rg : ℂ) • w - (star a_t ⬝ᵥ w) • (Rg⁻¹ *ᵥ a_t)) ⬝ᵥ
      (Rg *ᵥ ((optimalMeanSIR a_t Rg : ℂ) • w - (star a_t ⬝ᵥ w) • (Rg⁻¹ *ᵥ a_t)))).re =
      optimalMeanSIR a_t Rg *
        (optimalMeanSIR a_t Rg * (star w ⬝ᵥ (Rg *ᵥ w)).re - ‖star a_t ⬝ᵥ w‖ ^ 2) := by
  set ρ := optimalMeanSIR a_t Rg
  have hdet : IsUnit Rg.det := (Matrix.isUnit_iff_isUnit_det Rg).mp hRg.isUnit
  have hRg_v : Rg *ᵥ (Rg⁻¹ *ᵥ a_t) = a_t := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv Rg hdet, one_mulVec]
  have hv_Rg : star (Rg⁻¹ *ᵥ a_t) ⬝ᵥ (Rg *ᵥ w) = star a_t ⬝ᵥ w := by
    rw [dotProduct_mulVec, star_mulVec, hRg.inv.isHermitian.eq, vecMul_vecMul,
      Matrix.nonsing_inv_mul Rg hdet, vecMul_one]
  have hw_at : star w ⬝ᵥ a_t = star (star a_t ⬝ᵥ w) := by simp [dotProduct, mul_comm]
  have hv_at : star (Rg⁻¹ *ᵥ a_t) ⬝ᵥ a_t = (ρ : ℂ) := by
    have hc : star (star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t)) = star (Rg⁻¹ *ᵥ a_t) ⬝ᵥ a_t := by
      simp [dotProduct, mul_comm]
    rw [← hc, star_dotProduct_inv_eq_optimalMeanSIR a_t hRg, RCLike.star_def, Complex.conj_ofReal]
  have hexp : star ((ρ : ℂ) • w - (star a_t ⬝ᵥ w) • (Rg⁻¹ *ᵥ a_t)) ⬝ᵥ
      (Rg *ᵥ ((ρ : ℂ) • w - (star a_t ⬝ᵥ w) • (Rg⁻¹ *ᵥ a_t))) =
      ((ρ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Rg *ᵥ w)) - ((ρ * ‖star a_t ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mulVec_sub, mulVec_smul, hRg_v, star_sub, star_smul, RCLike.star_def,
      Complex.conj_ofReal, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hv_Rg, hw_at, hv_at, Complex.ofReal_pow, Complex.ofReal_mul]
    linear_combination -(ρ : ℂ) * Complex.conj_mul' (star a_t ⬝ᵥ w)
  rw [hexp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.ofReal_re]; ring

/-- Generalized Rayleigh-quotient upper bound $\mathrm{SIR}_{\mathrm{mean}}(w) \le \rho^\star$. -/
theorem meanSIR_le_optimalMeanSIR (a_t : Fin M → ℂ) (hRg : Rg.PosDef) (w : Fin M → ℂ) :
    meanSIR a_t Rg w ≤ optimalMeanSIR a_t Rg := by
  by_cases hw : w = 0; · subst hw; simp [meanSIR_def, optimalMeanSIR_nonneg a_t hRg]
  by_cases ha : a_t = 0; · subst ha; simp [meanSIR_def, optimalMeanSIR_def]
  set u := (optimalMeanSIR a_t Rg : ℂ) • w - (star a_t ⬝ᵥ w) • (Rg⁻¹ *ᵥ a_t)
  have hu : 0 ≤ (star u ⬝ᵥ (Rg *ᵥ u)).re :=
    (RCLike.nonneg_iff.mp (hRg.posSemidef.dotProduct_mulVec_nonneg u)).1
  rw [posDef_schur_residual_re a_t w hRg] at hu
  rw [meanSIR_def, div_le_iff₀ (star_dotProduct_posDef_re_pos hRg hw).1]
  linarith [nonneg_of_mul_nonneg_right hu (optimalMeanSIR_pos hRg ha)]

/-- For $R_g \succ 0$, $a_t \neq 0$, and $w \neq 0$, $\mathrm{SIR}_{\mathrm{mean}}(w) = \rho^\star$
iff $w = c \, R_g^{-1} a_t$ for some $c \neq 0$. -/
theorem meanSIR_eq_optimalMeanSIR_iff {a_t : Fin M → ℂ} (hRg : Rg.PosDef) (ha : a_t ≠ 0)
    {w : Fin M → ℂ} (hw : w ≠ 0) :
    meanSIR a_t Rg w = optimalMeanSIR a_t Rg ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • (Rg⁻¹ *ᵥ a_t) := by
  have hρ : 0 < optimalMeanSIR a_t Rg := optimalMeanSIR_pos hRg ha
  have hden : 0 < (star w ⬝ᵥ (Rg *ᵥ w)).re := (star_dotProduct_posDef_re_pos hRg hw).1
  constructor
  · intro heq; rw [meanSIR_def, div_eq_iff hden.ne'] at heq
    set u := (optimalMeanSIR a_t Rg : ℂ) • w - (star a_t ⬝ᵥ w) • (Rg⁻¹ *ᵥ a_t)
    have hu_re : (star u ⬝ᵥ (Rg *ᵥ u)).re = 0 := by
      rw [posDef_schur_residual_re a_t w hRg, heq, sub_self, mul_zero]
    have hu0 : u = 0 := by
      by_contra hne; exact ((star_dotProduct_posDef_re_pos hRg hne).1).ne' hu_re
    have hρ_ne : (optimalMeanSIR a_t Rg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hw_eq : w = ((star a_t ⬝ᵥ w) / (optimalMeanSIR a_t Rg : ℂ)) • (Rg⁻¹ *ᵥ a_t) := by
      calc w = (optimalMeanSIR a_t Rg : ℂ)⁻¹ • ((optimalMeanSIR a_t Rg : ℂ) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]
        _ = ((star a_t ⬝ᵥ w) / (optimalMeanSIR a_t Rg : ℂ)) • (Rg⁻¹ *ᵥ a_t) := by
            rw [sub_eq_zero.mp hu0, smul_smul, div_eq_inv_mul]
    exact ⟨_, fun hc0 ↦ hw (by rw [hc0, zero_smul] at hw_eq; exact hw_eq), hw_eq⟩
  · rintro ⟨c, hc, rfl⟩; rw [meanSIR_smul_pos a_t Rg _ hc, meanSIR_def]
    have hdet : IsUnit Rg.det := (Matrix.isUnit_iff_isUnit_det Rg).mp hRg.isUnit
    have hRg_v : Rg *ᵥ (Rg⁻¹ *ᵥ a_t) = a_t := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv Rg hdet, one_mulVec]
    have hc' : star (star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t)) = star (Rg⁻¹ *ᵥ a_t) ⬝ᵥ a_t := by
      simp [dotProduct, mul_comm]
    rw [hRg_v, ← hc', star_dotProduct_inv_eq_optimalMeanSIR a_t hRg, RCLike.star_def,
      Complex.conj_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      sq, mul_div_cancel_right₀ _ hρ.ne']

/-- Complete mean-SIR upper-bound theorem on `spatialCovarianceMatrix a μ₀ G` for compact $G$. -/
theorem meanSIR_upper_bound_of_isCompact_of_span {Q : Type*}
    [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q]
    (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q} (hG : IsCompact G)
    (ha_cont : ContinuousOn a G) (hμG : 0 < μ₀.real G)
    (hopen : ∀ U : Set Q, IsOpen U → (U ∩ G).Nonempty → μ₀ (U ∩ G) ≠ 0)
    (hspan : Submodule.span ℂ (a '' G) = ⊤) :
    let Rg := spatialCovarianceMatrix a μ₀ G
    Rg.PosDef ∧ (∀ w : Fin M → ℂ, meanSIR a_t Rg w ≤ optimalMeanSIR a_t Rg) ∧
      (a_t ≠ 0 → ∀ w : Fin M → ℂ, w ≠ 0 →
        (meanSIR a_t Rg w = optimalMeanSIR a_t Rg ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • (Rg⁻¹ *ᵥ a_t))) :=
  let hRg := posDef_spatialCovarianceMatrix_of_isCompact_of_span hG ha_cont hμG hopen hspan
  ⟨hRg, meanSIR_le_optimalMeanSIR a_t hRg, fun ha _ hw ↦ meanSIR_eq_optimalMeanSIR_iff hRg ha hw⟩
end UpperBound

/-! ### 2. Spectral Decomposition and Harmonic Mean Form (Section III-D) -/

section Spectral
variable {M : ℕ} {Rg : Matrix (Fin M) (Fin M) ℂ}

/-- Normalized spectral energy weight $\alpha_i = |v_i^H a_t|^2 / \|a_t\|_2^2$. -/
noncomputable def spectralEnergyWeight (hRg : Rg.PosDef) (a_t : Fin M → ℂ) (i : Fin M) : ℝ :=
  ‖star (hRg.isHermitian.eigenvectorBasis i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 / vecNormSq a_t
theorem spectralEnergyWeight_def (hRg : Rg.PosDef) (a_t : Fin M → ℂ) (i : Fin M) :
    spectralEnergyWeight hRg a_t i =
      ‖star (hRg.isHermitian.eigenvectorBasis i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 / vecNormSq a_t := by rfl

/-- Weighted harmonic mean $H_\alpha = (\sum_{i=1}^M \alpha_i \lambda_i^{-1})^{-1}$. -/
noncomputable def weightedEigenvalueHarmonicMean (hRg : Rg.PosDef) (a_t : Fin M → ℂ) : ℝ :=
  (∑ i : Fin M, spectralEnergyWeight hRg a_t i * (hRg.isHermitian.eigenvalues i)⁻¹)⁻¹
theorem weightedEigenvalueHarmonicMean_def (hRg : Rg.PosDef) (a_t : Fin M → ℂ) :
    weightedEigenvalueHarmonicMean hRg a_t =
      (∑ i : Fin M, spectralEnergyWeight hRg a_t i * (hRg.isHermitian.eigenvalues i)⁻¹)⁻¹ := by rfl

private theorem inner_eigenvectorBasis_eq_star_dotProduct (hRg : Rg.PosDef) (a_t : Fin M → ℂ)
    (i : Fin M) : ⟪hRg.isHermitian.eigenvectorBasis i, WithLp.toLp 2 a_t⟫_ℂ =
      star (hRg.isHermitian.eigenvectorBasis i : Fin M → ℂ) ⬝ᵥ a_t := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem sum_norm_sq_eigenvectorBasis_proj (hRg : Rg.PosDef) (a_t : Fin M → ℂ) :
    ∑ i : Fin M, ‖star (hRg.isHermitian.eigenvectorBasis i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 =
      vecNormSq a_t := by
  have h := hRg.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 a_t)
  rw [EuclideanSpace.norm_sq_eq] at h
  rw [vecNormSq_def]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [← inner_eigenvectorBasis_eq_star_dotProduct hRg a_t i]).trans h

/-- Each spectral energy weight `spectralEnergyWeight hRg a_t i` is non-negative. -/
theorem spectralEnergyWeight_nonneg (hRg : Rg.PosDef) (a_t : Fin M → ℂ) (i : Fin M) :
    0 ≤ spectralEnergyWeight hRg a_t i := div_nonneg (sq_nonneg _) (vecNormSq_nonneg a_t)

/-- When $a_t \neq 0$, the spectral energy weights $\{\alpha_i\}_{i=1}^M$ sum to $1$. -/
theorem sum_spectralEnergyWeight_eq_one (hRg : Rg.PosDef) {a_t : Fin M → ℂ} (ha : a_t ≠ 0) :
    ∑ i : Fin M, spectralEnergyWeight hRg a_t i = 1 := by
  simp_rw [spectralEnergyWeight_def, ← Finset.sum_div]
  rw [sum_norm_sq_eigenvectorBasis_proj hRg a_t, div_self (vecNormSq_pos_iff.mpr ha).ne']

/-- Eigenbasis expansion $\rho^\star = \sum_{i=1}^M |v_i^H a_t|^2 / \lambda_i$. -/
theorem optimalMeanSIR_eq_sum_eigenvalues (a_t : Fin M → ℂ) (hRg : Rg.PosDef) :
    optimalMeanSIR a_t Rg =
      ∑ i : Fin M, ‖star (hRg.isHermitian.eigenvectorBasis i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 /
        hRg.isHermitian.eigenvalues i := by
  set b := hRg.isHermitian.eigenvectorBasis; set lam := hRg.isHermitian.eigenvalues
  have hdet : IsUnit Rg.det := (Matrix.isUnit_iff_isUnit_det Rg).mp hRg.isUnit
  have hinv_eig : ∀ i : Fin M, Rg⁻¹ *ᵥ (b i : Fin M → ℂ) = (lam i : ℂ)⁻¹ • (b i : Fin M → ℂ) :=
    fun i ↦ by
      have hmul := congrArg (Rg⁻¹ *ᵥ ·) (hRg.isHermitian.mulVec_eigenvectorBasis i)
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul Rg hdet, one_mulVec,
        RCLike.real_smul_eq_coe_smul (K := ℂ), mulVec_smul] at hmul
      simp only [RCLike.ofReal_eq_complex_ofReal] at hmul
      have hsc := congrArg ((lam i : ℂ)⁻¹ • ·) hmul.symm
      rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hRg.eigenvalues_pos i).ne'),
        one_smul] at hsc
  have hrepr : a_t = ∑ i : Fin M, (star (b i : Fin M → ℂ) ⬝ᵥ a_t) • (b i : Fin M → ℂ) := by
    have hsum := congrArg WithLp.ofLp (b.sum_repr (WithLp.toLp 2 a_t))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, OrthonormalBasis.repr_apply_apply] at hsum
    exact hsum.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_eigenvectorBasis_eq_star_dotProduct hRg a_t i])
  have hinv_at : Rg⁻¹ *ᵥ a_t =
      ∑ i : Fin M, ((star (b i : Fin M → ℂ) ⬝ᵥ a_t) * (lam i : ℂ)⁻¹) • (b i : Fin M → ℂ) := by
    conv_lhs => rw [hrepr]
    rw [mulVec_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_smul, hinv_eig i, smul_smul]
  rw [optimalMeanSIR_def, hinv_at, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconj : star a_t ⬝ᵥ (b i : Fin M → ℂ) = star (star (b i : Fin M → ℂ) ⬝ᵥ a_t) := by
    simp [dotProduct, mul_comm]
  have hprod : (star (b i : Fin M → ℂ) ⬝ᵥ a_t) * (lam i : ℂ)⁻¹ *
      star (star (b i : Fin M → ℂ) ⬝ᵥ a_t) =
      ((‖star (b i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 / lam i : ℝ) : ℂ) := by
    rw [RCLike.star_def]; push_cast
    linear_combination (lam i : ℂ)⁻¹ * Complex.conj_mul' (star (b i : Fin M → ℂ) ⬝ᵥ a_t)
  rw [dotProduct_smul, smul_eq_mul, hconj, hprod, Complex.ofReal_re]

/-- Harmonic-mean form $\rho^\star = \|a_t\|_2^2 / H_\alpha$ with $H_\alpha > 0$ ($a_t \neq 0$). -/
theorem optimalMeanSIR_eq_div_weightedEigenvalueHarmonicMean (hRg : Rg.PosDef)
    {a_t : Fin M → ℂ} (ha : a_t ≠ 0) :
    0 < weightedEigenvalueHarmonicMean hRg a_t ∧
      optimalMeanSIR a_t Rg = vecNormSq a_t / weightedEigenvalueHarmonicMean hRg a_t := by
  have hnorm_pos : 0 < vecNormSq a_t := vecNormSq_pos_iff.mpr ha
  have hsum_eq : ∑ i : Fin M, spectralEnergyWeight hRg a_t i * (hRg.isHermitian.eigenvalues i)⁻¹ =
      optimalMeanSIR a_t Rg / vecNormSq a_t := by
    rw [optimalMeanSIR_eq_sum_eigenvalues a_t hRg, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [spectralEnergyWeight_def]; ring
  refine ⟨inv_pos.mpr (hsum_eq ▸ div_pos (optimalMeanSIR_pos hRg ha) hnorm_pos), ?_⟩
  rw [weightedEigenvalueHarmonicMean_def, div_inv_eq_mul, hsum_eq, mul_div_cancel₀ _ hnorm_pos.ne']

/-- Extremal eigenvalue sandwich $\|a_t\|_2^2 / \lambda_{\max} \le \rho^\star \le
\|a_t\|_2^2 / \lambda_{\min}$ for $M > 0$ and $R_g \succ 0$. -/
theorem optimalMeanSIR_spectral_bounds [NeZero M] (a_t : Fin M → ℂ) (hRg : Rg.PosDef) :
    vecNormSq a_t / hRg.isHermitian.maxEigenvalue ≤ optimalMeanSIR a_t Rg ∧
      optimalMeanSIR a_t Rg ≤ vecNormSq a_t / hRg.isHermitian.minEigenvalue := by
  rw [optimalMeanSIR_eq_sum_eigenvalues a_t hRg, ← sum_norm_sq_eigenvectorBasis_proj hRg a_t,
    Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      (hRg.eigenvalues_pos i) (hRg.isHermitian.eigenvalues_le_maxEigenvalue i),
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      hRg.minEigenvalue_pos (hRg.isHermitian.minEigenvalue_le_eigenvalues i)⟩

/-- $\rho^\star = \|a_t\|_2^2 / \lambda_{\min}(R_g)$ iff $a_t$ is orthogonal to every eigenvector
with $\lambda_i \neq \lambda_{\min}(R_g)$. -/
theorem optimalMeanSIR_eq_div_minEigenvalue_iff [NeZero M] (a_t : Fin M → ℂ) (hRg : Rg.PosDef) :
    optimalMeanSIR a_t Rg = vecNormSq a_t / hRg.isHermitian.minEigenvalue ↔
      ∀ i : Fin M, hRg.isHermitian.eigenvalues i ≠ hRg.isHermitian.minEigenvalue →
        ‖star (hRg.isHermitian.eigenvectorBasis i : Fin M → ℂ) ⬝ᵥ a_t‖ = 0 := by
  set b := hRg.isHermitian.eigenvectorBasis; set lam := hRg.isHermitian.eigenvalues
  set lam_min := hRg.isHermitian.minEigenvalue
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ ‖star (b i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 * (lam_min⁻¹ - (lam i)⁻¹) := fun i _ ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (inv_anti₀ hRg.minEigenvalue_pos
      (hRg.isHermitian.minEigenvalue_le_eigenvalues i)))
  have hdiff : vecNormSq a_t / lam_min - optimalMeanSIR a_t Rg =
      ∑ i : Fin M, ‖star (b i : Fin M → ℂ) ⬝ᵥ a_t‖ ^ 2 * (lam_min⁻¹ - (lam i)⁻¹) := by
    rw [optimalMeanSIR_eq_sum_eigenvalues a_t hRg, ← sum_norm_sq_eigenvectorBasis_proj hRg a_t,
      Finset.sum_div, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hiff : optimalMeanSIR a_t Rg = vecNormSq a_t / lam_min ↔
      vecNormSq a_t / lam_min - optimalMeanSIR a_t Rg = 0 := ⟨by grind, by grind⟩
  rw [hiff, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun hall i hne ↦ sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right
      fun hsub ↦ hne (inv_injective (sub_eq_zero.mp hsub).symm)), fun hall i _ ↦ ?_⟩
  by_cases hne : lam i = lam_min; · rw [hne, sub_self, mul_zero]
  · rw [hall i hne, sq, zero_mul, zero_mul]
end Spectral

/-! ### 3. Per-Platform Spatial Processing and Hierarchical vs. Joint Coherence -/

private theorem matrix_inv_smul_complex {M : ℕ} (c : ℂ) (A : Matrix (Fin M) (Fin M) ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  cases M with
  | zero => exact Subsingleton.elim _ _
  | succ M' =>
    by_cases hc : c = 0; · subst hc; simp
    by_cases hA : IsUnit A.det
    · exact Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv A hA])
    · have hdet0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
      have hcA : ¬IsUnit (c • A).det := by
        rw [Matrix.det_smul, Fintype.card_fin, hdet0, mul_zero]; exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit A hA,
        Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA, smul_zero]

section Hierarchical
variable {M N : ℕ} {Q : Type*} [MeasurableSpace Q]

/-- Multiplicative separability of `hierarchicalSteeringVec` under target gain $G_{\mathrm{tgt}} \ge
0$ and uniform protection gain $G_{\mathrm{gnd}} > 0$ on measurable $G$. -/
theorem optimalMeanSIR_hierarchicalSteeringVec {G_loc : Fin M → Q → ℝ} (a : Q → Fin M → ℂ)
    (μ₀ : Measure Q) {G : Set Q} (hG : MeasurableSet G) (q_star : Q) {G_tgt G_gnd : ℝ}
    (htgt_nonneg : 0 ≤ G_tgt) (hgnd_pos : 0 < G_gnd)
    (htgt : ∀ m, G_loc m q_star = G_tgt) (hgnd : ∀ m, ∀ q ∈ G, G_loc m q = G_gnd) :
    spatialCovarianceMatrix (hierarchicalSteeringVec G_loc a) μ₀ G =
        (G_gnd : ℂ) • spatialCovarianceMatrix a μ₀ G ∧
      optimalMeanSIR (hierarchicalSteeringVec G_loc a q_star)
          (spatialCovarianceMatrix (hierarchicalSteeringVec G_loc a) μ₀ G) =
        (G_tgt / G_gnd) * optimalMeanSIR (a q_star) (spatialCovarianceMatrix a μ₀ G) := by
  have hcov : spatialCovarianceMatrix (hierarchicalSteeringVec G_loc a) μ₀ G =
      (G_gnd : ℂ) • spatialCovarianceMatrix a μ₀ G := by
    ext i j; simp only [spatialCovarianceMatrix_def, steeringMomentMatrix_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
    have hint_eq : ∫ q in G, hierarchicalSteeringVec G_loc a q i *
          star (hierarchicalSteeringVec G_loc a q j) ∂μ₀ =
        (G_gnd : ℂ) * ∫ q in G, a q i * star (a q j) ∂μ₀ := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun hG fun q hq ↦ ?_
      simp only [hierarchicalSteeringVec_apply, hgnd i q hq, hgnd j q hq, star_mul',
        RCLike.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt G_gnd : ℂ) * (Real.sqrt G_gnd : ℂ) = (G_gnd : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hgnd_pos.le
      linear_combination (a q i * (starRingEnd ℂ) (a q j)) * hsq
    rw [hint_eq]; ring
  refine ⟨hcov, ?_⟩
  have hvec : hierarchicalSteeringVec G_loc a q_star = (Real.sqrt G_tgt : ℂ) • a q_star := by
    ext m; simp [hierarchicalSteeringVec_apply, htgt m]
  set z := star (a q_star) ⬝ᵥ ((spatialCovarianceMatrix a μ₀ G)⁻¹ *ᵥ a q_star)
  rw [hcov, hvec, optimalMeanSIR_def, optimalMeanSIR_def, matrix_inv_smul_complex, smul_mulVec,
    mulVec_smul, star_smul, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsq : (Real.sqrt G_tgt : ℂ) * (Real.sqrt G_tgt : ℂ) = (G_tgt : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt htgt_nonneg
  have hcoeff : (Real.sqrt G_tgt : ℂ) * ((G_gnd : ℂ)⁻¹ * ((Real.sqrt G_tgt : ℂ) * z)) =
      ((G_tgt / G_gnd : ℝ) : ℂ) * z := by push_cast; linear_combination (G_gnd : ℂ)⁻¹ * z * hsq
  rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Decibel separability $10 \log_{10} \rho^\star_{\mathrm{gen}} = 10 \log_{10} \rho^\star +
10 \log_{10}(G_{\mathrm{tgt}} / G_{\mathrm{gnd}})$. -/
theorem optimalMeanSIR_dB_hierarchicalSteeringVec {G_loc : Fin M → Q → ℝ} (a : Q → Fin M → ℂ)
    (μ₀ : Measure Q) {G : Set Q} (hG : MeasurableSet G) (q_star : Q) {G_tgt G_gnd : ℝ}
    (htgt_pos : 0 < G_tgt) (hgnd_pos : 0 < G_gnd)
    (htgt : ∀ m, G_loc m q_star = G_tgt) (hgnd : ∀ m, ∀ q ∈ G, G_loc m q = G_gnd)
    (hρ_pos : 0 < optimalMeanSIR (a q_star) (spatialCovarianceMatrix a μ₀ G)) :
    10 * Real.logb 10 (optimalMeanSIR (hierarchicalSteeringVec G_loc a q_star)
        (spatialCovarianceMatrix (hierarchicalSteeringVec G_loc a) μ₀ G)) =
      10 * Real.logb 10 (optimalMeanSIR (a q_star) (spatialCovarianceMatrix a μ₀ G)) +
        10 * Real.logb 10 (G_tgt / G_gnd) := by
  rw [(optimalMeanSIR_hierarchicalSteeringVec a μ₀ hG q_star htgt_pos.le hgnd_pos htgt hgnd).2,
    Real.logb_mul (div_pos htgt_pos hgnd_pos).ne' hρ_pos.ne']; ring

/-- Exact cancellation of unresolved local subarray gain when $G_m(q^\star) = G_m(q) =
G_{\mathrm{sub}} > 0$ on $G$. -/
theorem optimalMeanSIR_hierarchicalSteeringVec_cancel {G_loc : Fin M → Q → ℝ} (a : Q → Fin M → ℂ)
    (μ₀ : Measure Q) {G : Set Q} (hG : MeasurableSet G) (q_star : Q) {G_sub : ℝ}
    (hsub_pos : 0 < G_sub) (htgt : ∀ m, G_loc m q_star = G_sub)
    (hgnd : ∀ m, ∀ q ∈ G, G_loc m q = G_sub) :
    optimalMeanSIR (hierarchicalSteeringVec G_loc a q_star)
        (spatialCovarianceMatrix (hierarchicalSteeringVec G_loc a) μ₀ G) =
      optimalMeanSIR (a q_star) (spatialCovarianceMatrix a μ₀ G) := by
  rw [(optimalMeanSIR_hierarchicalSteeringVec a μ₀ hG q_star hsub_pos.le hsub_pos htgt hgnd).2,
    div_self hsub_pos.ne', one_mul]

omit [MeasurableSpace Q] in
/-- Effective inter-platform steering $[a_{\mathrm{hier}}(q)]_m = w_{\mathrm{loc}, m}^H
a_{\mathrm{joint}, m}(q)$. -/
def interPlatformSteeringVec (w_loc : Fin M → Fin N → ℂ)
    (a_joint : Q → (Fin M × Fin N) → ℂ) (q : Q) : Fin M → ℂ :=
  fun m ↦ star (w_loc m) ⬝ᵥ fun n ↦ a_joint q (m, n)
omit [MeasurableSpace Q] in
@[simp, grind =]
theorem interPlatformSteeringVec_apply (w_loc : Fin M → Fin N → ℂ)
    (a_joint : Q → (Fin M × Fin N) → ℂ) (q : Q) (m : Fin M) :
    interPlatformSteeringVec w_loc a_joint q m =
      star (w_loc m) ⬝ᵥ fun n ↦ a_joint q (m, n) := by rfl

/-- Flattened joint $MN$-element weight for $(m, n) \mapsto w_m w_{\mathrm{loc}, m, n}$. -/
def hierarchicalJointWeight (w : Fin M → ℂ) (w_loc : Fin M → Fin N → ℂ) : Fin (M * N) → ℂ :=
  fun idx ↦ let mn := finProdFinEquiv.symm idx; w mn.1 * w_loc mn.1 mn.2
theorem hierarchicalJointWeight_def (w : Fin M → ℂ) (w_loc : Fin M → Fin N → ℂ) :
    hierarchicalJointWeight w w_loc =
      fun idx ↦ let mn := finProdFinEquiv.symm idx; w mn.1 * w_loc mn.1 mn.2 := by rfl

omit [MeasurableSpace Q] in
private theorem dotProduct_interPlatformSteeringVec_eq_joint (w_loc : Fin M → Fin N → ℂ)
    (a_joint : Q → (Fin M × Fin N) → ℂ) (w : Fin M → ℂ) (q : Q) :
    star (interPlatformSteeringVec w_loc a_joint q) ⬝ᵥ w =
      star (a_joint q ∘ finProdFinEquiv.symm) ⬝ᵥ hierarchicalJointWeight w w_loc := by
  rw [dotProduct, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Pi.star_apply, Function.comp_apply, Equiv.symm_apply_apply,
    interPlatformSteeringVec_apply, hierarchicalJointWeight_def, dotProduct, star_sum, star_mul',
    star_star, Finset.sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two-tier hierarchical optimal mean SIR never exceeds joint $MN$-element optimal mean SIR. -/
theorem optimalMeanSIR_interPlatformSteeringVec_le_joint (w_loc : Fin M → Fin N → ℂ)
    {a_joint : Q → (Fin M × Fin N) → ℂ} {μ₀ : Measure Q} {G : Set Q} (q_star : Q)
    (ha_joint : ∀ i j, IntegrableOn (fun q ↦ a_joint q i * star (a_joint q j)) G μ₀)
    (hRg_hier : (spatialCovarianceMatrix (interPlatformSteeringVec w_loc a_joint) μ₀ G).PosDef)
    (hRg_joint :
      (spatialCovarianceMatrix (fun q ↦ a_joint q ∘ finProdFinEquiv.symm) μ₀ G).PosDef) :
    optimalMeanSIR (interPlatformSteeringVec w_loc a_joint q_star)
        (spatialCovarianceMatrix (interPlatformSteeringVec w_loc a_joint) μ₀ G) ≤
      optimalMeanSIR (a_joint q_star ∘ finProdFinEquiv.symm)
        (spatialCovarianceMatrix (fun q ↦ a_joint q ∘ finProdFinEquiv.symm) μ₀ G) := by
  set a_hier := interPlatformSteeringVec w_loc a_joint
  set a_flat : Q → Fin (M * N) → ℂ := fun q ↦ a_joint q ∘ finProdFinEquiv.symm
  set Rg_hier := spatialCovarianceMatrix a_hier μ₀ G
  set Rg_joint := spatialCovarianceMatrix a_flat μ₀ G
  by_cases ha0 : a_hier q_star = 0
  · rw [ha0]; simpa [optimalMeanSIR_def] using optimalMeanSIR_nonneg (a_flat q_star) hRg_joint
  set w_mvdr : Fin M → ℂ := Rg_hier⁻¹ *ᵥ a_hier q_star
  have hw_ne : w_mvdr ≠ 0 := fun hw0 ↦ ha0 (by
    have hdet : IsUnit Rg_hier.det := (Matrix.isUnit_iff_isUnit_det Rg_hier).mp hRg_hier.isUnit
    have heq : Rg_hier *ᵥ w_mvdr = a_hier q_star := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv Rg_hier hdet, one_mulVec]
    rw [hw0, mulVec_zero] at heq; exact heq.symm)
  have ha_flat : ∀ i j, IntegrableOn (fun q ↦ a_flat q i * star (a_flat q j)) G μ₀ :=
    fun i j ↦ ha_joint (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  have ha_hier : ∀ i j, IntegrableOn (fun q ↦ a_hier q i * star (a_hier q j)) G μ₀ := fun i j ↦ by
    have hexp : (fun q ↦ a_hier q i * star (a_hier q j)) = fun q ↦ ∑ n₁ : Fin N, ∑ n₂ : Fin N,
        (star (w_loc i n₁) * w_loc j n₂) * (a_joint q (i, n₁) * star (a_joint q (j, n₂))) := by
      ext q; simp only [a_hier, interPlatformSteeringVec_apply, dotProduct, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]; exact integrable_finsetSum Finset.univ fun n₁ _ ↦ integrable_finsetSum
      Finset.univ fun n₂ _ ↦ (ha_joint (i, n₁) (j, n₂)).const_mul _
  rw [((meanSIR_eq_optimalMeanSIR_iff hRg_hier ha0 hw_ne).mpr
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩).symm, meanSIR_def,
    re_quadForm_spatialCovarianceMatrix ha_hier w_mvdr]
  have hsir : meanSIR (a_flat q_star) Rg_joint (hierarchicalJointWeight w_mvdr w_loc) =
      ‖star (a_hier q_star) ⬝ᵥ w_mvdr‖ ^ 2 /
        ((μ₀.real G)⁻¹ * ∫ q in G, ‖star (a_hier q) ⬝ᵥ w_mvdr‖ ^ 2 ∂μ₀) := by
    rw [meanSIR_def, re_quadForm_spatialCovarianceMatrix ha_flat]
    simp_rw [a_hier, a_flat, dotProduct_interPlatformSteeringVec_eq_joint]
  rw [← hsir]
  exact meanSIR_le_optimalMeanSIR (a_flat q_star) hRg_joint (hierarchicalJointWeight w_mvdr w_loc)
end Hierarchical

/-! ### 4. Gaussian Position-Perturbation Sensitivity and Cox Identity (Section III-F) -/

/-- Effective phase-error variance $\sigma_\phi^2 = (k \sigma_p)^2 / 3$ along a unit LOS vector. -/
noncomputable def effectivePhaseVar (k σ_p : ℝ) : ℝ := (k * σ_p) ^ 2 / 3
theorem effectivePhaseVar_def (k σ_p : ℝ) : effectivePhaseVar k σ_p = (k * σ_p) ^ 2 / 3 := by rfl
/-- `effectivePhaseVar k σ_p` is non-negative. -/
theorem effectivePhaseVar_nonneg (k σ_p : ℝ) : 0 ≤ effectivePhaseVar k σ_p := by
  rw [effectivePhaseVar_def]; positivity

/-- Per-axis Gaussian effective phase-error variance $\sigma_\phi^2 = (k \sigma_p)^2$ when each
coordinate has variance $\sigma_p^2$ ($\mathbb{E}[\xi \xi^T] = \sigma_p^2 I_3$). -/
noncomputable def perAxisEffectivePhaseVar (k σ_p : ℝ) : ℝ := (k * σ_p) ^ 2
theorem perAxisEffectivePhaseVar_def (k σ_p : ℝ) :
    perAxisEffectivePhaseVar k σ_p = (k * σ_p) ^ 2 := by rfl
/-- `perAxisEffectivePhaseVar k σ_p` is non-negative. -/
theorem perAxisEffectivePhaseVar_nonneg (k σ_p : ℝ) : 0 ≤ perAxisEffectivePhaseVar k σ_p := by
  rw [perAxisEffectivePhaseVar_def]; positivity

/-- Quadratic remainder bound $|\|q - (p + \xi)\| - (r - \langle \xi, u \rangle)| \le 2 \|\xi\|^2 /
r$ for $r = \|q - p\| > 0$, $u = r^{-1}(q - p)$, and $\|\xi\| \le r / 2$. -/
theorem abs_range_perturbation_sub_firstOrder_le (q p ξ_vec : EuclideanSpace ℝ (Fin 3))
    (hr : 0 < ‖q - p‖) (hξ : ‖ξ_vec‖ ≤ ‖q - p‖ / 2) :
    let r := ‖q - p‖; let u := r⁻¹ • (q - p)
    |‖q - (p + ξ_vec)‖ - (r - ⟪ξ_vec, u⟫_ℝ)| ≤ 2 * ‖ξ_vec‖ ^ 2 / r := by
  intro r u; set d := q - p; have hr_d : 0 < r := hr; rw [sub_add_eq_sub_sub q p ξ_vec]
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_d]; exact inv_mul_cancel₀ hr_d.ne'
  have hcs : |⟪ξ_vec, u⟫_ℝ| ≤ ‖ξ_vec‖ := by simpa [hu] using abs_real_inner_le_norm ξ_vec u
  have hsum : r ≤ ‖d - ξ_vec‖ + (r - ⟪ξ_vec, u⟫_ℝ) := by
    linarith [hξ, norm_sub_norm_le d ξ_vec, (le_abs_self _).trans hcs]
  have hsq_diff : ‖d - ξ_vec‖ ^ 2 - (r - ⟪ξ_vec, u⟫_ℝ) ^ 2 = ‖ξ_vec‖ ^ 2 - ⟪ξ_vec, u⟫_ℝ ^ 2 := by
    have hin : ⟪d, ξ_vec⟫_ℝ = r * ⟪ξ_vec, u⟫_ℝ := by
      rw [real_inner_comm, show u = r⁻¹ • d from rfl, inner_smul_right,
        mul_inv_cancel_left₀ hr_d.ne']
    rw [norm_sub_sq_real d ξ_vec, hin]
    change r ^ 2 - 2 * (r * ⟪ξ_vec, u⟫_ℝ) + ‖ξ_vec‖ ^ 2 - (r - ⟪ξ_vec, u⟫_ℝ) ^ 2 = _; ring
  set r' := r - ⟪ξ_vec, u⟫_ℝ
  have hdn : 0 ≤ ‖d - ξ_vec‖ - r' := nonneg_of_mul_nonneg_left (by
    have hle : ⟪ξ_vec, u⟫_ℝ ^ 2 ≤ ‖ξ_vec‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith [hsq_diff] : 0 ≤ (‖d - ξ_vec‖ - r') * (‖d - ξ_vec‖ + r')) (hr_d.trans_le hsum)
  rw [abs_of_nonneg hdn, le_div_iff₀ hr_d]
  have hprod : (‖d - ξ_vec‖ - r') * r ≤ ‖ξ_vec‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum hdn).trans (by linarith [hsq_diff, sq_nonneg ⟪ξ_vec, u⟫_ℝ])
  linarith [sq_nonneg ‖ξ_vec‖]

/-- Phase-perturbed steering vector $\hat{v}(\omega)_m = v_m e^{j \delta\phi_m(\omega)}$. -/
noncomputable def phasePerturbedVec {M : ℕ} {Ω : Type*} (v : Fin M → ℂ)
    (δφ : Fin M → Ω → ℝ) (ω : Ω) : Fin M → ℂ := fun m ↦ v m * Complex.exp (Complex.I * (δφ m ω : ℂ))
@[simp, grind =]
theorem phasePerturbedVec_apply {M : ℕ} {Ω : Type*} (v : Fin M → ℂ) (δφ : Fin M → Ω → ℝ) (ω : Ω)
    (m : Fin M) : phasePerturbedVec v δφ ω m = v m * Complex.exp (Complex.I * (δφ m ω : ℂ)) := by
  rfl

/-- Random phase-perturbed matrix $\hat{B}(\omega)_{m, n} = B_{m, n}
e^{j (\delta\phi_m(\omega) - \delta\phi_n(\omega))}$. -/
noncomputable def coxPhasePerturbedMatrix {M : ℕ} {Ω : Type*} (B : Matrix (Fin M) (Fin M) ℂ)
    (δφ : Fin M → Ω → ℝ) (ω : Ω) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m n ↦ B m n * Complex.exp (Complex.I * ((δφ m ω - δφ n ω : ℝ) : ℂ))
@[simp, grind =]
theorem coxPhasePerturbedMatrix_apply {M : ℕ} {Ω : Type*} (B : Matrix (Fin M) (Fin M) ℂ)
    (δφ : Fin M → Ω → ℝ) (ω : Ω) (m n : Fin M) : coxPhasePerturbedMatrix B δφ ω m n =
      B m n * Complex.exp (Complex.I * ((δφ m ω - δφ n ω : ℝ) : ℂ)) := by rfl

/-- `steeringOuterProd (phasePerturbedVec v δφ ω) = coxPhasePerturbedMatrix (steeringOuterProd v)
δφ ω`. -/
theorem steeringOuterProd_phasePerturbedVec {M : ℕ} {Ω : Type*} (v : Fin M → ℂ)
    (δφ : Fin M → Ω → ℝ) (ω : Ω) :
    steeringOuterProd (phasePerturbedVec v δφ ω) =
      coxPhasePerturbedMatrix (steeringOuterProd v) δφ ω := by
  ext m n
  simp only [steeringOuterProd_apply, phasePerturbedVec_apply, coxPhasePerturbedMatrix_apply,
    star_mul', RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp : Complex.exp (Complex.I * (δφ m ω : ℂ)) * Complex.exp (-Complex.I * (δφ n ω : ℂ)) =
      Complex.exp (Complex.I * ((δφ m ω - δφ n ω : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination v m * (starRingEnd ℂ) (v n) * hexp

section GaussianPerturbation
variable {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_sq_zeroMean_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have hint := hX.integrable_comp (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 v] = (v : ℝ) := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  exact ⟨hint, (hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans hvar⟩

/-- Total mean-square displacement $\mathbb{E}[\|\xi\|^2] = \sigma_p^2$ for isotropic 3D Gaussian
coordinates $\xi_j \sim \mathcal{N}(0, \sigma_p^2 / 3)$. -/
theorem integral_sum_sq_isotropicGaussian3 {ξ : Fin 3 → Ω → ℝ} {σ_p : ℝ}
    (h_law : ∀ j : Fin 3, HasLaw (ξ j) (gaussianReal 0 ⟨σ_p ^ 2 / 3, by positivity⟩) P) :
    ∫ ω, (∑ j : Fin 3, ξ j ω ^ 2) ∂P = σ_p ^ 2 := by
  have hsq := fun j : Fin 3 ↦ integral_sq_zeroMean_gaussianReal (h_law j)
  have hval : ∀ j : Fin 3, ∫ ω, ξ j ω ^ 2 ∂P = σ_p ^ 2 / 3 := fun j ↦ (hsq j).2
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hsq j).1]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem integral_cexp_mul_I_zeroMean_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    ∫ ω, Complex.exp ((t * X ω : ℝ) * Complex.I) ∂P = (Real.exp (-(v : ℝ) * t ^ 2 / 2) : ℂ) := by
  have heq := hX.integral_comp (f := fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I))
    (by fun_prop)
  have hcf : ∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) ∂gaussianReal 0 v =
      charFun (gaussianReal 0 v) t := by
    rw [charFun_apply_real]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by push_cast; rfl)
  rw [Function.comp_def] at heq
  rw [heq, hcf, charFun_gaussianReal, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- Line-of-sight phase-factor expectation $\mathbb{E}[e^{-j k \langle \xi, u \rangle}] =
e^{-\sigma_\phi^2 / 2}$ for i.i.d. $\xi_j \sim \mathcal{N}(0, \sigma_p^2 / 3)$ and $\|u\| = 1$. -/
theorem integral_exp_los_isotropicGaussian3 {ξ : Fin 3 → Ω → ℝ} {k σ_p : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (h_indep : iIndepFun ξ P)
    (h_law : ∀ j : Fin 3, HasLaw (ξ j) (gaussianReal 0 ⟨σ_p ^ 2 / 3, by positivity⟩) P) :
    ∫ ω, Complex.exp (-Complex.I * (k : ℂ) * ((∑ j : Fin 3, u.ofLp j * ξ j ω : ℝ) : ℂ)) ∂P =
      (Real.exp (-effectivePhaseVar k σ_p / 2) : ℂ) := by
  set v_p : ℝ≥0 := ⟨σ_p ^ 2 / 3, by positivity⟩
  let f : Fin 3 → ℝ → ℂ := fun j x ↦ Complex.exp (((-k * u.ofLp j) * x : ℝ) * Complex.I)
  have hrewrite : ∀ ω, Complex.exp (-Complex.I * (k : ℂ) *
      ((∑ j : Fin 3, u.ofLp j * ξ j ω : ℝ) : ℂ)) = ∏ j : Fin 3, f j (ξ j ω) := fun ω ↦ by
    dsimp only [f]; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrewrite]
  rw [h_indep.integral_fun_prod_comp (fun j ↦ (h_law j).aemeasurable) (fun j ↦ by fun_prop)]
  have hcoord : ∀ j, ∫ ω, f j (ξ j ω) ∂P = (Real.exp (-(v_p : ℝ) * (-k * u.ofLp j) ^ 2 / 2) : ℂ) :=
    fun j ↦ integral_cexp_mul_I_zeroMean_gaussianReal (h_law j) (-k * u.ofLp j)
  simp_rw [hcoord, Complex.ofReal_exp, ← Complex.exp_sum]; congr 1; rw [← Complex.ofReal_sum]
  congr 1
  have hu_sq : ∑ j : Fin 3, u.ofLp j ^ 2 = 1 := by
    have hnsq := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
  have hfactor : (∑ j : Fin 3, -(v_p : ℝ) * (-k * u.ofLp j) ^ 2 / 2) =
      (-(v_p : ℝ) * k ^ 2 / 2) * ∑ j : Fin 3, u.ofLp j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, hu_sq, mul_one, show (v_p : ℝ) = σ_p ^ 2 / 3 from rfl, effectivePhaseVar_def]; ring

/-- Total mean-square displacement $\mathbb{E}[\|\xi\|^2] = 3 \sigma_p^2$ under the per-axis
Gaussian convention $\xi_j \sim \mathcal{N}(0, \sigma_p^2)$ ($\mathbb{E}[\xi \xi^T] = \sigma_p^2
I_3$). -/
theorem integral_sum_sq_perAxisGaussian3 {ξ : Fin 3 → Ω → ℝ} {σ_p : ℝ}
    (h_law : ∀ j : Fin 3, HasLaw (ξ j) (gaussianReal 0 ⟨σ_p ^ 2, by positivity⟩) P) :
    ∫ ω, (∑ j : Fin 3, ξ j ω ^ 2) ∂P = 3 * σ_p ^ 2 := by
  have hsq := fun j : Fin 3 ↦ integral_sq_zeroMean_gaussianReal (h_law j)
  have hval : ∀ j : Fin 3, ∫ ω, ξ j ω ^ 2 ∂P = σ_p ^ 2 := fun j ↦ (hsq j).2
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hsq j).1]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Line-of-sight phase-factor expectation $\mathbb{E}[e^{-j k \langle \xi, u \rangle}] =
e^{-(k \sigma_p)^2 / 2}$ under the per-axis Gaussian convention $\xi_j \sim \mathcal{N}(0,
\sigma_p^2)$ and $\|u\| = 1$. -/
theorem integral_exp_los_perAxisGaussian3 {ξ : Fin 3 → Ω → ℝ} {k σ_p : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (h_indep : iIndepFun ξ P)
    (h_law : ∀ j : Fin 3, HasLaw (ξ j) (gaussianReal 0 ⟨σ_p ^ 2, by positivity⟩) P) :
    ∫ ω, Complex.exp (-Complex.I * (k : ℂ) * ((∑ j : Fin 3, u.ofLp j * ξ j ω : ℝ) : ℂ)) ∂P =
      (Real.exp (-perAxisEffectivePhaseVar k σ_p / 2) : ℂ) := by
  set v_p : ℝ≥0 := ⟨σ_p ^ 2, by positivity⟩
  let f : Fin 3 → ℝ → ℂ := fun j x ↦ Complex.exp (((-k * u.ofLp j) * x : ℝ) * Complex.I)
  have hrewrite : ∀ ω, Complex.exp (-Complex.I * (k : ℂ) *
      ((∑ j : Fin 3, u.ofLp j * ξ j ω : ℝ) : ℂ)) = ∏ j : Fin 3, f j (ξ j ω) := fun ω ↦ by
    dsimp only [f]; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrewrite]
  rw [h_indep.integral_fun_prod_comp (fun j ↦ (h_law j).aemeasurable) (fun j ↦ by fun_prop)]
  have hcoord : ∀ j, ∫ ω, f j (ξ j ω) ∂P = (Real.exp (-(v_p : ℝ) * (-k * u.ofLp j) ^ 2 / 2) : ℂ) :=
    fun j ↦ integral_cexp_mul_I_zeroMean_gaussianReal (h_law j) (-k * u.ofLp j)
  simp_rw [hcoord, Complex.ofReal_exp, ← Complex.exp_sum]; congr 1; rw [← Complex.ofReal_sum]
  congr 1
  have hu_sq : ∑ j : Fin 3, u.ofLp j ^ 2 = 1 := by
    have hnsq := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at hnsq
    simpa [Real.norm_eq_abs, sq_abs] using hnsq.symm
  have hfactor : (∑ j : Fin 3, -(v_p : ℝ) * (-k * u.ofLp j) ^ 2 / 2) =
      (-(v_p : ℝ) * k ^ 2 / 2) * ∑ j : Fin 3, u.ofLp j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, hu_sq, mul_one, show (v_p : ℝ) = σ_p ^ 2 from rfl, perAxisEffectivePhaseVar_def]
  ring

variable [IsProbabilityMeasure P] {δφ : Fin M → Ω → ℝ} {v_φ : ℝ≥0} {σ_φ : ℝ}

/-- Cox's exact expectation identity $\mathbb{E}[\hat{B}] = e^{-\sigma_\phi^2} B +
(1 - e^{-\sigma_\phi^2}) \mathrm{diag}(B)$ for i.i.d. $\delta\phi_m \sim \mathcal{N}(0,
\sigma_\phi^2)$. -/
theorem coxPhasePerturbedMatrix_expectation (B : Matrix (Fin M) (Fin M) ℂ)
    (hv : (v_φ : ℝ) = σ_φ ^ 2) (h_indep : iIndepFun δφ P)
    (h_law : ∀ m : Fin M, HasLaw (δφ m) (gaussianReal 0 v_φ) P) :
    Matrix.of (fun m n ↦ ∫ ω, coxPhasePerturbedMatrix B δφ ω m n ∂P) =
      (Real.exp (-σ_φ ^ 2) : ℂ) • B +
        ((1 - Real.exp (-σ_φ ^ 2) : ℝ) : ℂ) • Matrix.diagonal (Matrix.diag B) := by
  ext m n; by_cases hmn : m = n
  · subst hmn; simp only [Matrix.of_apply, coxPhasePerturbedMatrix_apply, sub_self, mul_zero,
      Complex.exp_zero, mul_one, integral_const, probReal_univ, one_smul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diag_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  · simp only [Matrix.of_apply, coxPhasePerturbedMatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ hmn, smul_eq_mul, mul_zero, add_zero]
    rw [integral_const_mul]
    have hfactor : ∀ ω, Complex.exp (Complex.I * ((δφ m ω - δφ n ω : ℝ) : ℂ)) =
        Complex.exp ((1 * δφ m ω : ℝ) * Complex.I) *
          Complex.exp (((-1) * δφ n ω : ℝ) * Complex.I) := fun ω ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hfactor]
    rw [(h_indep.indepFun hmn).integral_fun_comp_mul_comp
        (f := fun x : ℝ ↦ Complex.exp ((1 * x : ℝ) * Complex.I))
        (g := fun x : ℝ ↦ Complex.exp (((-1) * x : ℝ) * Complex.I))
        (h_law m).aemeasurable (h_law n).aemeasurable (by fun_prop) (by fun_prop),
      integral_cexp_mul_I_zeroMean_gaussianReal (h_law m) 1,
      integral_cexp_mul_I_zeroMean_gaussianReal (h_law n) (-1), hv, ← Complex.ofReal_mul,
      ← Real.exp_add]
    have hexp_eq : -σ_φ ^ 2 * 1 ^ 2 / 2 + -σ_φ ^ 2 * (-1) ^ 2 / 2 = -σ_φ ^ 2 := by ring
    rw [hexp_eq, mul_comm]

private theorem integrable_coxPhasePerturbedMatrix_entry (B : Matrix (Fin M) (Fin M) ℂ)
    (h_law : ∀ m : Fin M, HasLaw (δφ m) (gaussianReal 0 v_φ) P) (m n : Fin M) :
    Integrable (fun ω ↦ coxPhasePerturbedMatrix B δφ ω m n) P := by
  have hexp : Continuous fun x : ℝ ↦ B m n * Complex.exp (Complex.I * (x : ℂ)) := by fun_prop
  refine Integrable.of_bound (hexp.measurable.comp_aemeasurable
    ((h_law m).aemeasurable.sub (h_law n).aemeasurable)).aestronglyMeasurable ‖B m n‖
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [coxPhasePerturbedMatrix_apply, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Quadratic-form expectation $\mathbb{E}[\mathrm{Re}(w^H \hat{B} w)] = e^{-\sigma_\phi^2}
\mathrm{Re}(w^H B w) + (1 - e^{-\sigma_\phi^2}) \mathrm{Re}(w^H \mathrm{diag}(B) w)$. -/
theorem integral_re_quadForm_coxPhasePerturbedMatrix (B : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin M → ℂ) (hv : (v_φ : ℝ) = σ_φ ^ 2) (h_indep : iIndepFun δφ P)
    (h_law : ∀ m : Fin M, HasLaw (δφ m) (gaussianReal 0 v_φ) P) :
    ∫ ω, (star w ⬝ᵥ (coxPhasePerturbedMatrix B δφ ω *ᵥ w)).re ∂P =
      Real.exp (-σ_φ ^ 2) * (star w ⬝ᵥ (B *ᵥ w)).re +
        (1 - Real.exp (-σ_φ ^ 2)) * (star w ⬝ᵥ (Matrix.diagonal (Matrix.diag B) *ᵥ w)).re := by
  have ht : ∀ m n, Integrable (fun ω ↦ star (w m) * (coxPhasePerturbedMatrix B δφ ω m n * w n)) P :=
    fun m n ↦ ((integrable_coxPhasePerturbedMatrix_entry B h_law m n).mul_const _).const_mul _
  have heq_sum : (fun ω ↦ star w ⬝ᵥ (coxPhasePerturbedMatrix B δφ ω *ᵥ w)) = fun ω ↦
      ∑ m : Fin M, ∑ n : Fin M, star (w m) * (coxPhasePerturbedMatrix B δφ ω m n * w n) := by
    ext ω; simp [dotProduct, mulVec, Finset.mul_sum]
  have hci : Integrable (fun ω ↦ star w ⬝ᵥ (coxPhasePerturbedMatrix B δφ ω *ᵥ w)) P := by
    rw [heq_sum]; exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ ht m n
  have hcomm : ∫ ω, (star w ⬝ᵥ (coxPhasePerturbedMatrix B δφ ω *ᵥ w)).re ∂P =
      (∫ ω, star w ⬝ᵥ (coxPhasePerturbedMatrix B δφ ω *ᵥ w) ∂P).re := by
    simpa using Complex.reCLM.integral_comp_comm hci
  have hquad : ∫ ω, star w ⬝ᵥ (coxPhasePerturbedMatrix B δφ ω *ᵥ w) ∂P =
      star w ⬝ᵥ ((Matrix.of fun m n ↦ ∫ ω, coxPhasePerturbedMatrix B δφ ω m n ∂P) *ᵥ w) := by
    rw [congrArg (fun f ↦ ∫ ω, f ω ∂P) heq_sum,
      integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ ht m n]
    simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ ht m n]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, integral_mul_const]
  rw [hcomm, hquad, coxPhasePerturbedMatrix_expectation B hv h_indep h_law, add_mulVec,
    smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Expected target power $\mathbb{E}[|\hat{a}_t^H w|^2] = e^{-\sigma_\phi^2} |a_t^H w|^2 +
(1 - e^{-\sigma_\phi^2}) \sum_{m=1}^M |a_{t, m}|^2 |w_m|^2$. -/
theorem integral_perturbed_target_power (a_t w : Fin M → ℂ) (hv : (v_φ : ℝ) = σ_φ ^ 2)
    (h_indep : iIndepFun δφ P) (h_law : ∀ m : Fin M, HasLaw (δφ m) (gaussianReal 0 v_φ) P) :
    ∫ ω, ‖star (phasePerturbedVec a_t δφ ω) ⬝ᵥ w‖ ^ 2 ∂P =
      Real.exp (-σ_φ ^ 2) * ‖star a_t ⬝ᵥ w‖ ^ 2 +
        (1 - Real.exp (-σ_φ ^ 2)) * ∑ m : Fin M, ‖a_t m‖ ^ 2 * ‖w m‖ ^ 2 := by
  have hpt : ∀ ω, ‖star (phasePerturbedVec a_t δφ ω) ⬝ᵥ w‖ ^ 2 =
      (star w ⬝ᵥ (coxPhasePerturbedMatrix (steeringOuterProd a_t) δφ ω *ᵥ w)).re := fun ω ↦ by
    rw [← steeringOuterProd_phasePerturbedVec, re_quadForm_steeringOuterProd]
  simp_rw [hpt]
  rw [integral_re_quadForm_coxPhasePerturbedMatrix (steeringOuterProd a_t) w hv h_indep h_law,
    re_quadForm_steeringOuterProd]; congr 2
  have hdiag : star w ⬝ᵥ (Matrix.diagonal (Matrix.diag (steeringOuterProd a_t)) *ᵥ w) =
      ((∑ m : Fin M, ‖a_t m‖ ^ 2 * ‖w m‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.star_apply, mulVec_diagonal, Matrix.diag_apply, steeringOuterProd_apply,
      RCLike.star_def, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← Complex.conj_mul', ← Complex.conj_mul']; ring
  rw [hdiag, Complex.ofReal_re]

/-- Conservative Cox phase-perturbation lower bound for the ratio of expected target power to
expected interference leakage when $R_g \succ 0$ and $w \neq 0$. -/
theorem cox_perturbed_sir_ratio_lower_bound (a_t : Fin M → ℂ)
    {Rg : Matrix (Fin M) (Fin M) ℂ} (hRg : Rg.PosDef) {w : Fin M → ℂ} (hw : w ≠ 0)
    (hv : (v_φ : ℝ) = σ_φ ^ 2) (h_indep : iIndepFun δφ P)
    (h_law : ∀ m : Fin M, HasLaw (δφ m) (gaussianReal 0 v_φ) P) :
    (Real.exp (-σ_φ ^ 2) * ‖star a_t ⬝ᵥ w‖ ^ 2) /
        (Real.exp (-σ_φ ^ 2) * (star w ⬝ᵥ (Rg *ᵥ w)).re +
          σ_φ ^ 2 * (star w ⬝ᵥ (Matrix.diagonal (Matrix.diag Rg) *ᵥ w)).re) ≤
      (∫ ω, ‖star (phasePerturbedVec a_t δφ ω) ⬝ᵥ w‖ ^ 2 ∂P) /
        (∫ ω, (star w ⬝ᵥ (coxPhasePerturbedMatrix Rg δφ ω *ᵥ w)).re ∂P) := by
  rw [integral_perturbed_target_power a_t w hv h_indep h_law,
    integral_re_quadForm_coxPhasePerturbedMatrix Rg w hv h_indep h_law]
  have hexp : 0 < Real.exp (-σ_φ ^ 2) := Real.exp_pos _
  have h1_nn : 0 ≤ 1 - Real.exp (-σ_φ ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h1_le : 1 - Real.exp (-σ_φ ^ 2) ≤ σ_φ ^ 2 := by linarith [Real.add_one_le_exp (-σ_φ ^ 2)]
  have hdiag : 0 ≤ (star w ⬝ᵥ (Matrix.diagonal (Matrix.diag Rg) *ᵥ w)).re := by
    have hsum : star w ⬝ᵥ (Matrix.diagonal (Matrix.diag Rg) *ᵥ w) =
        ∑ m : Fin M, star (Pi.single m (w m)) ⬝ᵥ (Rg *ᵥ Pi.single m (w m)) := by
      rw [dotProduct]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mulVec_single, mulVec_diagonal]; ring
    rw [hsum, Complex.re_sum]; exact Finset.sum_nonneg fun m _ ↦
      (RCLike.nonneg_iff.mp (hRg.posSemidef.dotProduct_mulVec_nonneg (Pi.single m (w m)))).1
  have hden : 0 < Real.exp (-σ_φ ^ 2) * (star w ⬝ᵥ (Rg *ᵥ w)).re +
      (1 - Real.exp (-σ_φ ^ 2)) * (star w ⬝ᵥ (Matrix.diagonal (Matrix.diag Rg) *ᵥ w)).re :=
    add_pos_of_pos_of_nonneg (mul_pos hexp (star_dotProduct_posDef_re_pos hRg hw).1)
      (mul_nonneg h1_nn hdiag)
  have hsum_nn : 0 ≤ ∑ m : Fin M, ‖a_t m‖ ^ 2 * ‖w m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (div_le_div_of_nonneg_left (mul_nonneg hexp.le (sq_nonneg _)) hden
      (by linarith [mul_le_mul_of_nonneg_right h1_le hdiag])).trans
    (div_le_div_of_nonneg_right (by linarith [mul_nonneg h1_nn hsum_nn]) hden.le)
end GaussianPerturbation

end Papers.arxiv_2607_10764
