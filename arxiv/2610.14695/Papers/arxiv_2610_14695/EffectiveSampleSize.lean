module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_14695.TiltDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Empirical Effective Sample Size Convergence and Respondent Bound

This module formalizes the effective sample size consequences (Corollary 3.1,
eq. (9), Corollary 3.2) of Section 3.2 of Michael Bücker's
"The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`):

- **Empirical ratio identity and population normalization**:
  `effectiveSampleSize_normalizeWeights_div` and `popESS_div_eq`.
- **Almost sure and in-measure convergence** (Corollary 3.1, eq. (9)):
  `ae_tendsto_empiricalESS_div_of_moments`, `ae_tendsto_empiricalESS_div`,
  `tendstoInMeasure_empiricalESS_div`, and `tendstoInMeasure_empiricalESS_div_infinitePi` via
  `ProbabilityTheory.strong_law_ae` and `ProbabilityTheory.effectiveSampleSize`.
- **Respondent upper bound and sharpness** (Corollary 3.2):
  `popESS_le_mul_responseRate`, `popESS_eq_mul_responseRate_iff`,
  `popESS_le_mul_responseProb_of_condExp`, and `popESS_eq_mul_responseProb_iff_of_condExp`.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory

/-! ### Empirical ESS convergence and sharp upper bound -/

section EffectiveSampleSize

/-- Algebraic identity relating Kish's `effectiveSampleSize (normalizeWeights u) / n` to the
ratio `(n⁻¹ ∑ u_i)² / (n⁻¹ ∑ u_i²)` for `0 < n`. -/
theorem effectiveSampleSize_normalizeWeights_div {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    effectiveSampleSize (normalizeWeights u) / (n : ℝ) =
      ((∑ i : Fin n, u i) / (n : ℝ)) ^ 2 / ((∑ i : Fin n, u i ^ 2) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [effectiveSampleSize_apply]
  simp_rw [normalizeWeights_apply, div_pow, ← Finset.sum_div]
  rw [inv_div]
  by_cases hsum2 : ∑ i : Fin n, u i ^ 2 = 0
  · simp [hsum2]
  · field_simp [hn_ne, hsum2]

/-- For `0 < n`, `popESS n P π₀ w / n` equals the reciprocal of the limiting second-moment
denominator. -/
theorem popESS_div_eq {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (π₀ w : Ω → ℝ) :
    popESS n P π₀ w / (n : ℝ) =
      (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [popESS_apply, div_div, mul_comm _ (n : ℝ), ← div_div, div_self hn_ne, one_div]

private lemma aestronglyMeasurable_empiricalESS_div {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {O : ℕ → Ω' → Ω}
    (hO_law : ∀ i, HasLaw (O i) P P') {wt : Ω → ℝ} (hwt_meas : AEMeasurable wt P) (n : ℕ) :
    AEStronglyMeasurable (fun ω' ↦
      effectiveSampleSize (normalizeWeights (fun i : Fin n ↦ wt (O i ω'))) / (n : ℝ)) P' := by
  have hwt_map : ∀ i : ℕ, AEMeasurable wt (P'.map (O i)) := fun i ↦ by
    rw [(hO_law i).map_eq]; exact hwt_meas
  have hcomp : ∀ i : ℕ, AEStronglyMeasurable (fun ω' ↦ wt (O i ω')) P' := fun i ↦
    ((hwt_map i).comp_aemeasurable (hO_law i).aemeasurable).aestronglyMeasurable
  have hrew : (fun ω' ↦ effectiveSampleSize (normalizeWeights
      (fun i : Fin n ↦ wt (O i ω'))) / (n : ℝ)) =
      fun ω' ↦ (∑ i : Fin n, (wt (O i ω') / ∑ l : Fin n, wt (O l ω')) ^ 2)⁻¹ / (n : ℝ) := by
    ext ω'; simp only [effectiveSampleSize_apply, normalizeWeights_apply]
  have hsum_l : AEStronglyMeasurable (fun ω' ↦ ∑ l : Fin n, wt (O l ω')) P' :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦ hcomp l
  have hsum_sq : AEStronglyMeasurable
      (fun ω' ↦ ∑ i : Fin n, (wt (O i ω') / ∑ l : Fin n, wt (O l ω')) ^ 2) P' :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      AEStronglyMeasurable.pow (AEStronglyMeasurable.div₀ (hcomp i) hsum_l) 2
  rw [hrew]
  exact AEStronglyMeasurable.div₀ (AEStronglyMeasurable.inv₀ hsum_sq) aestronglyMeasurable_const

/-- Moment-based almost sure convergence of `widehat{ESS} / n` (Corollary 3.1) for an i.i.d.
sequence `O : ℕ → Ω' → Ω`. -/
theorem ae_tendsto_empiricalESS_div_of_moments {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (O : ℕ → Ω' → Ω) (hO_law : ∀ i, HasLaw (O i) P P')
    (hO_indep : Pairwise ((· ⟂ᵢ[P'] ·) on O)) {R π₀ w : Ω → ℝ} {γ₀ : ℝ}
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hwt_int : Integrable (fun ω ↦ R ω / expit (γ₀ + w ω)) P)
    (hwt_mean : ∫ ω, R ω / expit (γ₀ + w ω) ∂P = 1)
    (hwt2_int : Integrable (fun ω ↦ R ω / (expit (γ₀ + w ω)) ^ 2) P)
    (hwt2_eq : ∫ ω, R ω / (expit (γ₀ + w ω)) ^ 2 ∂P =
      ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)
    (hD_pos : 0 < ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w) :
    ∀ᵐ ω' ∂P', Tendsto (fun n : ℕ ↦
      effectiveSampleSize (normalizeWeights
        (fun i : Fin n ↦ R (O i ω') / expit (γ₀ + w (O i ω')))) / (n : ℝ)) atTop
      (𝓝 ((∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)⁻¹)) := by
  let wt : Ω → ℝ := fun ω ↦ R ω / expit (γ₀ + w ω)
  let wt2 : Ω → ℝ := fun ω ↦ wt ω ^ 2
  have hwt_meas : AEMeasurable wt P := hwt_int.aestronglyMeasurable.aemeasurable
  have hwt_map : ∀ i, AEMeasurable wt (P'.map (O i)) := fun i ↦ by
    rw [(hO_law i).map_eq]; exact hwt_meas
  have hwt2_ae : wt2 =ᵐ[P] fun ω ↦ R ω / (expit (γ₀ + w ω)) ^ 2 := by
    filter_upwards [hR_bin] with ω hω
    rcases hω with h0 | h1
    · simp [wt2, wt, h0]
    · simp [wt2, wt, h1]
  have hwt2_int' : Integrable wt2 P := hwt2_int.congr hwt2_ae.symm
  have hwt2_meas : AEMeasurable wt2 P := hwt2_int'.aestronglyMeasurable.aemeasurable
  have hwt2_map : ∀ i, AEMeasurable wt2 (P'.map (O i)) := fun i ↦ by
    rw [(hO_law i).map_eq]; exact hwt2_meas
  have hslln1 : ∀ᵐ ω' ∂P', Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, wt (O i ω')) atTop (𝓝 (1 : ℝ)) := by
    have hmean1 : P'[fun ω' ↦ wt (O 0 ω')] = 1 := by
      change ∫ ω', (wt ∘ O 0) ω' ∂P' = 1
      rw [(hO_law 0).integral_comp hwt_int.aestronglyMeasurable, hwt_mean]
    rw [← hmean1]
    refine strong_law_ae (fun i ω' ↦ wt (O i ω')) ((hO_law 0).integrable_comp hwt_int)
      (fun i j hij ↦ (hO_indep hij).comp₀ (hO_law i).aemeasurable (hO_law j).aemeasurable
        (hwt_map i) (hwt_map j))
      (fun i ↦ ((hO_law i).identDistrib (hO_law 0)).comp_of_aemeasurable (hwt_map i))
  let D : ℝ := ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
    (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w
  have hslln2 : ∀ᵐ ω' ∂P', Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, wt2 (O i ω')) atTop (𝓝 D) := by
    have hmean2 : P'[fun ω' ↦ wt2 (O 0 ω')] = D := by
      change ∫ ω', (wt2 ∘ O 0) ω' ∂P' = D
      rw [(hO_law 0).integral_comp hwt2_int'.aestronglyMeasurable, integral_congr_ae hwt2_ae,
        hwt2_eq]
    rw [← hmean2]
    refine strong_law_ae (fun i ω' ↦ wt2 (O i ω')) ((hO_law 0).integrable_comp hwt2_int')
      (fun i j hij ↦ (hO_indep hij).comp₀ (hO_law i).aemeasurable (hO_law j).aemeasurable
        (hwt2_map i) (hwt2_map j))
      (fun i ↦ ((hO_law i).identDistrib (hO_law 0)).comp_of_aemeasurable (hwt2_map i))
  filter_upwards [hslln1, hslln2] with ω' h1 h2
  have hratio := (h1.pow 2).div h2 hD_pos.ne'
  rw [one_pow, one_div] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [effectiveSampleSize_normalizeWeights_div hn (fun i : Fin n ↦ wt (O i ω'))]
  simp only [smul_eq_mul, div_eq_inv_mul, Finset.sum_range]
  rfl

/-- **Almost sure convergence of empirical effective sample size** (Corollary 3.1,
eq. (9)) under conditional mean `P[R | m] =ᵐ[P] π₀` and normalized intercept `γ₀`. -/
theorem ae_tendsto_empiricalESS_div {Ω Ω' : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ω'] (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} (O : ℕ → Ω' → Ω)
    (hO_law : ∀ i, HasLaw (O i) P P') (hO_indep : Pairwise ((· ⟂ᵢ[P'] ·) on O))
    {R π₀ w : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hcond : P[R | m] =ᵐ[P] π₀)
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) (hw_m : AEStronglyMeasurable[m] w P) {γ₀ : ℝ}
    (hγ₀ : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (1 - ∫ ω, π₀ ω ∂P)) :
    ∀ᵐ ω' ∂P', Tendsto (fun n : ℕ ↦
      effectiveSampleSize (normalizeWeights
        (fun i : Fin n ↦ R (O i ω') / expit (γ₀ + w (O i ω')))) / (n : ℝ)) atTop
      (𝓝 ((∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)⁻¹)) := by
  have hresp := response_rate_eq_of_condExp hm hR_meas hR_bin hcond
  have hγ₀_R : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (P.real {ω | R ω = 0}) := by
    rwa [← hresp.2.2]
  obtain ⟨hwt_int, _, hwt_iff⟩ :=
    intercept_eq_iff_of_condExp hm hR_meas hR_bin hcond hπ_meas hπ_ov hmom hw_m γ₀
  obtain ⟨hwt2_int, hwt2_eq⟩ :=
    integral_div_sq_propensity_eq_of_condExp hm hR_meas hR_bin hcond hπ_meas hπ_ov hmom hw_m hγ₀_R
  have hD_pos : 0 < ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w := by
    have hp := integral_pos_of_propensityOverlap hπ_meas hπ_ov
    have hq := one_sub_integral_pos_of_propensityOverlap hπ_meas hπ_ov
    have hΛ := tiltFunctional_pos hπ_ov hmom
    nlinarith [sq_nonneg (1 - ∫ ω, π₀ ω ∂P)]
  exact ae_tendsto_empiricalESS_div_of_moments O hO_law hO_indep hR_bin hwt_int
    (hwt_iff.mpr hγ₀_R) hwt2_int (by rwa [← hresp.2.2] at hwt2_eq) hD_pos

/-- **Convergence in measure of empirical effective sample size** (Corollary 3.1,
eq. (9)): `widehat{ESS} / n →ₚ popESS n P π₀ w / n` as `n → ∞`. -/
theorem tendstoInMeasure_empiricalESS_div {Ω Ω' : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace Ω'] (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (O : ℕ → Ω' → Ω)
    (hO_law : ∀ i, HasLaw (O i) P P') (hO_indep : Pairwise ((· ⟂ᵢ[P'] ·) on O))
    {R π₀ w : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hcond : P[R | m] =ᵐ[P] π₀)
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) (hw_m : AEStronglyMeasurable[m] w P) {γ₀ : ℝ}
    (hγ₀ : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (1 - ∫ ω, π₀ ω ∂P)) :
    TendstoInMeasure P' (fun n ω' ↦
      effectiveSampleSize (normalizeWeights
        (fun i : Fin n ↦ R (O i ω') / expit (γ₀ + w (O i ω')))) / (n : ℝ)) atTop
      (fun _ ↦ (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)⁻¹) := by
  obtain ⟨hwt_int, _, _⟩ :=
    intercept_eq_iff_of_condExp hm hR_meas hR_bin hcond hπ_meas hπ_ov hmom hw_m γ₀
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω' ↦
      effectiveSampleSize (normalizeWeights
        (fun i : Fin n ↦ R (O i ω') / expit (γ₀ + w (O i ω')))) / (n : ℝ)) P' := by
    intro n
    simpa only [] using
      aestronglyMeasurable_empiricalESS_div hO_law hwt_int.aestronglyMeasurable.aemeasurable n
  have hae := ae_tendsto_empiricalESS_div hm O hO_law hO_indep hR_meas hR_bin hcond hπ_meas
    hπ_ov hmom hw_m hγ₀
  exact tendstoInMeasure_of_tendsto_ae hmeas hae

/-- Canonical product-measure instantiation of `tendstoInMeasure_empiricalESS_div` on
`(ℕ → Ω, Measure.infinitePi (fun _ ↦ P))` (Corollary 3.1). -/
theorem tendstoInMeasure_empiricalESS_div_infinitePi {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ w : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hcond : P[R | m] =ᵐ[P] π₀) (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w)
    (hw_m : AEStronglyMeasurable[m] w P) {γ₀ : ℝ}
    (hγ₀ : γ₀ = Real.log (∫ ω, π₀ ω * exp (-w ω) ∂P) - Real.log (1 - ∫ ω, π₀ ω ∂P)) :
    TendstoInMeasure (Measure.infinitePi (fun _ : ℕ ↦ P)) (fun n (ω : ℕ → Ω) ↦
      effectiveSampleSize (normalizeWeights
        (fun i : Fin n ↦ R (ω i) / expit (γ₀ + w (ω i)))) / (n : ℝ)) atTop
      (fun _ ↦ (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)⁻¹) := by
  have hO_law : ∀ i : ℕ, HasLaw (fun ω : ℕ → Ω ↦ ω i) P (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).hasLaw
  have hO_indep : Pairwise ((· ⟂ᵢ[Measure.infinitePi (fun _ : ℕ ↦ P)] ·) on
      fun (i : ℕ) (ω : ℕ → Ω) ↦ ω i) :=
    fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P)
      (X := fun _ (x : Ω) ↦ x) (fun _ ↦ measurable_id)).indepFun hij
  exact tendstoInMeasure_empiricalESS_div hm (fun i (ω : ℕ → Ω) ↦ ω i) hO_law hO_indep hR_meas
    hR_bin hcond hπ_meas hπ_ov hmom hw_m hγ₀

/-- **The effective sample size never exceeds the expected number of respondents**
(Corollary 3.2): `popESS n P π₀ w ≤ n * E[π₀]`. -/
theorem popESS_le_mul_responseRate (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    popESS n P π₀ w ≤ (n : ℝ) * ∫ ω, π₀ ω ∂P := by
  have hp_pos : 0 < ∫ ω, π₀ ω ∂P := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  have hinv_le : 1 / ∫ ω, π₀ ω ∂P ≤ tiltFunctional P π₀ w :=
    inv_responseRate_le_tiltFunctional hπ_meas hπ_ov hmom
  have hdenom_id : ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 * (1 / ∫ ω, π₀ ω ∂P) = 1 / ∫ ω, π₀ ω ∂P := by
    field_simp [hp_pos.ne']; ring
  have hdenom_ge : 1 / ∫ ω, π₀ ω ∂P ≤
      ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w := by
    rw [← hdenom_id]; nlinarith [sq_nonneg (1 - ∫ ω, π₀ ω ∂P)]
  rw [popESS_apply]
  calc (n : ℝ) / (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
          (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)
      ≤ (n : ℝ) / (1 / ∫ ω, π₀ ω ∂P) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (one_div_pos.mpr hp_pos) hdenom_ge
    _ = (n : ℝ) * ∫ ω, π₀ ω ∂P := by rw [one_div, div_inv_eq_mul]

/-- **Sharpness of the respondent bound** (Corollary 3.2): for `0 < n`,
`popESS n P π₀ w = n * E[π₀]` if and only if `w` is `P`-a.s. constant. -/
theorem popESS_eq_mul_responseRate_iff {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) :
    popESS n P π₀ w = (n : ℝ) * ∫ ω, π₀ ω ∂P ↔ ∃ c : ℝ, ∀ᵐ ω ∂P, w ω = c := by
  have hp_pos : 0 < ∫ ω, π₀ ω ∂P := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  have hq_pos : 0 < 1 - ∫ ω, π₀ ω ∂P := one_sub_integral_pos_of_propensityOverlap hπ_meas hπ_ov
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom_id : ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 * (1 / ∫ ω, π₀ ω ∂P) = 1 / ∫ ω, π₀ ω ∂P := by
    field_simp [hp_pos.ne']; ring
  have hinv_le : 1 / ∫ ω, π₀ ω ∂P ≤ tiltFunctional P π₀ w :=
    inv_responseRate_le_tiltFunctional hπ_meas hπ_ov hmom
  have hdenom_pos : 0 < ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
      (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w := by
    have hle : 1 / ∫ ω, π₀ ω ∂P ≤
        ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
          (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w := by
      rw [← hdenom_id]; nlinarith [sq_nonneg (1 - ∫ ω, π₀ ω ∂P)]
    exact lt_of_lt_of_le (one_div_pos.mpr hp_pos) hle
  rw [popESS_apply, ← tiltFunctional_eq_inv_responseRate_iff hπ_meas hπ_ov hmom]
  have hstep1 :
      (n : ℝ) / (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
          (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w) = (n : ℝ) * ∫ ω, π₀ ω ∂P ↔
        ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
          (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w = 1 / ∫ ω, π₀ ω ∂P := by
    constructor
    · intro h
      have hm := congrArg (· * (∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w)) h
      rw [div_mul_cancel₀ _ hdenom_pos.ne'] at hm
      let D : ℝ := ∫ ω, π₀ ω ∂P + 2 * (1 - ∫ ω, π₀ ω ∂P) +
        (1 - ∫ ω, π₀ ω ∂P) ^ 2 * tiltFunctional P π₀ w
      have hm' := congrArg (· / (n : ℝ)) hm
      change (n : ℝ) / (n : ℝ) = ((n : ℝ) * (∫ ω, π₀ ω ∂P) * D) / (n : ℝ) at hm'
      rw [div_self hn_pos.ne', mul_assoc, mul_div_cancel_left₀ _ hn_pos.ne'] at hm'
      have hm'' : D * ∫ ω, π₀ ω ∂P = 1 := by rw [mul_comm]; exact hm'.symm
      exact eq_div_of_mul_eq hp_pos.ne' hm''
    · intro h; rw [h, one_div, div_inv_eq_mul]
  rw [hstep1]
  conv_lhs => rhs; rw [← hdenom_id]
  simp only [add_right_inj, mul_eq_mul_left_iff, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    hq_pos.ne', or_false]

/-- Response-probability version of `popESS_le_mul_responseRate` (Corollary 3.2):
`popESS n P π₀ w ≤ n * P(R = 1)`. -/
theorem popESS_le_mul_responseProb_of_condExp (n : ℕ) {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {R π₀ w : Ω → ℝ}
    (hR_meas : AEStronglyMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hcond : P[R | m] =ᵐ[P] π₀) (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    popESS n P π₀ w ≤ (n : ℝ) * P.real {ω | R ω = 1} := by
  have hresp := response_rate_eq_of_condExp hm hR_meas hR_bin hcond
  rw [← hresp.2.1]
  exact popESS_le_mul_responseRate n hπ_meas hπ_ov hmom

/-- Response-probability sharpness version of `popESS_eq_mul_responseRate_iff`
(Corollary 3.2): for `0 < n`, `popESS n P π₀ w = n * P(R = 1)` iff `w` is a.s.
constant. -/
theorem popESS_eq_mul_responseProb_iff_of_condExp {n : ℕ} (hn : 0 < n) {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {R π₀ w : Ω → ℝ} (hR_meas : AEStronglyMeasurable R P)
    (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1) (hcond : P[R | m] =ᵐ[P] π₀)
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) :
    popESS n P π₀ w = (n : ℝ) * P.real {ω | R ω = 1} ↔ ∃ c : ℝ, ∀ᵐ ω ∂P, w ω = c := by
  have hresp := response_rate_eq_of_condExp hm hR_meas hR_bin hcond
  rw [← hresp.2.1]
  exact popESS_eq_mul_responseRate_iff hn hπ_meas hπ_ov hmom

end EffectiveSampleSize

end Papers.arxiv_2610_14695
