module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.EfficiencyOrtho
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Semiparametric Efficiency Decomposition and Variance Analysis

Computes the second moments of the orthogonal Appendix S3 influence score components `varphiY`,
`varphiT`, and `varphiA`, derives the exact semiparametric efficiency variance formulas for
`eifScoreS3` and `drScore` (including the Bayes-factored representation and reduction to
`sebPaperRHS` when $\pi_S(x, a) = \pi_S(x, j)$), and establishes the variance-reduction identity
and optimality bound for observed-data augmentation `obsAugScore` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03285.integral_varphiY_sq_eq`, `integral_varphiT_sq_eq`,
  `integral_varphiA_sq_eq`, `integral_varphiT_sq_add_varphiA_sq_eq`: second moments of the
  pairwise orthogonal Appendix S3 score components.
- `Papers.arxiv_2605_03285.variance_eifScoreS3_eq`, `variance_eifScoreS3_eq_condProbA`,
  `condExp_boolInd_S_sigmaXZ_ae_eq_of_piS_indep`,
  `variance_eifScoreS3_eq_sebPaperRHS_of_piS_indep`: exact variance of $\varphi_{\mathrm{S3}}$
  and its specialization to `sebPaperRHS`.
- `Papers.arxiv_2605_03285.variance_drScore_eq`,
  `variance_drScore_eq_variance_eifScoreS3_of_areaATE_eq_zero`: exact variance expansion of the
  doubly robust score $\phi_{ij}$.
- `Papers.arxiv_2605_03285.integral_obsAugScore_eq_zero`, `integral_obsAugScore_sq_eq`,
  `integral_eifScoreS3_mul_obsAugScore_eq`, `integral_eifScoreS3_sub_obsAugScore_sq_eq`,
  `integral_eifScoreS3_sub_obsAugScore_sq_le`, `variance_eifScoreS3_sub_obsAugScore_le`:
  observed-data augmentation orthogonal projection and variance reduction.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.4 (`thm:seb`) & Appendix S3 (`main.tex:513-529, 1444-1685`): second-moment
  decomposition of $\varphi_{\mathrm{S3}} = \varphi_Y + \varphi_T + \varphi_A$, exact variance
  formulas, and comparison with `sebPaperRHS` and `drScore`.
- Section 3.4 (`main.tex:725-765`): variance representation of $\phi_{ij} - \tau_j$.

## Formalization Notes

See `README.md#formalization-notes` for details on the missing $\mathbb{P}(S = 1 \mid X, Z) /
\pi_S(X, j)$ factor in `thm:seb` (`sebPaperRHS`) and the $-\tau_j(w_{ij1} + w_{ij2} - 1)$
contribution to the efficient influence function.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_03285

public section

/-! ### Private helpers for measurability, bounds, and survey-to-population transfer -/

section Helpers

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

omit mΩ in
private lemma sigmaXZ_le_sup_A1 {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T : Ω → Bool}
    {Y : Bool → Ω → ℝ} :
    sigmaXZ X Z ≤
      MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔
        sigmaXA X A := by
  have hX : Measurable[sigmaXA X A] X := by
    rw [sigmaXA_def]; exact measurable_fst.comp (comap_measurable _)
  have hZ : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance] Z :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable _)
  rw [sigmaXZ_def]
  exact Measurable.comap_le ((hX.mono le_sup_right le_rfl).prodMk (hZ.mono le_sup_left le_rfl))

private lemma measurable_piS_j_XZ {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {S : Ω → Bool} {πS : 𝒳 → 𝒜 → ℝ} (hπS : IsSamplingProb P X A S πS) (j : 𝒜) :
    Measurable[sigmaXZ X Z] (fun ω ↦ πS (X ω) j) :=
  measurable_sigmaXZ_comp_X X Z
    ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))

omit [MeasurableSpace 𝒜] in
private lemma measurable_piA_j_XZ {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {S : Ω → Bool} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} (hπA₀ : IsSampleAreaProb P X Z A S πA₀) (j : 𝒜) :
    Measurable[sigmaXZ X Z] (fun ω ↦ πA₀ j (X ω) (Z ω)) :=
  measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA₀).1 j)

private lemma measurable_e₀_XZ {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool}
    {e₀ : 𝒳 → 𝒵 → ℝ} (he₀ : IsSamplePropensity P X Z T S e₀) :
    Measurable[sigmaXZ X Z] (fun ω ↦ e₀ (X ω) (Z ω)) :=
  measurable_sigmaXZ_comp (isSamplePropensity_iff.mp he₀).1

private lemma measurable_m₀_XZ {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {T S : Ω → Bool}
    {m₀ : Bool → 𝒳 → 𝒵 → ℝ} {Y' : Ω → ℝ}
    (hm₀ : IsOutcomeRegression P X Z T S Y' m₀) (t : Bool) :
    Measurable[sigmaXZ X Z] (fun ω ↦ m₀ t (X ω) (Z ω)) :=
  measurable_sigmaXZ_comp ((isOutcomeRegression_iff.mp hm₀).1 t)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
private lemma norm_piA_le_one_of_overlap
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) (x : 𝒳) (z : 𝒵) :
    |πA₀ j x z| ≤ 1 := by
  obtain ⟨ε, hε, _, hε_πA₀, _⟩ := hasAreaCausalOverlap_iff.mp hov
  exact abs_le.mpr ⟨by linarith [hε, (hε_πA₀ j x z).1], by linarith [hε, (hε_πA₀ j x z).2]⟩

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] in
private lemma norm_inv_piS_mul_areaProb_sq_le {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ} (hε : 0 < ε) (j : 𝒜) (hε_πS : ∀ x, ε ≤ πS x j)
    (hp_pos : 0 < areaProb P A j) (ω : Ω) :
    ‖((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)⁻¹‖ ≤ (ε * areaProb P A j)⁻¹ ^ 2 := by
  have hden_ge : ε * areaProb P A j ≤ πS (X ω) j * areaProb P A j :=
    mul_le_mul_of_nonneg_right (hε_πS (X ω)) hp_pos.le
  rw [norm_inv, Real.norm_eq_abs, abs_of_pos (mul_pos (sq_pos_of_pos (hε.trans_le (hε_πS (X ω))))
    (sq_pos_of_pos hp_pos)), show ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)⁻¹ =
      ((πS (X ω) j * areaProb P A j)⁻¹) ^ 2 by rw [← mul_pow, inv_pow]]
  exact pow_le_pow_left₀
    (inv_nonneg.mpr (mul_pos (hε.trans_le (hε_πS (X ω))) hp_pos).le)
    (inv_anti₀ (mul_pos hε hp_pos) hden_ge) 2

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜] in
private lemma norm_piA_sq_div_sq_le {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) (hp_pos : 0 < areaProb P A j) (ω : Ω) :
    ‖(πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)‖ ≤
      ((hasAreaCausalOverlap_iff.mp hov).choose * areaProb P A j)⁻¹ ^ 2 := by
  let ε := (hasAreaCausalOverlap_iff.mp hov).choose
  obtain ⟨hε, hε_πS, _, _⟩ := (hasAreaCausalOverlap_iff.mp hov).choose_spec
  have hpos : 0 < (πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2 :=
    mul_pos (sq_pos_of_pos (hε.trans_le (hε_πS j (X ω)).1.le)) (sq_pos_of_pos hp_pos)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
  exact (mul_le_mul
    (by rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (norm_piA_le_one_of_overlap hov j (X ω) (Z ω)))
    (by simpa [Real.norm_eq_abs, abs_of_pos hpos] using
      norm_inv_piS_mul_areaProb_sq_le (X := X) hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω)
    (inv_nonneg.mpr hpos.le) zero_le_one).trans_eq (one_mul _)

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] in
private lemma norm_one_sub_piS_div_le {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ} (hε : 0 < ε) (j : 𝒜)
    (hε_πS : ∀ x, πS x j ∈ Set.Ioo ε (1 - ε)) (hp_pos : 0 < areaProb P A j) (ω : Ω) :
    ‖(1 - πS (X ω) j) / (πS (X ω) j * areaProb P A j)‖ ≤
      (1 + ε) * (ε * areaProb P A j)⁻¹ := by
  have hpos : 0 < πS (X ω) j * areaProb P A j := mul_pos (hε.trans_le (hε_πS (X ω)).1.le) hp_pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
  exact mul_le_mul (abs_le.mpr ⟨by linarith [(hε_πS (X ω)).2], by linarith [(hε_πS (X ω)).1]⟩)
    (inv_anti₀ (mul_pos hε hp_pos) (mul_le_mul_of_nonneg_right (hε_πS (X ω)).1.le hp_pos.le))
    (inv_nonneg.mpr hpos.le) (by positivity)

private lemma integrable_areaInd_div_mul [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} {A : Ω → 𝒜} {f : Ω → ℝ}
    (hA : Measurable A) (j : 𝒜) (hp_pos : 0 < areaProb P A j) (hf : Integrable f P) :
    Integrable (fun ω ↦ areaInd j (A ω) / areaProb P A j * f ω) P :=
  hf.bdd_mul (c := (areaProb P A j)⁻¹)
    ((measurable_areaInd_comp hA j).div_const _).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
      exact (div_le_div_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_areaInd_le_one j (A ω)) hp_pos.le).trans_eq
        (one_div _))

private lemma integrable_boolInd_areaInd_div_mul [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ} (hε : 0 < ε) (hX : Measurable X) (hA : Measurable A)
    (hS : Measurable S) (hπS : IsSamplingProb P X A S πS) (j : 𝒜)
    (hε_πS : ∀ x, ε ≤ πS x j) (hp_pos : 0 < areaProb P A j)
    {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) /
      (πS (X ω) j * areaProb P A j) * f ω) P := by
  have hb_meas : Measurable (fun ω ↦
      (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j)) :=
    ((measurable_boolInd_comp hS).mul (measurable_areaInd_comp hA j)).div
      ((((isSamplingProb_iff.mp hπS).1.comp
        (measurable_id.prodMk measurable_const)).comp hX).mul measurable_const)
  refine hf.bdd_mul (c := (ε * areaProb P A j)⁻¹) hb_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hpos : 0 < πS (X ω) j * areaProb P A j := mul_pos (hε.trans_le (hε_πS (X ω))) hp_pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_mul, div_eq_mul_inv]
  exact (mul_le_mul
    ((mul_le_mul (by simpa [Real.norm_eq_abs] using norm_boolInd_le_one (S ω))
      (by simpa [Real.norm_eq_abs] using norm_areaInd_le_one j (A ω))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (inv_anti₀ (mul_pos hε hp_pos) (mul_le_mul_of_nonneg_right (hε_πS (X ω)) hp_pos.le))
    (inv_nonneg.mpr hpos.le) zero_le_one).trans_eq (one_mul _)

private lemma diff_sq_regularity
    [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) :
    Measurable[sigmaXZ X Z] (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ∧
      MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) 2 P ∧
      Integrable (fun ω ↦ (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2)
        (sampledMeasure P S) ∧
      Integrable (fun ω ↦ (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2) P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hm₀_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 (sampledMeasure P S) := fun t ↦
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov t
  have hdiff_meas : Measurable[sigmaXZ X Z]
      (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) :=
    ((measurable_m₀_XZ hm₀ true).sub (measurable_m₀_XZ hm₀ false)).sub measurable_const
  have hdiff_2Q : MemLp (fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) 2
      (sampledMeasure P S) := ((hm₀_2Q true).sub (hm₀_2Q false)).sub (memLp_const τ)
  have hdiff_2P := memLp_two_of_memLp_two_sampledMeasure hX hZ hA hT hS hY₀_meas hY₁_meas
    hπS hε (fun j' x ↦ (hε_πS j' x).1.le) hA1 hdiff_meas hdiff_2Q
  exact ⟨hdiff_meas, hdiff_2P, hdiff_2Q.integrable_sq, hdiff_2P.integrable_sq⟩

private lemma integrable_condOutcomeVar_div_propensity
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) (t : Bool) :
    Integrable (fun ω ↦
      ((πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) /
        (if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω))) *
        condOutcomeVar P X Z S Y m₀ t ω) (sampledMeasure P S) := by
  obtain ⟨ε, hε, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hw_meas : Measurable[sigmaXZ X Z]
      (fun ω ↦ (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)) :=
    ((measurable_piA_j_XZ hπA₀ j).pow_const 2).div
      (((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const)
  have he_meas : Measurable[sigmaXZ X Z]
      (fun ω ↦ if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω)) := by
    cases t
    · exact measurable_const.sub (measurable_e₀_XZ he₀)
    · exact measurable_e₀_XZ he₀
  have hv_int : Integrable (condOutcomeVar P X Z S Y m₀ t) (sampledMeasure P S) := by
    rw [condOutcomeVar_def]; exact integrable_condExp
  refine hv_int.bdd_mul
    (c := ((hasAreaCausalOverlap_iff.mp hov).choose * areaProb P A j)⁻¹ ^ 2 * ε⁻¹)
    ((hw_meas.div he_meas).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have he_ge : ε ≤ if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω) := by
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hε_e₀ (X ω) (Z ω)).2]
    · exact (hε_e₀ (X ω) (Z ω)).1.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε.trans_le he_ge), div_eq_mul_inv]
  exact mul_le_mul (norm_piA_sq_div_sq_le hov j hp_pos ω) (inv_anti₀ hε he_ge)
    (inv_nonneg.mpr (hε.trans_le he_ge).le) (sq_nonneg _)

private lemma condOutcomeVar_weighted_regularity
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    let g := fun ω ↦ (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
      (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
        condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω)))
    Measurable[sigmaXZ X Z] g ∧ Integrable g (sampledMeasure P S) ∧
      Integrable (fun ω ↦ P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω * g ω) P := by
  intro g
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hw_meas : Measurable[sigmaXZ X Z]
      (fun ω ↦ (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)) :=
    ((measurable_piA_j_XZ hπA₀ j).pow_const 2).div
      (((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const)
  have hv_meas : ∀ t, Measurable[sigmaXZ X Z] (condOutcomeVar P X Z S Y m₀ t) := fun t ↦ by
    rw [condOutcomeVar_def]; exact (stronglyMeasurable_condExp (m := sigmaXZ X Z)).measurable
  have hg_meas : Measurable[sigmaXZ X Z] g :=
    hw_meas.mul (((hv_meas true).div (measurable_e₀_XZ he₀)).add
      ((hv_meas false).div (measurable_const.sub (measurable_e₀_XZ he₀))))
  have h1 := integrable_condOutcomeVar_div_propensity (Y := Y) (m₀ := m₀)
    hX hZ hA hS hπS hπA₀ he₀ hov j true
  have h0 := integrable_condOutcomeVar_div_propensity (Y := Y) (m₀ := m₀)
    hX hZ hA hS hπS hπA₀ he₀ hov j false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
  have hg_Q : Integrable g (sampledMeasure P S) :=
    (h1.add h0).congr (Eventually.of_forall fun ω ↦ by dsimp [g]; ring)
  have hg_P := integrable_of_integrable_sampledMeasure hX hZ hA hT hS hY₀_meas hY₁_meas hπS hε
    (fun j' x ↦ (hε_πS j' x).1.le) hA1 hg_meas hg_Q
  exact ⟨hg_meas, hg_Q, hg_P.bdd_mul (c := 1)
    ((stronglyMeasurable_condExp (m := sigmaXZ X Z)).mono (sigmaXZ_le hX hZ)).aestronglyMeasurable
    (ae_bdd_norm_condExp_of_ae_bdd_norm (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (S ω)))⟩

private lemma integrable_condExp_piA_pow_diff_sq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) (k : ℕ) :
    Integrable (fun ω ↦ P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
      (πA₀ j (X ω) (Z ω)) ^ k / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2) P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨_, _, _, hdiff_P⟩ := diff_sq_regularity hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS he₀ hm₀ hA1 hA2 hov τ
  refine hdiff_P.bdd_mul (c := (ε * areaProb P A j)⁻¹ ^ 2)
    ((((stronglyMeasurable_condExp (m := sigmaXZ X Z)).measurable.mul
      ((measurable_piA_j_XZ hπA₀ j).pow_const k)).div
      (((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const)).mono
      (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable ?_
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm
    (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (S ω))] with ω hSω
  have hpos : 0 < (πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2 :=
    mul_pos (sq_pos_of_pos (hε.trans_le (hε_πS j (X ω)).1.le)) (sq_pos_of_pos hp_pos)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hpos, div_eq_mul_inv]
  exact (mul_le_mul (mul_le_mul hSω
    (pow_le_one₀ (abs_nonneg _) (norm_piA_le_one_of_overlap hov j (X ω) (Z ω)))
    (pow_nonneg (abs_nonneg _) k) zero_le_one)
    (by simpa [Real.norm_eq_abs, abs_of_pos hpos] using
      norm_inv_piS_mul_areaProb_sq_le (X := X) hε j (fun x ↦ (hε_πS j x).1.le) hp_pos ω)
    (inv_nonneg.mpr hpos.le) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by simp)

private lemma sampled_integral_eq_integral_condExp_boolInd_mul
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    {g : Ω → ℝ} (hg_meas : Measurable[sigmaXZ X Z] g)
    (hg_Q : Integrable g (sampledMeasure P S)) :
    P.real {ω | S ω = true} * ∫ ω, g ω ∂(sampledMeasure P S) =
      ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω * g ω ∂P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hg_P : Integrable g P :=
    integrable_of_integrable_sampledMeasure hX hZ hA hT hS hY₀ hY₁ hπS hε
      (fun j' x ↦ (hε_πS j' x).1.le) hA1 hg_meas hg_Q
  have hSg_int : Integrable (fun ω ↦ boolInd (S ω) * g ω) P :=
    hg_P.bdd_mul (c := 1) (measurable_boolInd_comp hS).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (S ω))
  rw [← integral_boolInd_mul_eq hS (sampling_measure_ne_zero_of_overlap hX hA hS hπS hov),
    ← integral_condExp (sigmaXZ_le hX hZ)]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg_meas.stronglyMeasurable
    hSg_int (integrable_boolInd_comp hS))

private lemma integral_sampled_trtInd_mul_sq_resid_eq
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (t : Bool)
    {u : Ω → ℝ} (hu_meas : Measurable[sigmaXZ X Z] u) {cu : ℝ} (hu_bd : ∀ ω, ‖u ω‖ ≤ cu) :
    ∫ ω, u ω * ((if t then boolInd (T ω) else 1 - boolInd (T ω)) *
        (Y t ω - m₀ t (X ω) (Z ω)) ^ 2) ∂(sampledMeasure P S) =
      ∫ ω, u ω * ((if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω)) *
        condOutcomeVar P X Z S Y m₀ t ω) ∂(sampledMeasure P S) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤ mΩ :=
    (hY₀_meas.prodMk hY₁_meas).comap_le
  have hYt_2Q : MemLp (Y t) 2 Q := by
    cases t <;> exact memLp_two_sampledMeasure_of_memLp hS0 (by assumption)
  let D : Ω → ℝ := fun ω ↦ (Y t ω - m₀ t (X ω) (Z ω)) ^ 2
  have hD_int : Integrable D Q := (hYt_2Q.sub (memLp_two_outcomeReg_of_memLp hX hZ hA hT hS
    hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS he₀ hm₀ hA2 hov t)).integrable_sq
  have hD_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω)) inferInstance ⊔ sigmaXZ X Z] D := by
    have hYt_H : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω)) inferInstance] (Y t) := by
      have hm := comap_measurable (m := (inferInstance : MeasurableSpace (ℝ × ℝ)))
        (fun ω ↦ (Y false ω, Y true ω))
      cases t
      · exact measurable_fst.comp hm
      · exact measurable_snd.comp hm
    exact ((hYt_H.mono le_sup_left le_rfl).sub
      ((measurable_m₀_XZ hm₀ t).mono le_sup_right le_rfl)).pow_const 2
  have hB_ind : (T ⁻¹' {t}).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ if t then boolInd (T ω) else 1 - boolInd (T ω) := by
    ext ω; cases t
    · have h1 := one_sub_boolInd_eq_indicator T ω
      change 1 - boolInd (T ω) = (T ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) ω at h1
      simp only [Bool.false_eq_true, ↓reduceIte, h1]
    · exact (boolInd_eq_indicator T ω).symm
  have hce_ind : Q[fun ω ↦ if t then boolInd (T ω) else 1 - boolInd (T ω) | sigmaXZ X Z] =ᵐ[Q]
      fun ω ↦ if t then e₀ (X ω) (Z ω) else 1 - e₀ (X ω) (Z ω) := by
    cases t
    · filter_upwards [condExp_boolInd_eq_one_sub hT hmG, (isSamplePropensity_iff.mp he₀).2]
        with ω h1 h2
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [h1, h2]
    · simpa using (isSamplePropensity_iff.mp he₀).2
  have hsplit := condExp_indicator_mul_of_condIndep (mΩ := mΩ) hT.comap_le hmG hmH
    ((isSampleUnconfounded_iff (mΩ := mΩ)).mp hA2) ⟨{t}, measurableSet_singleton t, rfl⟩
    hD_meas hD_int
  rw [hB_ind] at hsplit
  have hprod_int :
      Integrable (fun ω ↦ (if t then boolInd (T ω) else 1 - boolInd (T ω)) * D ω) Q := by
    cases t
    · exact hD_int.bdd_mul (c := 1)
        (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ abs_le.mpr
          ⟨by dsimp; linarith [boolInd_le_one (T ω)], by dsimp; linarith [boolInd_nonneg (T ω)]⟩)
    · exact hD_int.bdd_mul (c := 1) (measurable_boolInd_comp hT).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (T ω))
  have huprod_int := hprod_int.bdd_mul (c := cu) (hu_meas.mono hmG le_rfl).aestronglyMeasurable
    (Eventually.of_forall hu_bd)
  rw [← integral_condExp hmG]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hu_meas.stronglyMeasurable huprod_int
    hprod_int, hsplit, hce_ind] with ω hp hs hce
  have hp' : Q[fun ω' ↦ u ω' * ((if t then boolInd (T ω') else 1 - boolInd (T ω')) * D ω') |
      sigmaXZ X Z] ω = u ω * Q[fun ω' ↦
        (if t then boolInd (T ω') else 1 - boolInd (T ω')) * D ω' | sigmaXZ X Z] ω := hp
  rw [hp', hs, hce, condOutcomeVar_def]

private lemma condExp_sigmaXA_ae_eq_of_sampled_condExp_ae_eq
    [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ} {e₀ : 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    {f g : Ω → ℝ}
    (hf_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] f)
    (hf_P : Integrable f P) (hg_meas : Measurable[sigmaXA X A] g) (hg_P : Integrable g P)
    (hq : (sampledMeasure P S)[f | sigmaXA X A] =ᵐ[sampledMeasure P S] g) :
    P[f | sigmaXA X A] =ᵐ[P] g := by
  let Q := sampledMeasure P S
  have hmG : sigmaXA X A ≤ mΩ := sigmaXA_le hX hA
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk (hT.prodMk hZ))).comap_le
  have hS_ind : (S ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (S ω) := by
    ext ω; exact (boolInd_eq_indicator S ω).symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmG hf_P (fun _ _ _ ↦ hg_P.integrableOn)
    (fun s hs _ ↦ ?_) hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  let w : Ω → ℝ := fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω / πS (X ω) (A ω)
  have hw_meas : Measurable[sigmaXA X A] w :=
    (Measurable.indicator (m := sigmaXA X A) measurable_const hs).div
      (measurable_sigmaXA_comp (isSamplingProb_iff.mp hπS).1)
  have hw_bd : ∀ ω, ‖w ω‖ ≤ ε⁻¹ := fun ω ↦ by
    by_cases hω : ω ∈ s
    · have hpos : 0 < πS (X ω) (A ω) := hε.trans_le (hε_πS (A ω) (X ω)).1.le
      simp only [w, Set.indicator_of_mem hω, one_div, norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
      exact inv_anti₀ hε (hε_πS (A ω) (X ω)).1.le
    · simp only [w, Set.indicator_of_notMem hω, zero_div, norm_zero]; positivity
  have hreduce : ∀ {h : Ω → ℝ},
      Measurable[MeasurableSpace.comap
        (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] h →
      Integrable h P → ∫ ω in s, h ω ∂P = P.real {ω | S ω = true} * ∫ ω, w ω * h ω ∂Q := by
    intro h hh_meas hh_P
    have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ) hS.comap_le hmG hmH
      ((isSamplingIgnorable_iff (mΩ := mΩ)).mp hA1).symm
      ⟨{true}, measurableSet_singleton true, rfl⟩
      ((hw_meas.mono le_sup_right le_rfl).mul hh_meas)
      (hh_P.bdd_mul (c := ε⁻¹) (hw_meas.mono hmG le_rfl).aestronglyMeasurable
        (Eventually.of_forall hw_bd))
    rw [hS_ind] at hsplit; dsimp only [Pi.mul_apply] at hsplit
    have hce_eq : ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω * (w ω * h ω) ∂P =
        ∫ ω, πS (X ω) (A ω) * (w ω * h ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω; rw [hω]
    have hcancel : (fun ω ↦ πS (X ω) (A ω) * (w ω * h ω)) = s.indicator h := by
      ext ω; have hne : πS (X ω) (A ω) ≠ 0 := (hε.trans_le (hε_πS (A ω) (X ω)).1.le).ne'
      by_cases hω : ω ∈ s <;> simp [w, hω, hne]
    rw [← integral_indicator (hmG s hs), ← hcancel, ← hce_eq, ← hsplit,
      integral_boolInd_mul_eq hS hS0]
  have hf_Q : Integrable f Q := by
    dsimp only [Q]; rw [sampledMeasure_def]; exact integrable_cond_of_integrable hf_P
  rw [hreduce (hg_meas.mono le_sup_right le_rfl) hg_P, hreduce hf_meas hf_P]
  conv_rhs => rw [← integral_condExp hmG]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hw_meas.stronglyMeasurable
    (hf_Q.bdd_mul (c := ε⁻¹) (hw_meas.mono hmG le_rfl).aestronglyMeasurable
      (Eventually.of_forall hw_bd)) hf_Q, hq] with ω hp hqω
  have hp' : Q[fun ω' ↦ w ω' * f ω' | sigmaXA X A] ω = w ω * Q[f | sigmaXA X A] ω := hp
  rw [hp', hqω]

private lemma obsAugWeight_regularity
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {ε : ℝ} (hε : 0 < ε) (hπS : IsSamplingProb P X A S πS) (j : 𝒜)
    (hε_πS : ∀ x, πS x j ∈ Set.Ioo ε (1 - ε)) (hp_pos : 0 < areaProb P A j) :
    let W : Ω → ℝ := fun ω ↦
      areaInd j (A ω) * (1 - πS (X ω) j) / (πS (X ω) j * (areaProb P A j) ^ 2)
    Measurable[sigmaXA X A] W ∧ ∀ ω, ‖W ω‖ ≤ (1 + ε) * (ε * (areaProb P A j) ^ 2)⁻¹ := by
  intro W
  have hA_XA : Measurable[sigmaXA X A] (fun ω ↦ areaInd j (A ω)) :=
    measurable_sigmaXA_comp (f := fun _ a ↦ areaInd j a)
      (measurable_areaInd_comp (measurable_snd : Measurable (fun p : 𝒳 × 𝒜 ↦ p.2)) j)
  have hπ_XA : Measurable[sigmaXA X A] (fun ω ↦ πS (X ω) j) :=
    measurable_sigmaXA_comp_X X A
      ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))
  refine ⟨(hA_XA.mul (measurable_const.sub hπ_XA)).div (hπ_XA.mul measurable_const), fun ω ↦ ?_⟩
  have hpos : 0 < πS (X ω) j * (areaProb P A j) ^ 2 :=
    mul_pos (hε.trans_le (hε_πS (X ω)).1.le) (sq_pos_of_pos hp_pos)
  have hnum : |areaInd j (A ω) * (1 - πS (X ω) j)| ≤ 1 + ε := by
    rw [abs_mul]
    exact (mul_le_mul (by simpa [Real.norm_eq_abs] using norm_areaInd_le_one j (A ω))
      (abs_le.mpr ⟨by linarith [(hε_πS (X ω)).2], by linarith [(hε_πS (X ω)).1]⟩)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
  exact mul_le_mul hnum (inv_anti₀ (mul_pos hε (sq_pos_of_pos hp_pos))
    (mul_le_mul_of_nonneg_right (hε_πS (X ω)).1.le (sq_nonneg _)))
    (inv_nonneg.mpr hpos.le) (by positivity)

end Helpers

/-! ### Second moments of the Appendix S3 score components -/

section SecondMoments

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Second moment of the outcome-residual score component $\varphi_Y$:
$\mathbb{E}[\varphi_Y^2] = \mathbb{E}\big[\frac{\mathbb{P}(S=1 \mid X, Z) \pi_{A,0}(j \mid X, Z)^2}
{\pi_S(X, j)^2 p(j)^2} \big(\frac{\mathbb{V}(Y(1) \mid X, Z)}{e_0(X, Z)} +
\frac{\mathbb{V}(Y(0) \mid X, Z)}{1 - e_0(X, Z)}\big)\big]$. -/
theorem integral_varphiY_sq_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (j : 𝒜) :
    ∫ ω, (varphiY πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)) ^ 2 ∂P =
      ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
        (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
        (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
          condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω))) ∂P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, _, _, hε_e₀⟩ := hasAreaCausalOverlap_iff.mp hov
  let w : Ω → ℝ := fun ω ↦ (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)
  have hw_meas : Measurable[sigmaXZ X Z] w :=
    ((measurable_piA_j_XZ hπA₀ j).pow_const 2).div
      (((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const)
  let u₁ : Ω → ℝ := fun ω ↦ w ω / (e₀ (X ω) (Z ω)) ^ 2
  let u₀ : Ω → ℝ := fun ω ↦ w ω / (1 - e₀ (X ω) (Z ω)) ^ 2
  have hu₁_meas : Measurable[sigmaXZ X Z] u₁ := hw_meas.div ((measurable_e₀_XZ he₀).pow_const 2)
  have hu₀_meas : Measurable[sigmaXZ X Z] u₀ :=
    hw_meas.div ((measurable_const.sub (measurable_e₀_XZ he₀)).pow_const 2)
  let c := ((hasAreaCausalOverlap_iff.mp hov).choose * areaProb P A j)⁻¹ ^ 2
  have hu₁_bd : ∀ ω, ‖u₁ ω‖ ≤ c * ε⁻¹ ^ 2 := fun ω ↦ by
    have he_pos : 0 < (e₀ (X ω) (Z ω)) ^ 2 := sq_pos_of_pos (hε.trans_le (hε_e₀ (X ω) (Z ω)).1.le)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos he_pos, div_eq_mul_inv]
    exact mul_le_mul (norm_piA_sq_div_sq_le hov j hp_pos ω)
      (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr (hε.trans_le
        (hε_e₀ (X ω) (Z ω)).1.le).le) (inv_anti₀ hε (hε_e₀ (X ω) (Z ω)).1.le) 2)
      (inv_nonneg.mpr he_pos.le) (sq_nonneg _)
  have hu₀_bd : ∀ ω, ‖u₀ ω‖ ≤ c * ε⁻¹ ^ 2 := fun ω ↦ by
    have hle : ε ≤ 1 - e₀ (X ω) (Z ω) := by linarith [(hε_e₀ (X ω) (Z ω)).2]
    have h1_pos : 0 < 1 - e₀ (X ω) (Z ω) := hε.trans_le hle
    have he_pos : 0 < (1 - e₀ (X ω) (Z ω)) ^ 2 := sq_pos_of_pos h1_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos he_pos, div_eq_mul_inv]
    exact mul_le_mul (norm_piA_sq_div_sq_le hov j hp_pos ω)
      (by rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr h1_pos.le) (inv_anti₀ hε hle) 2)
      (inv_nonneg.mpr he_pos.le) (sq_nonneg _)
  have hYt_2Q : ∀ t, MemLp (Y t) 2 Q := fun t ↦ by
    cases t <;> exact memLp_two_sampledMeasure_of_memLp hS0 (by assumption)
  have hm_2Q : ∀ t, MemLp (fun ω ↦ m₀ t (X ω) (Z ω)) 2 Q := fun t ↦
    memLp_two_outcomeReg_of_memLp hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS he₀ hm₀ hA2 hov t
  have ht1_int : Integrable
      (fun ω ↦ u₁ ω * (boolInd (T ω) * (Y true ω - m₀ true (X ω) (Z ω)) ^ 2)) Q :=
    (((hYt_2Q true).sub (hm_2Q true)).integrable_sq.bdd_mul (c := 1)
      (measurable_boolInd_comp hT).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (T ω))).bdd_mul (c := c * ε⁻¹ ^ 2)
      (hu₁_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hu₁_bd)
  have ht0_int : Integrable
      (fun ω ↦ u₀ ω * ((1 - boolInd (T ω)) * (Y false ω - m₀ false (X ω) (Z ω)) ^ 2)) Q :=
    (((hYt_2Q false).sub (hm_2Q false)).integrable_sq.bdd_mul (c := 1)
      (measurable_const.sub (measurable_boolInd_comp hT)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ abs_le.mpr
        ⟨by dsimp; linarith [boolInd_le_one (T ω)],
          by dsimp; linarith [boolInd_nonneg (T ω)]⟩)).bdd_mul (c := c * ε⁻¹ ^ 2)
      (hu₀_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable (Eventually.of_forall hu₀_bd)
  have hsq_rew : (fun ω ↦ (varphiY πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)) ^ 2) =
      fun ω ↦ boolInd (S ω) *
        (u₁ ω * (boolInd (T ω) * (Y true ω - m₀ true (X ω) (Z ω)) ^ 2) +
          u₀ ω * ((1 - boolInd (T ω)) * (Y false ω - m₀ false (X ω) (Z ω)) ^ 2)) := by
    ext ω; rw [varphiY_def]
    have hSsq : boolInd (S ω) ^ 2 = boolInd (S ω) := by rw [sq]; exact boolInd_mul_self (S ω)
    cases hTω : T ω <;>
      simp only [realizedOutcome_apply, hTω, boolInd_false, boolInd_true, sub_zero, sub_self,
        zero_mul, zero_div, one_mul] <;> dsimp [u₁, u₀, w]
    · have he_ne : 1 - e₀ (X ω) (Z ω) ≠ 0 := by linarith [(hε_e₀ (X ω) (Z ω)).2]
      field_simp [he_ne]; rw [hSsq]; ring
    · field_simp [(hε.trans_le (hε_e₀ (X ω) (Z ω)).1.le).ne']; rw [hSsq]; ring
  have h1_eq := integral_sampled_trtInd_mul_sq_resid_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS he₀ hm₀ hA2 hov true hu₁_meas hu₁_bd
  have h0_eq := integral_sampled_trtInd_mul_sq_resid_eq hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS he₀ hm₀ hA2 hov false hu₀_meas hu₀_bd
  simp only [↓reduceIte, Bool.false_eq_true] at h1_eq h0_eq
  rw [hsq_rew, integral_boolInd_mul_eq hS hS0, integral_add ht1_int ht0_int, h1_eq, h0_eq]
  obtain ⟨hg_meas, hg_Q, _⟩ := condOutcomeVar_weighted_regularity (m₀ := m₀) (Y := Y)
    hX hZ hA hT hS hY₀_meas hY₁_meas hπS hπA₀ he₀ hA1 hov j
  let g : Ω → ℝ := fun ω ↦ w ω *
    (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
      condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω)))
  have h1_int := integrable_condOutcomeVar_div_propensity (Y := Y) (m₀ := m₀)
    hX hZ hA hS hπS hπA₀ he₀ hov j true
  have h0_int := integrable_condOutcomeVar_div_propensity (Y := Y) (m₀ := m₀)
    hX hZ hA hS hπS hπA₀ he₀ hov j false
  simp only [↓reduceIte, Bool.false_eq_true] at h1_int h0_int
  have hQ_comb : ∫ ω, u₁ ω * (e₀ (X ω) (Z ω) * condOutcomeVar P X Z S Y m₀ true ω) ∂Q +
      ∫ ω, u₀ ω * ((1 - e₀ (X ω) (Z ω)) * condOutcomeVar P X Z S Y m₀ false ω) ∂Q =
      ∫ ω, g ω ∂Q := by
    have h1_eq' : (fun ω ↦ u₁ ω * (e₀ (X ω) (Z ω) * condOutcomeVar P X Z S Y m₀ true ω)) =
        fun ω ↦ w ω / e₀ (X ω) (Z ω) * condOutcomeVar P X Z S Y m₀ true ω := by
      ext ω; dsimp [u₁]; field_simp [(hε.trans_le (hε_e₀ (X ω) (Z ω)).1.le).ne']
    have h0_eq' : (fun ω ↦ u₀ ω * ((1 - e₀ (X ω) (Z ω)) * condOutcomeVar P X Z S Y m₀ false ω)) =
        fun ω ↦ w ω / (1 - e₀ (X ω) (Z ω)) * condOutcomeVar P X Z S Y m₀ false ω := by
      ext ω; have he_ne : 1 - e₀ (X ω) (Z ω) ≠ 0 := by linarith [(hε_e₀ (X ω) (Z ω)).2]
      dsimp [u₀]; field_simp [he_ne]
    rw [h1_eq', h0_eq', ← integral_add h1_int h0_int]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [g]; ring)
  rw [hQ_comb, sampled_integral_eq_integral_condExp_boolInd_mul hX hZ hA hT hS hY₀_meas hY₁_meas
    hπS hov hA1 hg_meas hg_Q]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [g, w]; ring)

/-- Second moment of the treatment-propensity score component $\varphi_T$:
$\mathbb{E}[\varphi_T^2] = \mathbb{E}\big[\frac{\mathbb{P}(S=1 \mid X, Z) \pi_{A,0}(j \mid X, Z)^2}
{\pi_S(X, j)^2 p(j)^2} (m_{1,0}(X, Z) - m_{0,0}(X, Z) - \tau)^2\big]$. -/
theorem integral_varphiT_sq_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀) (τ : ℝ) (j : 𝒜) :
    ∫ ω, (varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω)) ^ 2 ∂P =
      ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
        (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2 ∂P := by
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨hdiff_meas, _, hdiff_sq_Q, _⟩ := diff_sq_regularity hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS he₀ hm₀ hA1 hA2 hov τ
  let w : Ω → ℝ := fun ω ↦ (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)
  have hw_meas : Measurable[sigmaXZ X Z] w :=
    ((measurable_piA_j_XZ hπA₀ j).pow_const 2).div
      (((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const)
  let g : Ω → ℝ := fun ω ↦ w ω * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2
  have hg_meas : Measurable[sigmaXZ X Z] g := hw_meas.mul (hdiff_meas.pow_const 2)
  have hg_Q : Integrable g (sampledMeasure P S) :=
    hdiff_sq_Q.bdd_mul (c := ((hasAreaCausalOverlap_iff.mp hov).choose * areaProb P A j)⁻¹ ^ 2)
      (hw_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_piA_sq_div_sq_le hov j hp_pos ω)
  have hsq_rew : (fun ω ↦ (varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω)) ^ 2) =
      fun ω ↦ boolInd (S ω) * g ω := by
    ext ω; rw [varphiT_def, drWeight₁_def]; have hSsq := boolInd_mul_self (S ω)
    dsimp [g, w]; linear_combination (norm := ring)
      ((πA₀ j (X ω) (Z ω) / (πS (X ω) j * areaProb P A j) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)) ^ 2) * hSsq
  rw [hsq_rew, integral_boolInd_mul_eq hS (sampling_measure_ne_zero_of_overlap hX hA hS hπS hov),
    sampled_integral_eq_integral_condExp_boolInd_mul hX hZ hA hT hS hY₀_meas hY₁_meas
      hπS hov hA1 hg_meas hg_Q]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [g, w]; ring)

/-- Second moment of the area-assignment score component $\varphi_A$:
$\mathbb{E}[\varphi_A^2] = \mathbb{E}\big[\frac{\mathbb{P}(S=1 \mid X, Z)
\pi_{A,0}(j \mid X, Z)(1 - \pi_{A,0}(j \mid X, Z))}{\pi_S(X, j)^2 p(j)^2}
(m_{1,0}(X, Z) - m_{0,0}(X, Z) - \tau)^2\big]$. -/
theorem integral_varphiA_sq_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (τ : ℝ) (j : 𝒜) :
    ∫ ω, (varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) ^ 2 ∂P =
      ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
        (πA₀ j (X ω) (Z ω) * (1 - πA₀ j (X ω) (Z ω))) /
        ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2 ∂P := by
  let Q := sampledMeasure P S
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨hdiff_meas, _, hdiff_sq_Q, _⟩ :=
    diff_sq_regularity hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS he₀ hm₀ hA1 hA2 hov τ
  let h : Ω → ℝ := fun ω ↦ ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2)⁻¹ *
    (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2
  have hh_meas : Measurable[sigmaXZ X Z] h :=
    (((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const).inv.mul
      (hdiff_meas.pow_const 2)
  have hh_Q : Integrable h Q := hdiff_sq_Q.bdd_mul (c := (ε * areaProb P A j)⁻¹ ^ 2)
    (((((measurable_piS_j_XZ hπS j).pow_const 2).mul measurable_const).inv).mono
      (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_inv_piS_mul_areaProb_sq_le hε j
      (fun x ↦ (hε_πS j x).1.le) hp_pos ω)
  have hπA_meas : Measurable[sigmaXZ X Z] (fun ω ↦ πA₀ j (X ω) (Z ω)) :=
    measurable_piA_j_XZ hπA₀ j
  let u : Ω → ℝ := fun ω ↦ (1 - 2 * πA₀ j (X ω) (Z ω)) * h ω
  let v : Ω → ℝ := fun ω ↦ (πA₀ j (X ω) (Z ω)) ^ 2 * h ω
  have hu_meas : Measurable[sigmaXZ X Z] u :=
    (measurable_const.sub (measurable_const.mul hπA_meas)).mul hh_meas
  have hu_Q : Integrable u Q := hh_Q.bdd_mul (c := 3)
    ((measurable_const.sub (measurable_const.mul hπA_meas)).mono
      (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; have hbd := norm_piA_le_one_of_overlap hov j (X ω) (Z ω)
      rw [abs_le] at hbd ⊢; exact ⟨by linarith, by linarith⟩)
  have hv_Q : Integrable v Q := hh_Q.bdd_mul (c := 1)
    ((hπA_meas.pow_const 2).mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (norm_piA_le_one_of_overlap hov j (X ω) (Z ω)))
  have hπu_Q : Integrable (fun ω ↦ πA₀ j (X ω) (Z ω) * u ω) Q := hu_Q.bdd_mul (c := 1)
    (hπA_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact norm_piA_le_one_of_overlap hov j (X ω) (Z ω))
  have hAu_Q : Integrable (fun ω ↦ areaInd j (A ω) * u ω) Q := hu_Q.bdd_mul (c := 1)
    (measurable_areaInd_comp hA j).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_areaInd_le_one j (A ω))
  have hsq_rew : (fun ω ↦ (varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) ^ 2) =
      fun ω ↦ boolInd (S ω) * (areaInd j (A ω) * u ω + v ω) := by
    ext ω; rw [varphiA_def, drWeight₂_def]
    have hSsq : boolInd (S ω) ^ 2 = boolInd (S ω) := by rw [sq]; exact boolInd_mul_self (S ω)
    have hAsq : areaInd j (A ω) ^ 2 = areaInd j (A ω) := by rw [sq]; exact areaInd_mul_self j (A ω)
    calc (boolInd (S ω) / areaProb P A j *
          ((areaInd j (A ω) - πA₀ j (X ω) (Z ω)) / πS (X ω) j) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ)) ^ 2
        = boolInd (S ω) ^ 2 *
            ((areaInd j (A ω) ^ 2 - 2 * areaInd j (A ω) * πA₀ j (X ω) (Z ω) +
              (πA₀ j (X ω) (Z ω)) ^ 2) * h ω) := by dsimp [h]; ring
      _ = boolInd (S ω) * (areaInd j (A ω) * u ω + v ω) := by
          rw [hSsq, hAsq]; dsimp [u, v, h]; ring
  let g : Ω → ℝ := fun ω ↦ πA₀ j (X ω) (Z ω) * (1 - πA₀ j (X ω) (Z ω)) * h ω
  have hg_meas : Measurable[sigmaXZ X Z] g :=
    (hπA_meas.mul (measurable_const.sub hπA_meas)).mul hh_meas
  have hg_eq : (fun ω ↦ πA₀ j (X ω) (Z ω) * u ω + v ω) = g := by ext ω; dsimp [u, v, g]; ring
  rw [hsq_rew, integral_boolInd_mul_eq hS (sampling_measure_ne_zero_of_overlap hX hA hS hπS hov),
    integral_add hAu_Q hv_Q,
    integral_sampled_areaInd_mul_eq hX hZ hA hT hY₀_meas hY₁_meas hπA₀ hA4 j
      (hu_meas.mono le_sup_right le_rfl) hu_Q, ← integral_add hπu_Q hv_Q, hg_eq,
    sampled_integral_eq_integral_condExp_boolInd_mul hX hZ hA hT hS hY₀_meas hY₁_meas
      hπS hov hA1 hg_meas (hg_eq ▸ hπu_Q.add hv_Q)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [g, h]; ring)

/-- Combined second moment of the treatment-propensity and area-assignment score components:
$\mathbb{E}[\varphi_T^2 + \varphi_A^2] = \mathbb{E}\big[\frac{\mathbb{P}(S=1 \mid X, Z)
\pi_{A,0}(j \mid X, Z)}{\pi_S(X, j)^2 p(j)^2}(m_{1,0}(X, Z) - m_{0,0}(X, Z) - \tau)^2\big]$. -/
theorem integral_varphiT_sq_add_varphiA_sq_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (τ : ℝ) (j : 𝒜) :
    ∫ ω, (varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω)) ^ 2 +
        (varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)) ^ 2 ∂P =
      ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
        πA₀ j (X ω) (Z ω) / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
        (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2 ∂P := by
  have h_sum := congrArg₂ (· + ·)
    (integral_varphiT_sq_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov τ j)
    (integral_varphiA_sq_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 τ j)
  rw [← integral_add (memLp_two_varphiT hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
        hπS hπA₀ he₀ hm₀ hA2 hov τ j).integrable_sq
      (memLp_two_varphiA hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
        hπS hπA₀ he₀ hm₀ hA2 hov τ j).integrable_sq] at h_sum
  have h_rhs2_int := integrable_condExp_piA_pow_diff_sq (Y := Y) hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov τ j 2
  have h_rhs1_int := integrable_condExp_piA_pow_diff_sq (Y := Y) hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov τ j 1
  simp only [pow_one] at h_rhs1_int
  have h_diff_int : Integrable (fun ω ↦ P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
      (πA₀ j (X ω) (Z ω) * (1 - πA₀ j (X ω) (Z ω))) / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
      (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - τ) ^ 2) P :=
    (h_rhs1_int.sub h_rhs2_int).congr (Eventually.of_forall fun ω ↦ by dsimp; ring)
  rw [h_sum, ← integral_add h_rhs2_int h_diff_int]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

end SecondMoments

/-! ### Semiparametric efficiency variance formulas -/

section SemiparametricEfficiencyVariance

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Exact semiparametric efficiency variance of $\varphi_{\mathrm{S3}}$ (repairing `thm:seb`
by retaining $\mathbb{P}(S = 1 \mid X, Z) / \pi_S(X, j)$):
$\mathrm{Var}[\varphi_{\mathrm{S3}}(W, \eta_0)] = \mathbb{E}[\varphi_{\mathrm{S3}}^2]$. -/
theorem variance_eifScoreS3_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] =
      ∫ ω,
        P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
          (πA₀ j (X ω) (Z ω)) ^ 2 / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
          (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
            condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω))) +
        P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω *
          πA₀ j (X ω) (Z ω) / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j) ^ 2 ∂P := by
  let τ := areaATE P A Y j
  let fY : Ω → ℝ := fun ω ↦
    varphiY πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)
  let fT : Ω → ℝ := fun ω ↦ varphiT πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (S ω)
  let fA : Ω → ℝ := fun ω ↦ varphiA πS (areaProb P A) m₀ πA₀ τ j (X ω) (Z ω) (A ω) (S ω)
  have hfY_2 : MemLp fY 2 P := memLp_two_varphiY hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov j
  have hfT_2 : MemLp fT 2 P := memLp_two_varphiT hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov τ j
  have hfA_2 : MemLp fA 2 P := memLp_two_varphiA hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov τ j
  rw [variance_of_integral_eq_zero
    (memLp_two_eifScoreS3 hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA2 hov τ j).aemeasurable
    (integral_eifScoreS3_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j)]
  have hsq_expand : (fun ω ↦ (eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ τ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) ^ 2) =
      fun ω ↦ (fY ω ^ 2 + (fT ω ^ 2 + fA ω ^ 2)) +
        (2 * (fY ω * fT ω) + (2 * (fY ω * fA ω) + 2 * (fT ω * fA ω))) := by
    ext ω; rw [eifScoreS3_def]; dsimp [fY, fT, fA]; ring
  have hTA_sq_int : Integrable (fun ω ↦ fT ω ^ 2 + fA ω ^ 2) P :=
    hfT_2.integrable_sq.add hfA_2.integrable_sq
  have hYA_TA_int : Integrable (fun ω ↦ 2 * (fY ω * fA ω) + 2 * (fT ω * fA ω)) P :=
    ((integrable_mul_of_memLp_two hfY_2 hfA_2).const_mul 2).add
      ((integrable_mul_of_memLp_two hfT_2 hfA_2).const_mul 2)
  have hsq_sum_int : Integrable (fun ω ↦ fY ω ^ 2 + (fT ω ^ 2 + fA ω ^ 2)) P :=
    hfY_2.integrable_sq.add hTA_sq_int
  have hcross_sum_int : Integrable (fun ω ↦
      2 * (fY ω * fT ω) + (2 * (fY ω * fA ω) + 2 * (fT ω * fA ω))) P :=
    ((integrable_mul_of_memLp_two hfY_2 hfT_2).const_mul 2).add hYA_TA_int
  rw [hsq_expand, integral_add hsq_sum_int hcross_sum_int,
    integral_add hfY_2.integrable_sq hTA_sq_int,
    integral_add ((integrable_mul_of_memLp_two hfY_2 hfT_2).const_mul 2) hYA_TA_int,
    integral_add ((integrable_mul_of_memLp_two hfY_2 hfA_2).const_mul 2)
      ((integrable_mul_of_memLp_two hfT_2 hfA_2).const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul]
  change (∫ ω, fY ω ^ 2 ∂P + ∫ ω, fT ω ^ 2 + fA ω ^ 2 ∂P) +
    (2 * ∫ ω, fY ω * fT ω ∂P + (2 * ∫ ω, fY ω * fA ω ∂P + 2 * ∫ ω, fT ω * fA ω ∂P)) = _
  rw [integral_varphiY_mul_varphiT_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA2 hov hA4 τ j, integral_varphiY_mul_varphiA_eq_zero hX hZ hA hT hS
      hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA2 hov hA4 τ j,
    integral_varphiT_mul_varphiA_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA2 hov hA4 τ j]
  simp only [mul_zero, add_zero]
  rw [integral_varphiY_sq_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov j, integral_varphiT_sq_add_varphiA_sq_eq hX hZ hA hT hS
      hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 τ j]
  obtain ⟨_, _, hR1_int⟩ := condOutcomeVar_weighted_regularity (m₀ := m₀) (Y := Y)
    hX hZ hA hT hS hY₀_meas hY₁_meas hπS hπA₀ he₀ hA1 hov j
  have hR2_int := integrable_condExp_piA_pow_diff_sq (Y := Y) hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov τ j 1
  simp only [pow_one] at hR2_int
  rw [← integral_add (hR1_int.congr (Eventually.of_forall fun ω ↦ by ring)) hR2_int]

/-- Equivalent Bayes-factored representation of
$\mathrm{Var}[\varphi_{\mathrm{S3}}(W, \eta_0)]$ replacing
$\mathbb{P}(S = 1 \mid X, Z) \pi_{A,0}(j \mid X, Z) / \pi_S(X, j)$ by
$\mathbb{P}(A = j \mid X, Z)$ via `condProb_S_mul_piA_ae_eq_piS_mul_condProb_A`. -/
theorem variance_eifScoreS3_eq_condProbA [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] =
      ∫ ω,
        P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω *
          πA₀ j (X ω) (Z ω) / (πS (X ω) j * (areaProb P A j) ^ 2) *
          (condOutcomeVar P X Z S Y m₀ true ω / e₀ (X ω) (Z ω) +
            condOutcomeVar P X Z S Y m₀ false ω / (1 - e₀ (X ω) (Z ω))) +
        P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω /
          (πS (X ω) j * (areaProb P A j) ^ 2) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j) ^ 2 ∂P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [variance_eifScoreS3_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j]
  refine integral_congr_ae ?_
  filter_upwards [condProb_S_mul_piA_ae_eq_piS_mul_condProb_A hX hZ hA hT hS hY₀_meas hY₁_meas
    hπS hπA₀ hA1 j] with ω hbayes
  have hfactor : ∀ a b c d x y : ℝ, a * b ^ 2 / (c ^ 2 * d) * x + a * b / (c ^ 2 * d) * y =
      (a * b) * (b / (c ^ 2 * d) * x + 1 / (c ^ 2 * d) * y) := fun _ _ _ _ _ _ ↦ by ring
  rw [hfactor, hbayes]; field_simp [(hε.trans_le (hε_πS j (X ω)).1.le).ne']

/-- When the survey sampling probability $\pi_S(x, a) = \pi_S(x, j)$ is independent of the area
index $a$, sampling ignorability `(A1)` implies
$\mathbb{P}(S = 1 \mid X, Z) = \pi_S(X, j)$ almost surely under $P$. -/
theorem condExp_boolInd_S_sigmaXZ_ae_eq_of_piS_indep [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (j : 𝒜) (hπS_indep : ∀ x a, πS x a = πS x j) :
    P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] =ᵐ[P] fun ω ↦ πS (X ω) j := by
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hmH : MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ≤ mΩ :=
    (hY₀.prodMk (hY₁.prodMk (hT.prodMk hZ))).comap_le
  have hπS_int : Integrable (fun ω ↦ πS (X ω) j) P :=
    (integrable_condExp (μ := P) (m := sigmaXA X A) (f := fun ω' ↦ boolInd (S ω'))).congr
      (by filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω; rw [hω, hπS_indep])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmG (integrable_boolInd_comp hS)
    (fun _ _ _ ↦ hπS_int.integrableOn) (fun s hs _ ↦ ?_)
    (measurable_piS_j_XZ hπS j).stronglyMeasurable.aestronglyMeasurable).symm
  have hsΩ : MeasurableSet s := hmG s hs
  let f : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ) hS.comap_le
    (sigmaXA_le hX hA) hmH ((isSamplingIgnorable_iff (mΩ := mΩ)).mp hA1).symm
    ⟨{true}, measurableSet_singleton true, rfl⟩
    ((Measurable.indicator (m := sigmaXZ X Z) measurable_const hs).mono
      (sigmaXZ_le_sup_A1 (Y := Y)) le_rfl) ((integrable_const 1).indicator hsΩ)
  rw [show (S ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (S ω) by
    ext ω; exact (boolInd_eq_indicator S ω).symm] at hsplit
  rw [← integral_indicator hsΩ, ← integral_indicator hsΩ]
  calc ∫ ω, s.indicator (fun x ↦ πS (X x) j) ω ∂P
      = ∫ ω, P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω * f ω ∂P :=
        integral_congr_ae (by
          filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω
          rw [hω, hπS_indep]; by_cases hωs : ω ∈ s <;> simp [f, hωs])
    _ = ∫ ω, boolInd (S ω) * f ω ∂P := hsplit.symm
    _ = ∫ ω, s.indicator (fun x ↦ boolInd (S x)) ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hωs : ω ∈ s <;> simp [f, hωs])

/-- When $\pi_S(x, a) = \pi_S(x, j)$ does not depend on the area index $a$ (e.g., in the
simulation design of Section 4), the semiparametric efficiency bound
$\mathrm{Var}[\varphi_{\mathrm{S3}}(W, \eta_0)]$ coincides with the displayed formula
`sebPaperRHS` of Theorem 2 (`thm:seb`). -/
theorem variance_eifScoreS3_eq_sebPaperRHS_of_piS_indep
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hπS_indep : ∀ x a, πS x a = πS x j) :
    Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] =
      sebPaperRHS P X Z S Y πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  rw [variance_eifScoreS3_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j, sebPaperRHS_def]
  refine integral_congr_ae ?_
  filter_upwards [condExp_boolInd_S_sigmaXZ_ae_eq_of_piS_indep hX hZ hA hT hS hY₀_meas hY₁_meas
    hπS hA1 j hπS_indep] with ω hSω
  rw [hSω]; field_simp [(hε.trans_le (hε_πS j (X ω)).1.le).ne']

/-- Exact variance expansion of the doubly robust score $\phi_{ij}(W, \eta_0)$:
$\mathrm{Var}[\phi_{ij}(W, \eta_0)] = \mathrm{Var}[\varphi_{\mathrm{S3}}(W, \eta_0)]
+ 2\tau_j \mathbb{E}[\varphi_{\mathrm{S3}}(W, \eta_0)(w_{ij1} + w_{ij2} - 1)]
+ \tau_j^2 \mathbb{E}[(w_{ij1} + w_{ij2} - 1)^2]$. -/
theorem variance_drScore_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜) :
    Var[fun ω ↦ drScore πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] =
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] +
        2 * areaATE P A Y j *
          ∫ ω, eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
              (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) *
            (drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
              drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω) - 1) ∂P +
        (areaATE P A Y j) ^ 2 *
          ∫ ω, (drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
            drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω) - 1) ^ 2 ∂P := by
  let τ := areaATE P A Y j
  let fdr : Ω → ℝ := fun ω ↦
    drScore πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)
  let feif : Ω → ℝ := fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ τ j
    (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)
  let δ : Ω → ℝ := fun ω ↦
    drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
      drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω) - 1
  have hdr_2 : MemLp fdr 2 P := memLp_two_drScore hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov j
  have heif_2 : MemLp feif 2 P := memLp_two_eifScoreS3 hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov τ j
  have hw_sum : MemLp (fun ω ↦ drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
      drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) 2 P :=
    (memLp_two_drWeight₁ hX hZ hA hS hπS hπA₀ hov j).add
      (memLp_two_drWeight₂ hX hZ hA hS hπS hπA₀ hov j)
  have hδ_2 : MemLp δ 2 P := hw_sum.sub (memLp_const 1)
  have heif_mean : P[feif] = 0 := integral_eifScoreS3_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j
  have hδ_mean : ∫ ω, δ ω ∂P = 0 := by
    change ∫ ω, (drWeight₁ πS (areaProb P A) πA₀ j (X ω) (Z ω) (S ω) +
      drWeight₂ πS (areaProb P A) πA₀ j (X ω) (Z ω) (A ω) (S ω)) - 1 ∂P = 0
    rw [integral_sub (hw_sum.integrable one_le_two) (integrable_const 1),
      integral_drWeight₁_add_drWeight₂_eq_one hX hZ hA hT hS hY₀_meas hY₁_meas hπS hπA₀ hA1 hov j]
    simp [probReal_univ]
  have hsub_mean : P[fun ω ↦ fdr ω - τ] = 0 := by
    rw [show (fun ω ↦ fdr ω - τ) = fun ω ↦ feif ω + τ * δ ω by
        ext ω; exact drScore_sub_eq_eifScoreS3_add πS (areaProb P A) m₀ e₀ πA₀ τ j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω),
      integral_add (heif_2.integrable one_le_two) ((hδ_2.integrable one_le_two).const_mul τ),
      integral_const_mul, heif_mean, hδ_mean]; ring
  have hsub_2 : MemLp (fun ω ↦ fdr ω - τ) 2 P := hdr_2.sub (memLp_const τ)
  change Var[fdr; P] = _
  rw [← variance_sub_const hdr_2.aestronglyMeasurable τ,
    variance_of_integral_eq_zero hsub_2.aemeasurable hsub_mean,
    variance_of_integral_eq_zero heif_2.aemeasurable heif_mean]
  have hcross_int := (integrable_mul_of_memLp_two heif_2 hδ_2).const_mul (2 * τ)
  have hδsq_int := hδ_2.integrable_sq.const_mul (τ ^ 2)
  have hcross_δsq_int : Integrable (fun ω ↦ 2 * τ * (feif ω * δ ω) + τ ^ 2 * δ ω ^ 2) P :=
    hcross_int.add hδsq_int
  rw [show (fun ω ↦ (fdr ω - τ) ^ 2) =
        fun ω ↦ feif ω ^ 2 + (2 * τ * (feif ω * δ ω) + τ ^ 2 * δ ω ^ 2) by
      ext ω; have h1 := drScore_sub_eq_eifScoreS3_add πS (areaProb P A) m₀ e₀ πA₀ τ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)
      change fdr ω - τ = feif ω + τ * δ ω at h1; rw [h1]; ring,
    integral_add heif_2.integrable_sq hcross_δsq_int,
    integral_add hcross_int hδsq_int, integral_const_mul, integral_const_mul]; ring

/-- When the area-specific average treatment effect vanishes ($\tau_j = 0$), the variance of
`drScore` equals the semiparametric efficiency variance of `eifScoreS3`. -/
theorem variance_drScore_eq_variance_eifScoreS3_of_areaATE_eq_zero
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hτ : areaATE P A Y j = 0) :
    Var[fun ω ↦ drScore πS (areaProb P A) m₀ e₀ πA₀ j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] =
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] := by
  rw [variance_drScore_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j, hτ]; ring

end SemiparametricEfficiencyVariance

/-! ### Observed-data augmentation and variance reduction -/

section ObservedDataAugmentation

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Zero mean of the observed-data augmentation score `obsAugScore` under `(A1)` and overlap. -/
theorem integral_obsAugScore_eq_zero [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA) (j : 𝒜)
    (hg_meas : Measurable g) (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P) :
    ∫ ω, obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω) ∂P = 0 := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hg_int : Integrable (fun ω ↦ g (X ω)) P := hg_2.integrable one_le_two
  by_cases hp0 : areaProb P A j = 0
  · simp [obsAugScore_def, hp0]
  · have hp_pos : 0 < areaProb P A j :=
      lt_of_le_of_ne (by rw [areaProb_def]; exact measureReal_nonneg) (Ne.symm hp0)
    rw [show (fun ω ↦ obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)) =
          fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) * g (X ω) -
            areaInd j (A ω) / areaProb P A j * g (X ω) by ext ω; rw [obsAugScore_def]; ring,
      integral_sub (integrable_boolInd_areaInd_div_mul hε hX hA hS hπS j
        (fun x ↦ (hε_πS j x).1.le) hp_pos hg_int) (integrable_areaInd_div_mul hA j hp_pos hg_int),
      integral_boolInd_areaInd_div_piS_eq hX hZ hA hT hS hY₀_meas hY₁_meas hπS hε
        (fun j' x ↦ (hε_πS j' x).1.le) hA1 j (areaProb P A j)
        ((measurable_sigmaXA_comp_X X A hg_meas).mono le_sup_right le_rfl) hg_int, sub_self]

/-- Second moment of the observed-data augmentation score `obsAugScore`:
$\mathbb{E}[h_{\mathrm{aug}}^2] = \mathbb{E}\big[\frac{\mathbf{1}\{A = j\}(1 - \pi_S(X, j))}
{\pi_S(X, j) p(j)^2} g(X)^2\big]$. -/
theorem integral_obsAugScore_sq_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA) (j : 𝒜)
    (hg_meas : Measurable g) (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P) :
    ∫ ω, (obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)) ^ 2 ∂P =
      ∫ ω, areaInd j (A ω) * (1 - πS (X ω) j) / (πS (X ω) j * (areaProb P A j) ^ 2) *
        (g (X ω)) ^ 2 ∂P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  have hm_πS : Measurable (fun ω ↦ πS (X ω) j) :=
    ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const)).comp hX
  let f : Ω → ℝ := fun ω ↦ (1 - 2 * πS (X ω) j) / (πS (X ω) j * areaProb P A j) * (g (X ω)) ^ 2
  have hf_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] f := by
    have hπ_XA : Measurable[sigmaXA X A] (fun ω ↦ πS (X ω) j) := measurable_sigmaXA_comp_X X A
      ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))
    exact (((measurable_const.sub (measurable_const.mul hπ_XA)).div
      (hπ_XA.mul measurable_const)).mul
      ((measurable_sigmaXA_comp_X X A hg_meas).pow_const 2)).mono le_sup_right le_rfl
  have hf_int : Integrable f P := hg_2.integrable_sq.bdd_mul (c := 3 * (ε * areaProb P A j)⁻¹)
    (((measurable_const.sub (hm_πS.const_mul 2)).div
      (hm_πS.mul measurable_const)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
      have hpos : 0 < πS (X ω) j * areaProb P A j :=
        mul_pos (hε.trans_le (hε_πS j (X ω)).1.le) hp_pos
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
      exact mul_le_mul
        (abs_le.mpr ⟨by linarith [(hε_πS j (X ω)).2], by linarith [(hε_πS j (X ω)).1]⟩)
        (inv_anti₀ (mul_pos hε hp_pos) (mul_le_mul_of_nonneg_right (hε_πS j (X ω)).1.le hp_pos.le))
        (inv_nonneg.mpr hpos.le) (by norm_num))
  have ht2_int : Integrable (fun ω ↦ areaInd j (A ω) / (areaProb P A j) ^ 2 * (g (X ω)) ^ 2) P :=
    hg_2.integrable_sq.bdd_mul (c := ((areaProb P A j) ^ 2)⁻¹)
      ((measurable_areaInd_comp hA j).div_const _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hp_pos)]
        exact (div_le_div_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using norm_areaInd_le_one j (A ω))
          (sq_nonneg _)).trans_eq (one_div _))
  have hsq_rew : (fun ω ↦ (obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)) ^ 2) =
      fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) * f ω +
        areaInd j (A ω) / (areaProb P A j) ^ 2 * (g (X ω)) ^ 2 := by
    ext ω; rw [obsAugScore_def]; dsimp [f]
    have hSsq := boolInd_mul_self (S ω); have hAsq := areaInd_mul_self j (A ω)
    have hπS_ne : πS (X ω) j ≠ 0 := (hε.trans_le (hε_πS j (X ω)).1.le).ne'
    calc (areaInd j (A ω) / areaProb P A j * (boolInd (S ω) / πS (X ω) j - 1) * g (X ω)) ^ 2
        = (areaInd j (A ω) * areaInd j (A ω)) / (areaProb P A j) ^ 2 *
            ((boolInd (S ω) * boolInd (S ω)) / (πS (X ω) j) ^ 2 -
              2 * boolInd (S ω) / πS (X ω) j + 1) * (g (X ω)) ^ 2 := by ring
      _ = _ := by rw [hSsq, hAsq]; field_simp [hπS_ne, hp_pos.ne']
  rw [hsq_rew, integral_add (integrable_boolInd_areaInd_div_mul hε hX hA hS hπS j
      (fun x ↦ (hε_πS j x).1.le) hp_pos hf_int) ht2_int,
    integral_boolInd_areaInd_div_piS_eq hX hZ hA hT hS hY₀_meas hY₁_meas hπS hε
      (fun j' x ↦ (hε_πS j' x).1.le) hA1 j (areaProb P A j) hf_meas hf_int,
    ← integral_add (integrable_areaInd_div_mul hA j hp_pos hf_int) ht2_int]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp [f]; field_simp [(hε.trans_le (hε_πS j (X ω)).1.le).ne', hp_pos.ne']; ring)

/-- Inner product of the efficient influence score $\varphi_{\mathrm{S3}}$ with the
observed-data augmentation score `obsAugScore`:
$\mathbb{E}[\varphi_{\mathrm{S3}} h_{\mathrm{aug}}] =
\mathbb{E}\big[\frac{\mathbf{1}\{A = j\}(1 - \pi_S(X, j))}{\pi_S(X, j) p(j)^2} g(X)
(m_{1,0}(X, Z) - m_{0,0}(X, Z) - \tau_j)\big]$. -/
theorem integral_eifScoreS3_mul_obsAugScore_eq [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hg_meas : Measurable g) (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P) :
    ∫ ω, eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) *
        obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω) ∂P =
      ∫ ω, areaInd j (A ω) * (1 - πS (X ω) j) / (πS (X ω) j * (areaProb P A j) ^ 2) *
        g (X ω) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j) ∂P := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  obtain ⟨hdiff_meas, hdiff_2P, _, _⟩ := diff_sq_regularity hX hZ hA hT hS
    hY₀_meas hY₁_meas hY₀_2 hY₁_2 hπS he₀ hm₀ hA1 hA2 hov (areaATE P A Y j)
  let fY : Ω → ℝ := fun ω ↦
    varphiY πS (areaProb P A) m₀ e₀ πA₀ j (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (S ω)
  let fTA : Ω → ℝ := fun ω ↦
    varphiT πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (S ω) +
      varphiA πS (areaProb P A) m₀ πA₀ (areaATE P A Y j) j (X ω) (Z ω) (A ω) (S ω)
  let haug : Ω → ℝ := fun ω ↦ obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)
  have hfY_2 : MemLp fY 2 P := memLp_two_varphiY hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov j
  have hfTA_2 : MemLp fTA 2 P :=
    (memLp_two_varphiT hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j).add
      (memLp_two_varphiA hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
        hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j)
  have hhaug_2 : MemLp haug 2 P := memLp_two_obsAugScore hX hZ hA hS hπS hπA₀ hov j hg_2
  have hsplit : (fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) * haug ω) =
      fun ω ↦ fY ω * haug ω + fTA ω * haug ω := by
    ext ω; rw [eifScoreS3_def]; dsimp [fY, fTA]; ring
  change ∫ ω, eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
    (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) * haug ω ∂P = _
  rw [hsplit, integral_add (integrable_mul_of_memLp_two hfY_2 hhaug_2)
    (integrable_mul_of_memLp_two hfTA_2 hhaug_2)]
  have hcoeff_meas : Measurable[sigmaXZ X Z]
      (fun ω ↦ (1 - πS (X ω) j) / (πS (X ω) j * areaProb P A j)) :=
    (measurable_const.sub (measurable_piS_j_XZ hπS j)).div
      ((measurable_piS_j_XZ hπS j).mul measurable_const)
  have hY_zero : ∫ ω, fY ω * haug ω ∂P = 0 := by
    let u : Ω → ℝ := fun ω ↦ (1 - πS (X ω) j) / (πS (X ω) j * areaProb P A j) * g (X ω)
    have hu_2Q : MemLp u 2 Q := memLp_bdd_mul ((1 + ε) * (ε * areaProb P A j)⁻¹)
      (memLp_two_sampledMeasure_of_memLp hS0 hg_2)
      (hcoeff_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_one_sub_piS_div_le hε j (hε_πS j) hp_pos ω)
    rw [← integral_varphiY_mul_boolInd_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA2 hov hA4 j (hcoeff_meas.mul (measurable_sigmaXZ_comp_X X Z hg_meas))
      measurable_const hu_2Q (memLp_const 0)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [fY, haug, u]; rw [varphiY_def, obsAugScore_def]
    cases S ω <;> simp only [boolInd_false, boolInd_true, zero_mul, zero_div, one_div, one_mul]
    field_simp [(hε.trans_le (hε_πS j (X ω)).1.le).ne', hp_pos.ne']; ring
  let f : Ω → ℝ := fun ω ↦ (1 - πS (X ω) j) / (πS (X ω) j * areaProb P A j) * g (X ω) *
    (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j)
  have hf_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] f :=
    ((hcoeff_meas.mul (measurable_sigmaXZ_comp_X X Z hg_meas)).mul hdiff_meas).mono
      (sigmaXZ_le_sup_A1 (Y := Y)) le_rfl
  have hf_int : Integrable f P := ((integrable_mul_of_memLp_two hg_2 hdiff_2P).bdd_mul
    (c := (1 + ε) * (ε * areaProb P A j)⁻¹)
    (hcoeff_meas.mono (sigmaXZ_le hX hZ) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_one_sub_piS_div_le hε j (hε_πS j) hp_pos ω)).congr
    (Eventually.of_forall fun ω ↦ by dsimp [f]; ring)
  have hTA_rew : (fun ω ↦ fTA ω * haug ω) =
      fun ω ↦ (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) * f ω := by
    ext ω; dsimp [fTA, haug, f]; rw [varphiT_add_varphiA_eq, obsAugScore_def]
    have hSsq := boolInd_mul_self (S ω); have hAsq := areaInd_mul_self j (A ω)
    have hπS_ne : πS (X ω) j ≠ 0 := (hε.trans_le (hε_πS j (X ω)).1.le).ne'
    calc (boolInd (S ω) * areaInd j (A ω)) / (πS (X ω) j * areaProb P A j) *
          (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j) *
          (areaInd j (A ω) / areaProb P A j * (boolInd (S ω) / πS (X ω) j - 1) * g (X ω))
        = (boolInd (S ω) * boolInd (S ω) - boolInd (S ω) * πS (X ω) j) *
            (areaInd j (A ω) * areaInd j (A ω)) / ((πS (X ω) j) ^ 2 * (areaProb P A j) ^ 2) *
            g (X ω) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j) := by
          field_simp [hπS_ne, hp_pos.ne']
      _ = _ := by rw [hSsq, hAsq]; ring
  rw [hY_zero, zero_add, hTA_rew,
    integral_boolInd_areaInd_div_piS_eq hX hZ hA hT hS hY₀_meas hY₁_meas hπS hε
      (fun j' x ↦ (hε_πS j' x).1.le) hA1 j (areaProb P A j) hf_meas hf_int]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp [f]; ring)

/-- Exact second-moment expansion for observed-data augmentation
$\varphi_{\mathrm{S3}}(W, \eta_0) - h_{\mathrm{aug}}(X, A, S)$. -/
theorem integral_eifScoreS3_sub_obsAugScore_sq_eq
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hg_meas : Measurable g) (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P) :
    ∫ ω, (eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) -
        obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)) ^ 2 ∂P =
      ∫ ω, (eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
          (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) ^ 2 ∂P +
        ∫ ω, areaInd j (A ω) * (1 - πS (X ω) j) / (πS (X ω) j * (areaProb P A j) ^ 2) *
          (g (X ω)) ^ 2 ∂P -
        2 * ∫ ω, areaInd j (A ω) * (1 - πS (X ω) j) / (πS (X ω) j * (areaProb P A j) ^ 2) *
          g (X ω) * (m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j) ∂P := by
  let feif : Ω → ℝ := fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
    (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)
  let haug : Ω → ℝ := fun ω ↦ obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)
  have heif_2 := memLp_two_eifScoreS3 hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j
  have hhaug_2 := memLp_two_obsAugScore hX hZ hA hS hπS hπA₀ hov j hg_2
  change ∫ ω, (feif ω - haug ω) ^ 2 ∂P = _
  rw [show (fun ω ↦ (feif ω - haug ω) ^ 2) =
      fun ω ↦ ((fun ω' ↦ feif ω' ^ 2) + (fun ω' ↦ haug ω' ^ 2)) ω - 2 * (feif ω * haug ω) by
      ext ω; dsimp; ring,
    integral_sub (heif_2.integrable_sq.add hhaug_2.integrable_sq)
      ((integrable_mul_of_memLp_two heif_2 hhaug_2).const_mul 2)]
  dsimp only [Pi.add_apply]
  rw [integral_add heif_2.integrable_sq hhaug_2.integrable_sq, integral_const_mul,
    integral_obsAugScore_sq_eq hX hZ hA hT hS hY₀_meas hY₁_meas hπS hπA₀ hov hA1 j hg_meas hg_2,
    integral_eifScoreS3_mul_obsAugScore_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
      hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hg_meas hg_2]

/-- Variance-reduction inequality for observed-data augmentation: when $g(X)$ coincides with
$\mathbb{E}[m_{1,0}(X, Z) - m_{0,0}(X, Z) - \tau_j \mid X, A, S = 1]$, subtracting
`obsAugScore` strictly reduces (and never increases) the second moment of $\varphi_{\mathrm{S3}}$.
-/
theorem integral_eifScoreS3_sub_obsAugScore_sq_le
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hg_meas : Measurable g) (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P)
    (hg_opt : (sampledMeasure P S)[fun ω ↦
        m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j | sigmaXA X A]
      =ᵐ[sampledMeasure P S] fun ω ↦ g (X ω)) :
    ∫ ω, (eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) -
        obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)) ^ 2 ∂P ≤
      ∫ ω, (eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)) ^ 2 ∂P := by
  obtain ⟨ε, hε, hε_πS, _, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hp_pos : 0 < areaProb P A j := areaProb_pos_of_overlap hX hZ hA hS hπS hπA₀ hov j
  obtain ⟨hdiff_meas, hdiff_2P, _, _⟩ := diff_sq_regularity hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS he₀ hm₀ hA1 hA2 hov (areaATE P A Y j)
  let Δ : Ω → ℝ := fun ω ↦ m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j
  have hce_P : P[Δ | sigmaXA X A] =ᵐ[P] fun ω ↦ g (X ω) :=
    condExp_sigmaXA_ae_eq_of_sampled_condExp_ae_eq hX hZ hA hT hS hY₀_meas hY₁_meas hπS hov hA1
      (hdiff_meas.mono (sigmaXZ_le_sup_A1 (Y := Y)) le_rfl) (hdiff_2P.integrable one_le_two)
      (measurable_sigmaXA_comp_X X A hg_meas) (hg_2.integrable one_le_two) hg_opt
  let W : Ω → ℝ :=
    fun ω ↦ areaInd j (A ω) * (1 - πS (X ω) j) / (πS (X ω) j * (areaProb P A j) ^ 2)
  obtain ⟨hW_meas, hW_bd⟩ := obsAugWeight_regularity (A := A) (S := S) hε hπS j (hε_πS j) hp_pos
  have hWg_2P : MemLp (fun ω ↦ W ω * g (X ω)) 2 P :=
    memLp_bdd_mul ((1 + ε) * (ε * (areaProb P A j) ^ 2)⁻¹) hg_2
      (hW_meas.mono (sigmaXA_le hX hA) le_rfl).aestronglyMeasurable (Eventually.of_forall hW_bd)
  have hpull : P[fun ω ↦ (W ω * g (X ω)) * Δ ω | sigmaXA X A] =ᵐ[P]
      fun ω ↦ (W ω * g (X ω)) * P[Δ | sigmaXA X A] ω := condExp_mul_of_stronglyMeasurable_left
    (hW_meas.mul (measurable_sigmaXA_comp_X X A hg_meas)).stronglyMeasurable
    (integrable_mul_of_memLp_two hWg_2P hdiff_2P) (hdiff_2P.integrable one_le_two)
  have hquad_nonneg : 0 ≤ ∫ ω, W ω * (g (X ω)) ^ 2 ∂P := integral_nonneg fun ω ↦
    mul_nonneg (div_nonneg (mul_nonneg (areaInd_nonneg j (A ω)) (by linarith [(hε_πS j (X ω)).2]))
      (mul_nonneg (hε.trans_le (hε_πS j (X ω)).1.le).le (sq_nonneg _))) (sq_nonneg _)
  rw [integral_eifScoreS3_sub_obsAugScore_sq_eq hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hg_meas hg_2,
    show ∫ ω, W ω * g (X ω) * Δ ω ∂P = ∫ ω, W ω * (g (X ω)) ^ 2 ∂P by
      rw [← integral_condExp (sigmaXA_le hX hA)]
      exact integral_congr_ae (by filter_upwards [hpull, hce_P] with ω hp hce; rw [hp, hce]; ring)]
  linarith

/-- Variance-reduction inequality for observed-data augmentation in terms of `Var[·; P]`. -/
theorem variance_eifScoreS3_sub_obsAugScore_le [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜}
    {T S : Ω → Bool} {Y : Bool → Ω → ℝ} {πS : 𝒳 → 𝒜 → ℝ} {πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ}
    {e₀ : 𝒳 → 𝒵 → ℝ} {m₀ : Bool → 𝒳 → 𝒵 → ℝ} {g : 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_2 : MemLp (Y false) 2 P) (hY₁_2 : MemLp (Y true) 2 P)
    (hπS : IsSamplingProb P X A S πS) (hπA₀ : IsSampleAreaProb P X Z A S πA₀)
    (he₀ : IsSamplePropensity P X Z T S e₀)
    (hm₀ : IsOutcomeRegression P X Z T S (realizedOutcome T Y) m₀)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA)
    (hA2 : IsSampleUnconfounded P X Z T S Y hX hZ)
    (hov : HasAreaCausalOverlap πS πA₀ e₀)
    (hA4 : IsAreaIgnorable P X Z A T S Y hX hZ) (j : 𝒜)
    (hg_meas : Measurable g) (hg_2 : MemLp (fun ω ↦ g (X ω)) 2 P)
    (hg_opt : (sampledMeasure P S)[fun ω ↦
        m₀ true (X ω) (Z ω) - m₀ false (X ω) (Z ω) - areaATE P A Y j | sigmaXA X A]
      =ᵐ[sampledMeasure P S] fun ω ↦ g (X ω)) :
    Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω) -
        obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω); P] ≤
      Var[fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
        (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω); P] := by
  let feif : Ω → ℝ := fun ω ↦ eifScoreS3 πS (areaProb P A) m₀ e₀ πA₀ (areaATE P A Y j) j
    (realizedOutcome T Y ω) (X ω) (Z ω) (T ω) (A ω) (S ω)
  let haug : Ω → ℝ := fun ω ↦ obsAugScore πS (areaProb P A) g j (X ω) (A ω) (S ω)
  have heif_2 := memLp_two_eifScoreS3 hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA2 hov (areaATE P A Y j) j
  have hhaug_2 := memLp_two_obsAugScore hX hZ hA hS hπS hπA₀ hov j hg_2
  have heif_mean := integral_eifScoreS3_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas
    hY₀_2 hY₁_2 hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j
  change Var[feif - haug; P] ≤ Var[feif; P]
  rw [variance_of_integral_eq_zero (heif_2.sub hhaug_2).aemeasurable (by
        change ∫ ω, feif ω - haug ω ∂P = 0
        rw [integral_sub (heif_2.integrable one_le_two) (hhaug_2.integrable one_le_two), heif_mean,
          integral_obsAugScore_eq_zero hX hZ hA hT hS hY₀_meas hY₁_meas hπS hov hA1 j hg_meas hg_2,
          sub_zero]),
    variance_of_integral_eq_zero heif_2.aemeasurable heif_mean]
  exact integral_eifScoreS3_sub_obsAugScore_sq_le hX hZ hA hT hS hY₀_meas hY₁_meas hY₀_2 hY₁_2
    hπS hπA₀ he₀ hm₀ hA1 hA2 hov hA4 j hg_meas hg_2 hg_opt
end ObservedDataAugmentation
end
end Papers.arxiv_2605_03285
