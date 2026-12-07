module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Moriba Kemessia Jah, "The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets
Popperian Falsification — A Possibilistic Minimax-Entropy Optimality Proof",
arXiv:2603.10065 (v1, 2026), https://arxiv.org/abs/2603.10065v2.
Original paper copyright (c) 2026 Moriba Kemessia Jah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_10065.OrbitalIsotropy
public import Papers.arxiv_2603_10065.Setup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Possibilistic Cramér–Rao Bound, Minimax Evidence-Optimality, and Kernel Monotonicity

This module formalizes the sound upstream steps and formal refutations of Lemma 3.3 (PCRB),
Lemma 3.7 (Minimax Evidence-Optimality), and Remark 3.9 (kernel extension
monotonicity) of Moriba Kemessia Jah, *The Epistemic Support-Point Filter: Jaynesian Maximum
Entropy Meets Popperian Falsification* (`arXiv:2603.10065v2`), under standard Lean axioms.

## Source correspondence (`ESPF_Optimality_v5.tex`)

- **Section 1 (Lemma 3.3, Steps 1–2)**:
  `pcrb_step1_alphaCut_subset`, `pcrb_step1_alphaCutVolume_le`, `pcrb_step2_attaining_bounds`,
  `refute_lemma_3_3_step2_compatibility_ge`.
- **Section 2 (Lemma 3.3, Formal Refutation & Non-vacuity)**:
  `refute_lemma_3_3_pcrb`, `nonvacuity_pcrb_standing_hypotheses`.
- **Section 3 (Lemma 3.7 Steps 1–2 & Remark 3.9)**:
  `IsMinQSurvivorSet`, `IsStrictMinQSurvivorSet`, `isStrictMinQSurvivorSet_unique`,
  `espfSurvivorAlphaCut`, `espfSurvivorAlphaCutVolume`, `espfSurvivorPairEntropy`,
  `espfSurvivorAlphaCut_compatibility_eq`, `whitenedInnovation_linear_eq`,
  `espfKernelExtension_mono`, `survivor_mem_espfKernelExtension_alphaCut`,
  `espfKernelExtension_alphaCut_subset`, `espfKernelExtension_mveeVolume_mono`.
- **Section 4 (Lemma 3.7, Formal Refutations)**:
  `refute_lemma_3_7_min_q_mvee`, `refute_lemma_3_7_rhoStar_unnormalized`,
  `refute_lemma_3_7_compatibility_suboptimal`.
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_10065

/-! ### 1. Sound upstream lemmas of Lemma 3.3 (PCRB Steps 1–2) -/

section PCRBUpstream

/-- Lemma 3.3, Step 1 (nesting of $\alpha$-cuts): pointwise dominance
$\pi^{\mathrm{post}} \le \pi^{\mathrm{pre}}$ implies
$C^{\mathrm{post}}_\alpha \subseteq C^{\mathrm{pre}}_\alpha$ for every $\alpha \in \mathbb{R}$. -/
theorem pcrb_step1_alphaCut_subset {M : ℕ} {pPost pPre : Fin M → ℝ}
    (h : ∀ i : Fin M, pPost i ≤ pPre i) (α : ℝ) :
    espfAlphaCut pPost α ⊆ espfAlphaCut pPre α :=
  espfAlphaCut_mono_dist h α

/-- Lemma 3.3, Step 1 (volume monotonicity): pointwise dominance
$\pi^{\mathrm{post}} \le \pi^{\mathrm{pre}}$ implies
$V^{\mathrm{post}}_\alpha \le V^{\mathrm{pre}}_\alpha$ for every $\alpha \in \mathbb{R}$. -/
theorem pcrb_step1_alphaCutVolume_le {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    {pPost pPre : Fin M → ℝ} (h : ∀ i : Fin M, pPost i ≤ pPre i) (α : ℝ) :
    espfAlphaCutVolume χ pPost α ≤ espfAlphaCutVolume χ pPre α :=
  espfAlphaCutVolume_mono_dist χ h α

/-- Lemma 3.3, Step 2 (corrected direction for the attaining hypothesis $i^*$):
if $\min(\frac{1}{2} q^{(i^*)}, \pi^{(i^*)}) = \bar{S}_k$, then
$\bar{S}_k \le \pi^{(i^*)}$ and $\mathrm{Comp}(q^{(i^*)}) \le 1 - I_k$.
Note that Step 2 of the source proof reverses the second inequality to
$\mathrm{Comp}(q^{(i^*)}) \ge 1 - I_k$. -/
theorem pcrb_step2_attaining_bounds {M : ℕ} [NeZero M] (p : FinitePossibilityDist M)
    (q : Fin M → ℝ) {iStar : Fin M}
    (hStar : min ((1 / 2 : ℝ) * q iStar) (p iStar) = espfAggregateSurprisal p q) :
    espfAggregateSurprisal p q ≤ p iStar ∧
      espfCompatibility (q iStar) ≤ 1 - espfInfoContent p q := by
  have hle_p : espfAggregateSurprisal p q ≤ p iStar := hStar ▸ min_le_right _ _
  have hle_q : espfAggregateSurprisal p q ≤ (1 / 2 : ℝ) * q iStar := hStar ▸ min_le_left _ _
  refine ⟨hle_p, ?_⟩
  rw [espfCompatibility_def, one_sub_espfInfoContent, Real.exp_le_exp]
  linarith

/-- Formal counterexample refuting the reversed inequality $\mathrm{Comp}(q^{(i^*)}) \ge 1 - I_k$
written in Step 2 of Lemma 3.3: on the 1-point uniform distribution with $q(0) = 4$, the attaining
index $i^* = 0$ satisfies $\min(\frac{1}{2} q(0), \pi(0)) = \min(2, 1) = 1 = \bar{S}_k$, so
$1 - I_k = e^{-1}$, whereas $\mathrm{Comp}(4) = e^{-2} < e^{-1}$. -/
theorem refute_lemma_3_3_step2_compatibility_ge :
    ∃ (p : FinitePossibilityDist 1) (q : Fin 1 → ℝ) (iStar : Fin 1),
      (∀ i, 0 ≤ q i) ∧
      min ((1 / 2 : ℝ) * q iStar) (p iStar) = espfAggregateSurprisal p q ∧
      espfCompatibility (q iStar) < 1 - espfInfoContent p q := by
  have hS : espfAggregateSurprisal (uniformFinitePossibilityDist 1) (fun _ ↦ 4) = 1 := by
    rw [espfAggregateSurprisal_def]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      rw [uniformFinitePossibilityDist_apply]; norm_num
    · refine le_trans ?_ (Finset.le_sup'
        (f := fun i : Fin 1 ↦ min ((1 / 2 : ℝ) * (4 : ℝ)) (uniformFinitePossibilityDist 1 i))
        (Finset.mem_univ (0 : Fin 1)))
      rw [uniformFinitePossibilityDist_apply]; norm_num
  refine ⟨uniformFinitePossibilityDist 1, fun _ ↦ 4, 0, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [hS, uniformFinitePossibilityDist_apply]; norm_num
  · rw [espfCompatibility_def, one_sub_espfInfoContent, hS, Real.exp_lt_exp]; norm_num

end PCRBUpstream

/-! ### 2. Concrete 10-point 2D cross-polytope, non-vacuity, and refutation of Lemma 3.3 -/

section PCRBRefutation

private lemma integral_twoLevel_step {a c₁ c₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {f : ℝ → ℝ}
    (h1 : ∀ α ∈ Ioc (0 : ℝ) a, f α = c₁)
    (h2 : ∀ α ∈ Ioc a 1, f α = c₂) :
    ∫ α in (0 : ℝ)..1, f α = a * c₁ + (1 - a) * c₂ := by
  have h1_ae : ∀ᵐ α ∂volume, α ∈ uIoc (0 : ℝ) a → f α = c₁ :=
    Filter.Eventually.of_forall fun α hα ↦ h1 α (by rwa [uIoc_of_le ha0] at hα)
  have h2_ae : ∀ᵐ α ∂volume, α ∈ uIoc a 1 → f α = c₂ :=
    Filter.Eventually.of_forall fun α hα ↦ h2 α (by rwa [uIoc_of_le ha1] at hα)
  have hi1 : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_const (c := c₁)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h1_ae.mono fun _ h hx ↦ (h hx).symm))
  have hi2 : IntervalIntegrable f volume a 1 :=
    (intervalIntegrable_const (c := c₂)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h2_ae.mono fun _ h hx ↦ (h hx).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae h1_ae, intervalIntegral.integral_congr_ae h2_ae,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]

private def pcrbCloudZ : Fin 10 → Fin 2 → ℤ :=
  ![![250, 0], ![-250, 0], ![0, 250], ![0, -250],
    ![5, 0], ![-5, 0], ![0, 5], ![0, -5], ![3, 4], ![-3, -4]]

private def pcrbCloud (i : Fin 10) (j : Fin 2) : ℝ := (pcrbCloudZ i j : ℝ) / 500

private lemma pcrbCloud_injective : Function.Injective pcrbCloud := by
  have hz_inj : Function.Injective pcrbCloudZ := by decide
  intro i j hij
  refine hz_inj (funext fun k ↦ Int.cast_injective (α := ℝ) ?_)
  have hk := congrFun hij k; dsimp only [pcrbCloud] at hk; linarith

private lemma pcrbCloud_normSq (i : Fin 10) :
    pcrbCloud i ⬝ᵥ pcrbCloud i = if i.val < 4 then (1 / 4 : ℝ) else 1 / 10000 := by
  fin_cases i <;> norm_num [pcrbCloud, pcrbCloudZ, dotProduct, Fin.sum_univ_two]

private lemma pcrbCloud_centroid (j : Fin 2) :
    empiricalMean (fun i : Fin 10 ↦ pcrbCloud i j) = 0 := by
  rw [empiricalMean_def]; fin_cases j <;> norm_num [Fin.sum_univ_succ, pcrbCloud, pcrbCloudZ]

private def pcrbInner6 : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ 4 ≤ i.val

private lemma pcrbInner6_card : pcrbInner6.card = 6 := by decide

private lemma pcrbCloud_isMVEE_full :
    IsMVEE pcrbCloud Finset.univ 0 ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h := isMVEE_crossPolytope (χ := pcrbCloud) (S := Finset.univ) (r := 1 / 2) (by norm_num)
    (fun i _ ↦ by rw [pcrbCloud_normSq]; split_ifs <;> norm_num)
    (fun k ↦ by
      fin_cases k
      · exact ⟨0, Finset.mem_univ _, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩
      · exact ⟨2, Finset.mem_univ _, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩)
    (fun k ↦ by
      fin_cases k
      · exact ⟨1, Finset.mem_univ _, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩
      · exact ⟨3, Finset.mem_univ _, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩)
  norm_num at h; exact h

private lemma pcrbCloud_isMVEE_inner :
    IsMVEE pcrbCloud pcrbInner6 0 ((1 / 10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h := isMVEE_crossPolytope (χ := pcrbCloud) (S := pcrbInner6) (r := 1 / 100) (by norm_num)
    (fun i hi ↦ by
      have hi4 : ¬ i.val < 4 := by
        simp only [pcrbInner6, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
      rw [pcrbCloud_normSq, ite_eq_right_iff.mpr fun h4 ↦ absurd h4 hi4]; norm_num)
    (fun k ↦ by
      fin_cases k
      · exact ⟨4, by decide, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩
      · exact ⟨6, by decide, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩)
    (fun k ↦ by
      fin_cases k
      · exact ⟨5, by decide, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩
      · exact ⟨7, by decide, by ext j; fin_cases j <;> norm_num [pcrbCloud, pcrbCloudZ]⟩)
  norm_num at h; exact h

private def pcrbLe : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma pcrbLe_inv : pcrbLe⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.inv_eq_right_inv
  simp only [pcrbLe, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num

private def pcrbQ : Fin 10 → ℝ := fun i ↦ whitenedInnovation pcrbLe id 0 (pcrbCloud i)

private lemma pcrbQ_eq (i : Fin 10) : pcrbQ i = if i.val < 4 then (1 : ℝ) else 1 / 2500 := by
  rw [pcrbQ, whitenedInnovation_def, pcrbLe_inv]
  simp only [id_eq, zero_sub, Matrix.mulVec_neg, smul_mulVec, one_mulVec, neg_dotProduct,
    dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, pcrbCloud_normSq]
  split_ifs <;> norm_num

private lemma pcrbQ_nonneg (i : Fin 10) : 0 ≤ pcrbQ i := by rw [pcrbQ_eq]; split_ifs <;> norm_num

private lemma pcrbQ_eq_core_distSq (i : Fin 10) :
    pcrbQ i = (pcrbLe⁻¹ *ᵥ (pcrbCloud i - 0)) ⬝ᵥ (pcrbLe⁻¹ *ᵥ (pcrbCloud i - 0)) := by
  rw [pcrbQ, whitenedInnovation_def]
  simp only [id_eq, zero_sub, sub_zero, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private lemma pcrb_aggregateSurprisal_eq :
    espfAggregateSurprisal (uniformFinitePossibilityDist 10) pcrbQ = 1 / 2 := by
  rw [espfAggregateSurprisal_def]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [uniformFinitePossibilityDist_apply, pcrbQ_eq]; split_ifs <;> norm_num
  · refine le_trans ?_ (Finset.le_sup'
      (f := fun i : Fin 10 ↦ min ((1 / 2 : ℝ) * pcrbQ i) (uniformFinitePossibilityDist 10 i))
      (Finset.mem_univ (0 : Fin 10)))
    rw [uniformFinitePossibilityDist_apply, pcrbQ_eq]; norm_num

private lemma pcrb_choquetSurprisal_eq :
    espfChoquetSurprisal (uniformFinitePossibilityDist 10) pcrbQ = 1 / 2 := by
  rw [espfChoquetSurprisal_uniformFinitePossibilityDist_eq_sup' pcrbQ_nonneg]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [pcrbQ_eq]
    split_ifs <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin 10 ↦ (1 / 2 : ℝ) * pcrbQ i)
      (Finset.mem_univ (0 : Fin 10)))
    rw [pcrbQ_eq]
    norm_num

private lemma pcrb_maxConjunctive_eq :
    espfMaxConjunctive (uniformFinitePossibilityDist 10) pcrbQ = Real.exp (-1 / 5000) := by
  rw [espfMaxConjunctive_def]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [espfConjunctiveUpdate_def, uniformFinitePossibilityDist_apply,
      min_eq_right (espfCompatibility_le_one_of_nonneg (pcrbQ_nonneg i)),
      espfCompatibility_def, pcrbQ_eq]
    split_ifs <;> exact Real.exp_le_exp.mpr (by norm_num)
  · refine le_trans ?_ (Finset.le_sup'
      (f := espfConjunctiveUpdate (uniformFinitePossibilityDist 10) pcrbQ)
      (Finset.mem_univ (4 : Fin 10)))
    rw [espfConjunctiveUpdate_def, uniformFinitePossibilityDist_apply,
      min_eq_right (espfCompatibility_le_one_of_nonneg (pcrbQ_nonneg 4)),
      espfCompatibility_def, pcrbQ_eq]
    exact Real.exp_le_exp.mpr (by norm_num)

private lemma pcrb_postDist_eq (i : Fin 10) :
    espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ i =
      if i.val < 4 then Real.exp (-2499 / 5000) else 1 := by
  rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, espfConjunctiveUpdate_def,
    uniformFinitePossibilityDist_apply,
    min_eq_right (espfCompatibility_le_one_of_nonneg (pcrbQ_nonneg i)),
    espfCompatibility_def, pcrb_maxConjunctive_eq, pcrbQ_eq, ← Real.exp_sub]
  split_ifs
  · congr 1; norm_num
  · rw [show -(1 / 2 : ℝ) * (1 / 2500) - -1 / 5000 = 0 by norm_num, Real.exp_zero]

private lemma pcrb_twoLevel_alphaCut_le {p : Fin 10 → ℝ} {a α : ℝ} (ha : a ≤ 1)
    (hp : ∀ i : Fin 10, p i = if i.val < 4 then a else 1) (hα : α ≤ a) :
    espfAlphaCut p α = Finset.univ := by
  ext i
  simp only [mem_espfAlphaCut_iff, Finset.mem_univ, iff_true, hp]
  split_ifs
  · exact hα
  · exact hα.trans ha

private lemma pcrb_twoLevel_alphaCut_gt {p : Fin 10 → ℝ} {a α : ℝ}
    (hp : ∀ i : Fin 10, p i = if i.val < 4 then a else 1) (hα1 : a < α) (hα2 : α ≤ 1) :
    espfAlphaCut p α = pcrbInner6 := by
  ext i
  simp only [mem_espfAlphaCut_iff, hp, pcrbInner6, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h4
  · exact ⟨fun hle ↦ by linarith, fun hge ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ hα2⟩

private lemma pcrb_log_vol_diff :
    Real.log (mveeVolume pcrbCloud pcrbInner6) - Real.log (mveeVolume pcrbCloud Finset.univ) =
      Real.log (1 / 2500 : ℝ) := by
  have hdet_full : mveeDet pcrbCloud Finset.univ = (1 / 4 : ℝ) ^ 2 := by
    rw [pcrbCloud_isMVEE_full.mveeDet_eq]; norm_num [Matrix.det_smul, Matrix.det_one]
  have hdet_inner : mveeDet pcrbCloud pcrbInner6 = (1 / 10000 : ℝ) ^ 2 := by
    rw [pcrbCloud_isMVEE_inner.mveeDet_eq]; norm_num [Matrix.det_smul, Matrix.det_one]
  rw [log_mveeVolume_eq (by rw [hdet_inner]; positivity),
    log_mveeVolume_eq (by rw [hdet_full]; positivity), hdet_inner, hdet_full,
    Real.log_pow, Real.log_pow]
  have hdiv : Real.log (1 / 10000 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log (1 / 2500 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  push_cast; linarith

private lemma pcrb_post_entropy_sub_prior :
    possibilisticEntropy pcrbCloud (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ) -
      possibilisticEntropy pcrbCloud (uniformFinitePossibilityDist 10) =
      (1 - Real.exp (-2499 / 5000)) * Real.log (1 / 2500 : ℝ) := by
  set α_out : ℝ := Real.exp (-2499 / 5000)
  have hα1 : α_out ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpost :
      possibilisticEntropy pcrbCloud (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ) =
        α_out * Real.log (mveeVolume pcrbCloud Finset.univ) +
          (1 - α_out) * Real.log (mveeVolume pcrbCloud pcrbInner6) := by
    rw [possibilisticEntropy_def]
    refine integral_twoLevel_step (Real.exp_pos _).le hα1 (fun α hα ↦ ?_) (fun α hα ↦ ?_)
    · have hc := pcrb_twoLevel_alphaCut_le hα1 pcrb_postDist_eq hα.2
      rw [espfAlphaCutVolume_of_minSurvivors_le _ _ (by
        rw [hc, Finset.card_univ, Fintype.card_fin, espfMinSurvivors_def]; norm_num), hc]
    · have hc := pcrb_twoLevel_alphaCut_gt pcrb_postDist_eq hα.1 hα.2
      rw [espfAlphaCutVolume_of_minSurvivors_le _ _ (by
        rw [hc, pcrbInner6_card, espfMinSurvivors_def]; norm_num), hc]
  rw [hpost, possibilisticEntropy_uniformFinitePossibilityDist pcrbCloud
    (by rw [espfMinSurvivors_def]; norm_num)]
  linear_combination (1 - α_out) * pcrb_log_vol_diff

private def pcrbWitnessFilter : IsEpistemicallyAdmissibleStep 2 10 where
  support := pcrbCloud
  priorDist := uniformFinitePossibilityDist 10
  unnormalizedPost := espfConjunctiveUpdate (uniformFinitePossibilityDist 10) pcrbQ
  postDist := espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ
  mveeCenter := 0
  mveeShape := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  vfiLower := 1 / 10000
  vfiUpper := 1
  commitmentPoint := pcrbCloud 4
  selectSurvivors := fun q' ↦
    Finset.univ.filter fun i ↦ q' i ≤ Finset.univ.inf' Finset.univ_nonempty q'
  isMVEE_full := pcrbCloud_isMVEE_full
  conjunctive_le := fun i ↦ espfConjunctiveUpdate_le_prior (uniformFinitePossibilityDist 10) pcrbQ i
  unnormalizedPost_pos := fun i ↦
    espfConjunctiveUpdate_pos (uniformFinitePossibilityDist 10).val_pos pcrbQ i
  vfi_bounds := hasVFISpectralBounds_scalar (by norm_num) (by norm_num) (by norm_num)
  commitment_mem_support := ⟨4, rfl⟩
  postDist_eq_normalized := fun _ i ↦ by
    rw [espfNormalizedDist_apply, espfNormalizedUpdate_def, espfMaxConjunctive_def]
  selectSurvivors_nonempty := fun q' ↦ by
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q'
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hmin.ge⟩⟩
  selectSurvivors_order_closed := fun q' _ _ hij hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hj).2⟩

/-- Formal refutation of Lemma 3.3 (Possibilistic Cramér–Rao Bound) under all standing and local
hypotheses: on the 10-point 2D cross-polytope witness (injective, centered, falsification regime
$\log \det \Pi_k < 0$, linear identity measurement $h = \mathrm{id}$, exact eq. (10) isotropy,
VFI bounds on both full and inner MVEEs, and non-degenerate $\alpha$-cuts on all of $(0, 1]$),
the post-update possibilistic entropy strictly violates the claimed lower bound
$H_{\pi, k|k} \ge H_{\pi, k|k-1} + \frac{n}{2} \log(1 - I_k)$ under both Sugeno
(`espfInfoContent`) and Choquet (`espfChoquetInfoContent`) information content. -/
theorem refute_lemma_3_3_pcrb :
    ∃ (F : IsEpistemicallyAdmissibleStep 2 10) (L_e L_core : Matrix (Fin 2) (Fin 2) ℝ)
      (y_k : Fin 2 → ℝ),
      let q : Fin 10 → ℝ := fun i ↦ whitenedInnovation L_e id y_k (F.support i)
      Function.Injective F.support ∧
      (∀ j : Fin 2, empiricalMean (fun i ↦ F.support i j) = F.mveeCenter j) ∧
      F.priorDist = uniformFinitePossibilityDist 10 ∧
      F.unnormalizedPost = espfConjunctiveUpdate F.priorDist q ∧
      F.postDist = espfNormalizedDist F.priorDist q ∧
      (∀ i : Fin 10, F.postDist i ≤ F.priorDist i) ∧
      Real.log F.mveeShape.det < 0 ∧
      L_core * L_coreᵀ = F.mveeShape ∧
      L_e = L_core ∧
      empiricalVar q = empiricalVar (fun i ↦
        (L_core⁻¹ *ᵥ (F.support i - F.mveeCenter)) ⬝ᵥ
          (L_core⁻¹ *ᵥ (F.support i - F.mveeCenter))) ∧
      (∀ α ∈ Ioc (0 : ℝ) 1,
        espfMinSurvivors 2 ≤ (espfAlphaCut F.postDist α).card ∧
          0 < mveeDet F.support (espfAlphaCut F.postDist α)) ∧
      (∃ P_inner : Matrix (Fin 2) (Fin 2) ℝ,
        IsMVEE F.support (espfAlphaCut F.postDist 1) F.mveeCenter P_inner ∧
          HasVFISpectralBounds P_inner F.vfiLower F.vfiUpper) ∧
      possibilisticEntropy F.support F.postDist <
        possibilisticEntropy F.support F.priorDist +
          ((2 : ℝ) / 2) * Real.log (1 - espfInfoContent F.priorDist q) ∧
      possibilisticEntropy F.support F.postDist <
        possibilisticEntropy F.support F.priorDist +
          ((2 : ℝ) / 2) * Real.log (1 - espfChoquetInfoContent F.priorDist q) := by
  refine ⟨pcrbWitnessFilter, pcrbLe, pcrbLe, 0, ?_⟩
  dsimp only [pcrbWitnessFilter]
  have hcut1 : espfAlphaCut (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ) 1 =
      pcrbInner6 :=
    pcrb_twoLevel_alphaCut_gt pcrb_postDist_eq (Real.exp_lt_one_iff.mpr (by norm_num)) le_rfl
  have hα_lt : Real.exp (-2499 / 5000 : ℝ) < 3 / 4 := by
    have hgt : (4 / 3 : ℝ) < Real.exp (2499 / 5000 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (2499 / 5000 : ℝ) ≠ 0)]
    have hinv : (Real.exp (2499 / 5000 : ℝ))⁻¹ < (4 / 3 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hgt
    rw [show (-2499 / 5000 : ℝ) = -(2499 / 5000) by norm_num, Real.exp_neg]
    exact hinv.trans_eq (by norm_num)
  have hlog_lt : Real.log (1 / 2500 : ℝ) < -4 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he4 : Real.exp 4 < (2500 : ℝ) := by
      rw [show Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      have hpow := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    have hlog2500 : (4 : ℝ) < Real.log 2500 := by
      rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) he4
    rw [one_div, Real.log_inv]; linarith
  have hdiff_lt :
      possibilisticEntropy pcrbCloud (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ) -
        possibilisticEntropy pcrbCloud (uniformFinitePossibilityDist 10) < -1 / 2 := by
    rw [pcrb_post_entropy_sub_prior]; nlinarith
  have hsug :
      Real.log (1 - espfInfoContent (uniformFinitePossibilityDist 10) pcrbQ) = -1 / 2 := by
    rw [log_one_sub_espfInfoContent, pcrb_aggregateSurprisal_eq]; norm_num
  have hchoq :
      Real.log (1 - espfChoquetInfoContent (uniformFinitePossibilityDist 10) pcrbQ) = -1 / 2 := by
    rw [log_one_sub_espfChoquetInfoContent, pcrb_choquetSurprisal_eq]; norm_num
  refine ⟨pcrbCloud_injective, pcrbCloud_centroid, rfl, rfl, rfl,
    fun i ↦ by
      rw [uniformFinitePossibilityDist_apply]
      exact (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ).val_le_one i,
    ?_, ?_, rfl, ?_, ?_,
    ⟨(1 / 10000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      by rw [hcut1]; exact pcrbCloud_isMVEE_inner,
      hasVFISpectralBounds_scalar (by norm_num) le_rfl (by norm_num)⟩,
    ?_, ?_⟩
  · have hdet : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 / 16 := by
      norm_num [Matrix.det_smul, Matrix.det_one]
    rw [hdet]; exact Real.log_neg (by norm_num) (by norm_num)
  · simp only [pcrbLe, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]; norm_num
  · congr 1; funext i; exact pcrbQ_eq_core_distSq i
  · intro α hα
    by_cases hle : α ≤ Real.exp (-2499 / 5000)
    · rw [pcrb_twoLevel_alphaCut_le (Real.exp_le_one_iff.mpr (by norm_num)) pcrb_postDist_eq hle]
      exact ⟨by rw [Finset.card_univ, Fintype.card_fin, espfMinSurvivors_def]; norm_num,
        pcrbCloud_isMVEE_full.mveeDet_pos⟩
    · rw [pcrb_twoLevel_alphaCut_gt pcrb_postDist_eq (lt_of_not_ge hle) hα.2]
      exact ⟨by rw [pcrbInner6_card, espfMinSurvivors_def]; norm_num,
        pcrbCloud_isMVEE_inner.mveeDet_pos⟩
  · change possibilisticEntropy pcrbCloud
      (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ) <
        possibilisticEntropy pcrbCloud (uniformFinitePossibilityDist 10) +
          ((2 : ℝ) / 2) * Real.log (1 - espfInfoContent (uniformFinitePossibilityDist 10) pcrbQ)
    rw [hsug]; linarith
  · change possibilisticEntropy pcrbCloud
      (espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ) <
        possibilisticEntropy pcrbCloud (uniformFinitePossibilityDist 10) +
          ((2 : ℝ) / 2) *
            Real.log (1 - espfChoquetInfoContent (uniformFinitePossibilityDist 10) pcrbQ)
    rw [hchoq]; linarith

/-- Non-vacuity of the standing and local hypotheses of Lemma 3.3 (PCRB): there exists a pairwise
distinct 10-point 2D cross-polytope cloud forming a genuine `IsEpistemicallyAdmissibleStep 2 10`
in the falsification regime ($\log \det \Pi_k < 0$), with linear identity observation
$h = \mathrm{id}$, exact innovation-state isotropy (eq. (10)), VFI spectral bounds on both full and
inner MVEEs, non-degenerate $\alpha$-cuts on all of $(0, 1]$, and exact ESPF conjunctive update
and max-normalization. -/
theorem nonvacuity_pcrb_standing_hypotheses :
    ∃ (F : IsEpistemicallyAdmissibleStep 2 10) (L_e L_core : Matrix (Fin 2) (Fin 2) ℝ)
      (y_k : Fin 2 → ℝ),
      let q : Fin 10 → ℝ := fun i ↦ whitenedInnovation L_e id y_k (F.support i)
      Function.Injective F.support ∧
      (∀ j : Fin 2, empiricalMean (fun i ↦ F.support i j) = F.mveeCenter j) ∧
      F.priorDist = uniformFinitePossibilityDist 10 ∧
      F.unnormalizedPost = espfConjunctiveUpdate F.priorDist q ∧
      F.postDist = espfNormalizedDist F.priorDist q ∧
      (∀ i : Fin 10, F.postDist i ≤ F.priorDist i) ∧
      Real.log F.mveeShape.det < 0 ∧
      L_core * L_coreᵀ = F.mveeShape ∧
      L_e = L_core ∧
      empiricalVar q = empiricalVar (fun i ↦
        (L_core⁻¹ *ᵥ (F.support i - F.mveeCenter)) ⬝ᵥ
          (L_core⁻¹ *ᵥ (F.support i - F.mveeCenter))) ∧
      (∀ α ∈ Ioc (0 : ℝ) 1,
        espfMinSurvivors 2 ≤ (espfAlphaCut F.postDist α).card ∧
          0 < mveeDet F.support (espfAlphaCut F.postDist α)) ∧
      (∃ P_inner : Matrix (Fin 2) (Fin 2) ℝ,
        IsMVEE F.support (espfAlphaCut F.postDist 1) F.mveeCenter P_inner ∧
          HasVFISpectralBounds P_inner F.vfiLower F.vfiUpper) := by
  rcases refute_lemma_3_3_pcrb with
    ⟨F, L_e, L_core, y_k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _⟩
  exact ⟨F, L_e, L_core, y_k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end PCRBRefutation

/-! ### 3. Sound upstream lemmas of Lemma 3.7 and Remark 3.9 -/

section MinimaxUpstream

/-- A survivor subset $J \subseteq \mathrm{Fin}\ M$ of cardinality $N_{\mathrm{target}}$ is a
minimum-$q$ survivor set if $q^{(i)} \le q^{(j)}$ for all $i \in J$ and $j \notin J$. -/
def IsMinQSurvivorSet {M : ℕ} (q : Fin M → ℝ) (N_target : ℕ) (J : Finset (Fin M)) : Prop :=
  J.card = N_target ∧ ∀ i ∈ J, ∀ j ∉ J, q i ≤ q j

/-- Definitional unfolding of `IsMinQSurvivorSet`. -/
theorem isMinQSurvivorSet_def {M : ℕ} (q : Fin M → ℝ) (N_target : ℕ) (J : Finset (Fin M)) :
    IsMinQSurvivorSet q N_target J = (J.card = N_target ∧ ∀ i ∈ J, ∀ j ∉ J, q i ≤ q j) := by
  rw [IsMinQSurvivorSet]

/-- A survivor subset $J \subseteq \mathrm{Fin}\ M$ of cardinality $N_{\mathrm{target}}$ is a
strict minimum-$q$ survivor set (no boundary ties) if $q^{(i)} < q^{(j)}$ for all $i \in J$,
$j \notin J$. -/
def IsStrictMinQSurvivorSet {M : ℕ} (q : Fin M → ℝ) (N_target : ℕ) (J : Finset (Fin M)) : Prop :=
  J.card = N_target ∧ ∀ i ∈ J, ∀ j ∉ J, q i < q j

/-- Definitional unfolding of `IsStrictMinQSurvivorSet`. -/
theorem isStrictMinQSurvivorSet_def {M : ℕ} (q : Fin M → ℝ) (N_target : ℕ) (J : Finset (Fin M)) :
    IsStrictMinQSurvivorSet q N_target J =
      (J.card = N_target ∧ ∀ i ∈ J, ∀ j ∉ J, q i < q j) := by rw [IsStrictMinQSurvivorSet]

/-- Every strict minimum-$q$ survivor set is in particular a minimum-$q$ survivor set. -/
theorem IsStrictMinQSurvivorSet.toMinQ {M : ℕ} {q : Fin M → ℝ} {N_target : ℕ}
    {J : Finset (Fin M)} (h : IsStrictMinQSurvivorSet q N_target J) :
    IsMinQSurvivorSet q N_target J := ⟨h.1, fun i hi j hj ↦ (h.2 i hi j hj).le⟩

/-- Uniqueness of the minimum-$q$ survivor set when there are no boundary ties: any
`IsMinQSurvivorSet` coincides with a `IsStrictMinQSurvivorSet` of the same cardinality. -/
theorem isStrictMinQSurvivorSet_unique {M : ℕ} {q : Fin M → ℝ} {N_target : ℕ}
    {J₁ J₂ : Finset (Fin M)} (h₁ : IsStrictMinQSurvivorSet q N_target J₁)
    (h₂ : IsMinQSurvivorSet q N_target J₂) : J₁ = J₂ := by
  by_contra hne
  have hsub : ¬ J₁ ⊆ J₂ := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by rw [h₁.1, h₂.1]))
  have hsub' : ¬ J₂ ⊆ J₁ := fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by rw [h₁.1, h₂.1])).symm
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hsub
  obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp hsub'
  exact not_lt_of_ge (h₂.2 j hj2 i hi2) (h₁.2 i hi1 j hj1)

/-- Survivor $\alpha$-cut $C_\alpha(J, \rho) = \{i \in J \mid \rho^{(i)} \ge \alpha\}$. -/
def espfSurvivorAlphaCut {M : ℕ} (J : Finset (Fin M)) (ρ : Fin M → ℝ) (α : ℝ) : Finset (Fin M) :=
  J.filter fun i ↦ α ≤ ρ i

/-- Definitional unfolding of `espfSurvivorAlphaCut`. -/
theorem espfSurvivorAlphaCut_def {M : ℕ} (J : Finset (Fin M)) (ρ : Fin M → ℝ) (α : ℝ) :
    espfSurvivorAlphaCut J ρ α = J.filter fun i ↦ α ≤ ρ i := by rw [espfSurvivorAlphaCut]

/-- Membership characterization for `espfSurvivorAlphaCut`. -/
@[simp]
theorem mem_espfSurvivorAlphaCut_iff {M : ℕ} {J : Finset (Fin M)} {ρ : Fin M → ℝ} {α : ℝ}
    {i : Fin M} : i ∈ espfSurvivorAlphaCut J ρ α ↔ i ∈ J ∧ α ≤ ρ i := by
  simp [espfSurvivorAlphaCut_def]

/-- On $J = \mathrm{univ}$, `espfSurvivorAlphaCut` coincides with `espfAlphaCut`. -/
@[simp]
theorem espfSurvivorAlphaCut_univ {M : ℕ} (ρ : Fin M → ℝ) (α : ℝ) :
    espfSurvivorAlphaCut Finset.univ ρ α = espfAlphaCut ρ α := by ext i; simp

/-- Survivor $\alpha$-cut genuine MVEE volume
$V^J_\alpha = c_n (\det \Pi_{\mathrm{MVEE}}(C_\alpha(J, \rho)))^{1/2}$. -/
def espfSurvivorAlphaCutVolume {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    (J : Finset (Fin M)) (ρ : Fin M → ℝ) (α : ℝ) : ℝ :=
  mveeVolume χ (espfSurvivorAlphaCut J ρ α)

/-- Definitional unfolding of `espfSurvivorAlphaCutVolume`. -/
theorem espfSurvivorAlphaCutVolume_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    (J : Finset (Fin M)) (ρ : Fin M → ℝ) (α : ℝ) :
    espfSurvivorAlphaCutVolume χ J ρ α = mveeVolume χ (espfSurvivorAlphaCut J ρ α) := by
  rw [espfSurvivorAlphaCutVolume]

/-- Survivor-pair possibilistic entropy $H(J, \rho) = \int_0^1 \log V^J_\alpha \, d\alpha$. -/
def espfSurvivorPairEntropy {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    (J : Finset (Fin M)) (ρ : Fin M → ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, Real.log (espfSurvivorAlphaCutVolume χ J ρ α)

/-- Definitional unfolding of `espfSurvivorPairEntropy`. -/
theorem espfSurvivorPairEntropy_def {n M : ℕ} (χ : Fin M → (Fin n → ℝ))
    (J : Finset (Fin M)) (ρ : Fin M → ℝ) :
    espfSurvivorPairEntropy χ J ρ =
      ∫ α in (0 : ℝ)..1, Real.log (espfSurvivorAlphaCutVolume χ J ρ α) := by
  rw [espfSurvivorPairEntropy]

/-- Lemma 3.7, Step 1: for $\alpha > 0$, the compatibility $\alpha$-cut on $J$ equals
$\{i \in J \mid q^{(i)} \le -2 \log \alpha\}$. -/
theorem espfSurvivorAlphaCut_compatibility_eq {M : ℕ} (J : Finset (Fin M)) (q : Fin M → ℝ)
    {α : ℝ} (hα : 0 < α) :
    espfSurvivorAlphaCut J (fun i ↦ espfCompatibility (q i)) α =
      J.filter (fun i ↦ q i ≤ -2 * Real.log α) := by
  ext i
  simp only [mem_espfSurvivorAlphaCut_iff, Finset.mem_filter, espfCompatibility_def]
  constructor
  · rintro ⟨hi, hle⟩
    have hlog : Real.log α ≤ -(1 / 2 : ℝ) * q i := by
      rw [← Real.exp_le_exp, Real.exp_log hα]; exact hle
    exact ⟨hi, by linarith⟩
  · rintro ⟨hi, hle⟩
    exact ⟨hi, by rw [← Real.exp_log hα, Real.exp_le_exp]; linarith⟩

/-- Lemma 3.7, Step 2 (linear affine innovation identity): for $h(x) = H x + b$ and any
evidence-consistent point $x^*$ with $H x^* + b = y_k$,
$q_k(x) = \|L_e^{-1} H (x - x^*)\|_2^2$. -/
theorem whitenedInnovation_linear_eq {n m : ℕ} (L_e : Matrix (Fin m) (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (b y_k : Fin m → ℝ) (xStar x : Fin n → ℝ)
    (hStar : H *ᵥ xStar + b = y_k) :
    whitenedInnovation L_e (fun z ↦ H *ᵥ z + b) y_k x =
      ((L_e⁻¹ * H) *ᵥ (x - xStar)) ⬝ᵥ ((L_e⁻¹ * H) *ᵥ (x - xStar)) := by
  rw [whitenedInnovation_def, ← hStar]
  have hsub : (H *ᵥ xStar + b) - (H *ᵥ x + b) = -(H *ᵥ (x - xStar)) := by
    rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub, neg_sub]
  rw [hsub, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Matrix.mulVec_mulVec]

/-- Remark 3.9 (joint monotonicity of the max-min kernel extension): enlarging the survivor set
$J_1 \subseteq J_2$ and increasing the survivor possibilities $p_1 \le p_2$ on $J_1$ pointwise
increases the kernel extension $\max_{j \in J} \min(p^{(j)}, \kappa(x, \chi^{(j)}))$. -/
theorem espfKernelExtension_mono {M : ℕ} {X : Type*}
    {J₁ J₂ : Finset (Fin M)} (hJ₁ : J₁.Nonempty) (hJ₂ : J₂.Nonempty)
    (hJ : J₁ ⊆ J₂) {p₁ p₂ : Fin M → ℝ} (hp : ∀ j ∈ J₁, p₁ j ≤ p₂ j)
    (χ : Fin M → X) (κ : X → X → ℝ) (x : X) :
    espfKernelExtension J₁ hJ₁ p₁ χ κ x ≤ espfKernelExtension J₂ hJ₂ p₂ χ κ x := by
  rw [espfKernelExtension_def, espfKernelExtension_def]
  exact Finset.sup'_le hJ₁ _ fun j hj ↦
    (min_le_min_right _ (hp j hj)).trans
      (Finset.le_sup' (fun k ↦ min (p₂ k) (κ x (χ k))) (hJ hj))

/-- Remark 3.9 ($\alpha$-cut dilation / survivor containment): for a reflexive similarity kernel
($\kappa(x, x) = 1$) and survivor possibilities bounded above by $1$, every survivor $j$ in the
survivor $\alpha$-cut $C_\alpha(J, p)$ lies in the $\alpha$-cut of the regenerated kernel
extension, i.e. $\alpha \le \tilde{\pi}_{\mathrm{ext}}(\chi^{(j)})$. -/
theorem survivor_mem_espfKernelExtension_alphaCut {M : ℕ} {X : Type*}
    (J : Finset (Fin M)) (hJ : J.Nonempty) {p : Fin M → ℝ}
    (hp1 : ∀ j ∈ J, p j ≤ 1) (χ : Fin M → X) {κ : X → X → ℝ}
    (hκ_refl : ∀ x, κ x x = 1) {α : ℝ} {j : Fin M}
    (hj : j ∈ espfSurvivorAlphaCut J p α) :
    α ≤ espfKernelExtension J hJ p χ κ (χ j) := by
  rw [mem_espfSurvivorAlphaCut_iff] at hj
  rw [espfKernelExtension_def]
  have hself : min (p j) (κ (χ j) (χ j)) = p j := by
    rw [hκ_refl, min_eq_left (hp1 j hj.1)]
  exact hj.2.trans (hself ▸ Finset.le_sup' (fun k ↦ min (p k) (κ (χ j) (χ k))) hj.1)

/-- Remark 3.9 (kernel extension $\alpha$-cut monotonicity): if $p_1 \le p_2$ on the survivor set
$J$, then every $\alpha$-cut of the max-min kernel extension on any regenerated cloud
$\chi_{\mathrm{new}}$ is monotonically nested. -/
theorem espfKernelExtension_alphaCut_subset {M M' : ℕ} {X : Type*}
    (J : Finset (Fin M)) (hJ : J.Nonempty) {p₁ p₂ : Fin M → ℝ}
    (hp : ∀ j ∈ J, p₁ j ≤ p₂ j) (χ : Fin M → X) (κ : X → X → ℝ)
    (χ_new : Fin M' → X) (α : ℝ) :
    espfAlphaCut (fun i ↦ espfKernelExtension J hJ p₁ χ κ (χ_new i)) α ⊆
      espfAlphaCut (fun i ↦ espfKernelExtension J hJ p₂ χ κ (χ_new i)) α :=
  espfAlphaCut_mono_dist (fun i ↦ espfKernelExtension_mono_dist J hJ hp χ κ (χ_new i)) α

/-- Remark 3.9 (kernel extension MVEE volume monotonicity): if $p_1 \le p_2$ on the survivor set
$J$, then the genuine MVEE volume of every regenerated $\alpha$-cut under $p_1$ is at most that
under $p_2$. -/
theorem espfKernelExtension_mveeVolume_mono {n M M' : ℕ}
    (J : Finset (Fin M)) (hJ : J.Nonempty) {p₁ p₂ : Fin M → ℝ}
    (hp : ∀ j ∈ J, p₁ j ≤ p₂ j) (χ : Fin M → (Fin n → ℝ))
    (κ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (χ_new : Fin M' → (Fin n → ℝ)) (α : ℝ) :
    mveeVolume χ_new (espfAlphaCut (fun i ↦ espfKernelExtension J hJ p₁ χ κ (χ_new i)) α) ≤
      mveeVolume χ_new (espfAlphaCut (fun i ↦ espfKernelExtension J hJ p₂ χ κ (χ_new i)) α) :=
  mveeVolume_mono χ_new (espfKernelExtension_alphaCut_subset J hJ hp χ κ χ_new α)

end MinimaxUpstream

/-! ### 4. Formal refutations of Lemma 3.7 (Minimax Evidence-Optimality) -/

section MinimaxRefutation

/-- Formal refutation of Lemma 3.7, Claim (a) (minimum-$q$ survivor selection fails to minimize
MVEE log-determinant even for linear $h = \mathrm{id}$ with pairwise distinct innovations in the
falsification regime): on $\chi = (-1/5, 0, 1/4, 3/10) \subset \mathbb{R}^1$ with $y_k = 0$ and
$L_e = I_1$, the unique 3-element minimum-$q$ subset $J^* = \{0, 1, 2\}$ has
$\det \Pi_{\mathrm{MVEE}}(J^*) = 81/1600$, strictly larger than
$\det \Pi_{\mathrm{MVEE}}(J_{\mathrm{alt}}) = 9/400$ for the evidence-only alternative
$J_{\mathrm{alt}} = \{1, 2, 3\}$. -/
theorem refute_lemma_3_7_min_q_mvee :
    ∃ (χ : Fin 4 → (Fin 1 → ℝ)) (JStar JAlt : Finset (Fin 4)),
      let q : Fin 4 → ℝ := fun i ↦
        whitenedInnovation (1 : Matrix (Fin 1) (Fin 1) ℝ) id 0 (χ i)
      Function.Injective χ ∧
      Function.Injective q ∧
      Real.log (mveeDet χ Finset.univ) < 0 ∧
      IsStrictMinQSurvivorSet q 3 JStar ∧
      JAlt.card = 3 ∧
      espfMinSurvivors 1 ≤ JAlt.card ∧
      mveeDet χ JAlt = 9 / 400 ∧
      mveeDet χ JStar = 81 / 1600 ∧
      Real.log (mveeDet χ JAlt) < Real.log (mveeDet χ JStar) := by
  let χ : Fin 4 → (Fin 1 → ℝ) :=
    ![fun _ ↦ (-1 / 5 : ℝ), fun _ ↦ 0, fun _ ↦ 1 / 4, fun _ ↦ 3 / 10]
  let JStar : Finset (Fin 4) := {0, 1, 2}
  let JAlt : Finset (Fin 4) := {1, 2, 3}
  let q : Fin 4 → ℝ := fun i ↦ whitenedInnovation (1 : Matrix (Fin 1) (Fin 1) ℝ) id 0 (χ i)
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hq : ∀ i : Fin 4, q i = (χ i 0) ^ 2 := fun i ↦ by
    simp only [q, whitenedInnovation_def, id_eq, zero_sub, h1inv, Matrix.mulVec_neg,
      one_mulVec, dotProduct, Fin.sum_univ_one, Pi.neg_apply, neg_mul_neg, sq]
  have hmvee_full :
      IsMVEE χ Finset.univ (fun _ ↦ ((-1 / 5 : ℝ) + 3 / 10) / 2)
        ((((3 / 10 - (-1 / 5 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    isMVEE_oneDim_interval (by norm_num) (fun i _ ↦ by fin_cases i <;> norm_num [χ])
      ⟨0, Finset.mem_univ _, by simp [χ]⟩ ⟨3, Finset.mem_univ _, by simp [χ]⟩
  have hmvee_star :
      IsMVEE χ JStar (fun _ ↦ ((-1 / 5 : ℝ) + 1 / 4) / 2)
        ((((1 / 4 - (-1 / 5 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    isMVEE_oneDim_interval (by norm_num)
      (fun i hi ↦ by fin_cases i <;> simp [JStar] at hi <;> norm_num [χ])
      ⟨0, by decide, by simp [χ]⟩ ⟨2, by decide, by simp [χ]⟩
  have hmvee_alt :
      IsMVEE χ JAlt (fun _ ↦ ((0 : ℝ) + 3 / 10) / 2)
        ((((3 / 10 - (0 : ℝ)) / 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    isMVEE_oneDim_interval (by norm_num)
      (fun i hi ↦ by fin_cases i <;> simp [JAlt] at hi <;> norm_num [χ])
      ⟨1, by decide, by simp [χ]⟩ ⟨3, by decide, by simp [χ]⟩
  have hdet_full : mveeDet χ Finset.univ = 1 / 16 := by
    rw [hmvee_full.mveeDet_eq]; norm_num [Matrix.det_smul, Matrix.det_one]
  have hdet_star : mveeDet χ JStar = 81 / 1600 := by
    rw [hmvee_star.mveeDet_eq]; norm_num [Matrix.det_smul, Matrix.det_one]
  have hdet_alt : mveeDet χ JAlt = 9 / 400 := by
    rw [hmvee_alt.mveeDet_eq]; norm_num [Matrix.det_smul, Matrix.det_one]
  refine ⟨χ, JStar, JAlt, ?_, ?_, ?_, ?_, by decide,
    by rw [espfMinSurvivors_def]; decide, hdet_alt, hdet_star, ?_⟩
  · intro i j hij
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [χ] at h0
  · intro i j hij
    change q i = q j at hij
    rw [hq i, hq j] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [χ] at hij
  · rw [hdet_full]; exact Real.log_neg (by norm_num) (by norm_num)
  · refine ⟨by decide, fun i hi j hj ↦ ?_⟩
    change q i < q j
    rw [hq i, hq j]
    fin_cases i <;> fin_cases j <;> simp [JStar] at hi hj <;> norm_num [χ]
  · rw [hdet_alt, hdet_star]; exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Formal refutation of Lemma 3.7, Claim (b) (unnormalized compatibility $\rho^*(i) = e^{-q_i/2}$
fails the normalization requirement $\max_{i \in J} \rho(i) = 1$): whenever every survivor
$i \in J$ has strictly positive innovation $q^{(i)} > 0$, every compatibility value is strictly
less than $1$. -/
theorem refute_lemma_3_7_rhoStar_unnormalized {M : ℕ} {J : Finset (Fin M)} {q : Fin M → ℝ}
    (hq : ∀ i ∈ J, 0 < q i) :
    (∀ i ∈ J, espfCompatibility (q i) < 1) ∧ ¬ ∃ i ∈ J, espfCompatibility (q i) = 1 := by
  have hlt : ∀ i ∈ J, espfCompatibility (q i) < 1 := fun i hi ↦ by
    rw [espfCompatibility_def, Real.exp_lt_one_iff]; linarith [hq i hi]
  exact ⟨hlt, fun ⟨i, hi, heq⟩ ↦ (hlt i hi).ne heq⟩

/-- Formal refutation of Lemma 3.7, Claim (b) (strict suboptimality even after max-normalization):
on the zero-centered 10-point 2D cross-polytope cloud with $J^* = \mathrm{univ}$, linear
observation $h = \mathrm{id}$, exact isotropy (eq. (10)), non-degenerate inner 1-cut MVEE, and
falsification regime ($\log \det \Pi_k < 0$), the max-normalized compatibility assignment
$\tilde{\rho}^*(i) = \mathrm{Comp}(q_i) / \max_j \mathrm{Comp}(q_j)$ is strictly beaten in
$H(J^*, \rho)$ by the evidence-only, normalized, innovation-order-preserving assignment
$\rho'(i) = (\tilde{\rho}^*(i))^2$. -/
theorem refute_lemma_3_7_compatibility_suboptimal :
    ∃ (χ : Fin 10 → (Fin 2 → ℝ)) (L_e : Matrix (Fin 2) (Fin 2) ℝ) (y_k : Fin 2 → ℝ),
      let q : Fin 10 → ℝ := fun i ↦ whitenedInnovation L_e id y_k (χ i)
      let ρStar : Fin 10 → ℝ := espfNormalizedDist (uniformFinitePossibilityDist 10) q
      let ρAlt : Fin 10 → ℝ := fun i ↦ (ρStar i) ^ 2
      Function.Injective χ ∧
      (∀ j : Fin 2, empiricalMean (fun i ↦ χ i j) = 0) ∧
      Real.log (mveeDet χ Finset.univ) < 0 ∧
      empiricalVar q = empiricalVar (fun i ↦
        (L_e⁻¹ *ᵥ (χ i - 0)) ⬝ᵥ (L_e⁻¹ *ᵥ (χ i - 0))) ∧
      (∀ i : Fin 10, 0 < ρAlt i ∧ ρAlt i ≤ 1) ∧
      (∃ i : Fin 10, ρAlt i = 1) ∧
      (∀ i j : Fin 10, q i ≤ q j ↔ ρAlt j ≤ ρAlt i) ∧
      espfMinSurvivors 2 ≤ (espfSurvivorAlphaCut Finset.univ ρStar 1).card ∧
      espfMinSurvivors 2 ≤ (espfSurvivorAlphaCut Finset.univ ρAlt 1).card ∧
      0 < mveeDet χ (espfSurvivorAlphaCut Finset.univ ρAlt 1) ∧
      espfSurvivorPairEntropy χ Finset.univ ρAlt <
        espfSurvivorPairEntropy χ Finset.univ ρStar := by
  refine ⟨pcrbCloud, pcrbLe, 0, ?_⟩
  set α_out : ℝ := Real.exp (-2499 / 5000)
  let ρStar : Fin 10 → ℝ := espfNormalizedDist (uniformFinitePossibilityDist 10) pcrbQ
  let ρAlt : Fin 10 → ℝ := fun i ↦ (ρStar i) ^ 2
  have hα_pos : 0 < α_out := Real.exp_pos _
  have hα_lt1 : α_out < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hα2_pos : 0 < α_out ^ 2 := sq_pos_of_pos hα_pos
  have hα2_lt : α_out ^ 2 < α_out := by nlinarith
  have hα2_lt1 : α_out ^ 2 < 1 := hα2_lt.trans hα_lt1
  have hρAlt_eq : ∀ i : Fin 10, ρAlt i = if i.val < 4 then α_out ^ 2 else 1 := fun i ↦ by
    simp only [ρAlt, ρStar, pcrb_postDist_eq, α_out]; split_ifs <;> norm_num
  have hent_two : ∀ {p : Fin 10 → ℝ} {a : ℝ}, 0 ≤ a → a ≤ 1 →
      (∀ i : Fin 10, p i = if i.val < 4 then a else 1) →
      espfSurvivorPairEntropy pcrbCloud Finset.univ p =
        a * Real.log (mveeVolume pcrbCloud Finset.univ) +
          (1 - a) * Real.log (mveeVolume pcrbCloud pcrbInner6) := fun {p a} ha0 ha1 hp ↦ by
    rw [espfSurvivorPairEntropy_def]
    refine integral_twoLevel_step ha0 ha1 (fun α hα ↦ ?_) (fun α hα ↦ ?_)
    · rw [espfSurvivorAlphaCutVolume_def, espfSurvivorAlphaCut_univ,
        pcrb_twoLevel_alphaCut_le ha1 hp hα.2]
    · rw [espfSurvivorAlphaCutVolume_def, espfSurvivorAlphaCut_univ,
        pcrb_twoLevel_alphaCut_gt hp hα.1 hα.2]
  have hdet_full : mveeDet pcrbCloud Finset.univ = 1 / 16 := by
    rw [pcrbCloud_isMVEE_full.mveeDet_eq]; norm_num [Matrix.det_smul, Matrix.det_one]
  refine ⟨pcrbCloud_injective, pcrbCloud_centroid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdet_full]; exact Real.log_neg (by norm_num) (by norm_num)
  · congr 1; funext i; exact pcrbQ_eq_core_distSq i
  · intro i
    change 0 < ρAlt i ∧ ρAlt i ≤ 1
    rw [hρAlt_eq i]
    split_ifs
    · exact ⟨hα2_pos, hα2_lt1.le⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  · exact ⟨4, by change ρAlt 4 = 1; rw [hρAlt_eq 4]; norm_num⟩
  · intro i j
    change pcrbQ i ≤ pcrbQ j ↔ ρAlt j ≤ ρAlt i
    rw [pcrbQ_eq i, pcrbQ_eq j, hρAlt_eq i, hρAlt_eq j]
    split_ifs <;> constructor <;> intro h <;> linarith
  · change espfMinSurvivors 2 ≤ (espfSurvivorAlphaCut Finset.univ ρStar 1).card
    rw [espfSurvivorAlphaCut_univ, pcrb_twoLevel_alphaCut_gt pcrb_postDist_eq hα_lt1 le_rfl,
      pcrbInner6_card, espfMinSurvivors_def]
    norm_num
  · change espfMinSurvivors 2 ≤ (espfSurvivorAlphaCut Finset.univ ρAlt 1).card
    rw [espfSurvivorAlphaCut_univ, pcrb_twoLevel_alphaCut_gt hρAlt_eq hα2_lt1 le_rfl,
      pcrbInner6_card, espfMinSurvivors_def]
    norm_num
  · change 0 < mveeDet pcrbCloud (espfSurvivorAlphaCut Finset.univ ρAlt 1)
    rw [espfSurvivorAlphaCut_univ, pcrb_twoLevel_alphaCut_gt hρAlt_eq hα2_lt1 le_rfl]
    exact pcrbCloud_isMVEE_inner.mveeDet_pos
  · change espfSurvivorPairEntropy pcrbCloud Finset.univ ρAlt <
      espfSurvivorPairEntropy pcrbCloud Finset.univ ρStar
    rw [hent_two hα2_pos.le hα2_lt1.le hρAlt_eq, hent_two hα_pos.le hα_lt1.le pcrb_postDist_eq]
    have hlog_neg : Real.log (1 / 2500 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hdiff :
        (α_out ^ 2 * Real.log (mveeVolume pcrbCloud Finset.univ) +
          (1 - α_out ^ 2) * Real.log (mveeVolume pcrbCloud pcrbInner6)) -
        (α_out * Real.log (mveeVolume pcrbCloud Finset.univ) +
          (1 - α_out) * Real.log (mveeVolume pcrbCloud pcrbInner6)) =
        (α_out - α_out ^ 2) * Real.log (1 / 2500 : ℝ) := by
      linear_combination (α_out - α_out ^ 2) * pcrb_log_vol_diff
    nlinarith

end MinimaxRefutation

end Papers.arxiv_2603_10065
