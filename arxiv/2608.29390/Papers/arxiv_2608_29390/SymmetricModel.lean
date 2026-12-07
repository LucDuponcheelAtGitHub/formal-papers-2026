module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_29390.IdenticalTesting

/-!
# Symmetric Test and Find Model

This module formalizes Section 5 (Symmetric Test and Find Model) of the Test and Find (TF) problem,
specializing the identical-testing model ($a_i = a$, $b_i = b$) to the uniform prior $\pi_*$ on
$\Gamma_{n,k}$ while allowing site-dependent tag rewards $c_i$ and penalties $d_i$. Under $\pi_*$,
we establish unconditional site-occupancy probabilities, the polynomial-complexity formulas for the
marginal signal distribution $p(s)$, uniform conditional signal law given $N = x$, cell-constant
posterior $\theta(t, x)$ and its antitonicity and check-sum identities, the closed-form posterior
empty-box probabilities $\alpha^-(x, k)$ and $\alpha^+(x, k)$, the sufficiency of $(S_i, N)$ for
$T_i = 0$, and the symmetric optimal tagging procedure and expected reward.

## Main declarations

* Symmetric measure, occupancy & wrappers: `Papers.arxiv_2608_29390.tfSymmMeasure`,
  `Papers.arxiv_2608_29390.card_filter_tfAllocation_eq_one`,
  `Papers.arxiv_2608_29390.card_filter_tfAllocation_eq_zero`,
  `Papers.arxiv_2608_29390.tfSymmMeasure_real_fst_coord_one_choose`,
  `Papers.arxiv_2608_29390.tfSymmMeasure_real_fst_coord_one`,
  `Papers.arxiv_2608_29390.tfSymmMeasure_real_fst_coord_zero`,
  `Papers.arxiv_2608_29390.tfSymmMarginalProb`, `Papers.arxiv_2608_29390.tfSymmPosteriorProb`,
  `Papers.arxiv_2608_29390.tfSymmEmptyBoxProb`, `Papers.arxiv_2608_29390.tfSymmSiteReward`.
* Marginal signal law, cell posterior $\theta(t, x)$ & check-sums:
  `Papers.arxiv_2608_29390.tfSymmMarginalProb_eq_div_choose`,
  `Papers.arxiv_2608_29390.tfSymmMeasure_cond_zeroCount_real_snd`,
  `Papers.arxiv_2608_29390.tfSymmCellPosterior`,
  `Papers.arxiv_2608_29390.tfSymmPosteriorProb_eq_tfSymmCellPosterior`,
  `Papers.arxiv_2608_29390.tfSymmCellPosterior_eq_jointZeroPMF_div`,
  `Papers.arxiv_2608_29390.antitoneOn_tfSymmCellPosterior`,
  `Papers.arxiv_2608_29390.strictAntiOn_tfSymmCellPosterior`,
  `Papers.arxiv_2608_29390.sum_tfIdentCondProb_mul_card_tfZeroCell`,
  `Papers.arxiv_2608_29390.sum_tfSymmCellPosterior_mul_card_tfZeroCell`,
  `Papers.arxiv_2608_29390.sum_card_tfZeroCell`.
* Posterior empty-box formulas $\alpha^\pm(x, k)$ & sufficiency:
  `Papers.arxiv_2608_29390.tfAlphaMinus`, `Papers.arxiv_2608_29390.tfAlphaPlus`,
  `Papers.arxiv_2608_29390.sum_filter_empty_tfUniformPrior_mul_eq_tfAlphaMinus`,
  `Papers.arxiv_2608_29390.sum_filter_empty_tfUniformPrior_mul_eq_tfAlphaPlus`,
  `Papers.arxiv_2608_29390.tfSymmEmptyBoxProb_eq_tfAlphaMinus`,
  `Papers.arxiv_2608_29390.tfSymmEmptyBoxProb_eq_tfAlphaPlus`,
  `Papers.arxiv_2608_29390.mul_tfAlphaMinus_add_mul_tfAlphaPlus`,
  `Papers.arxiv_2608_29390.tfSymmMeasure_cond_snd_eq_cond_coord_and_zeroCount`.
* Symmetric optimal strategy & optimal expected reward:
  `Papers.arxiv_2608_29390.tfAlgoThreeAlpha`, `Papers.arxiv_2608_29390.tfAlgoThreeSiteReward`,
  `Papers.arxiv_2608_29390.IsAlgorithmThreeStrategy`,
  `Papers.arxiv_2608_29390.algorithmThreeStrategy`,
  `Papers.arxiv_2608_29390.tfAlgoThreeAlpha_eq_tfSymmEmptyBoxProb`,
  `Papers.arxiv_2608_29390.tfAlgoThreeSiteReward_eq_tfSymmSiteReward`,
  `Papers.arxiv_2608_29390.isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy`,
  `Papers.arxiv_2608_29390.tfStrategyExpectedReward_le_of_algorithmThree`,
  `Papers.arxiv_2608_29390.tfRandStrategyExpectedReward_le_of_algorithmThree`,
  `Papers.arxiv_2608_29390.tfOptimalReward_eq_sum_of_algorithmThree`.

## Source correspondence

Formalizes Section 5 (lines 350–452) of `arXiv:2608.29390v1`: unconditional
site occupancy (Eq. (17)), Proposition 3 (Eq. (18)),
Proposition 4 (sufficiency identity at line 415), Theorem 2, Algorithm 3, and the
optimal symmetric expected reward formula (line 450).

## Formalization Notes

None.
-/

public section

open scoped ENNReal ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

/-! ### 1. Symmetric Measure, Unconditional Site Occupancy, and Wrappers -/

private lemma sub_mul_choose_succ (m x : ℕ) (hx : x ≤ m + 1) :
    (m + 1 - x) * (m + 1).choose x = (m + 1) * m.choose x := by
  rcases x with _ | x'
  · simp
  · have hsucc := Nat.choose_succ_succ' m x'
    have hmul := Nat.add_one_mul_choose_eq m x'
    have hsplit : (m + 1 - (x' + 1)) + (x' + 1) = m + 1 := by omega
    nlinarith

private lemma cond_real_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {A : Set Ω₀} (hA : MeasurableSet A) (B : Set Ω₀) :
    (P[|A]).real B = P.real (A ∩ B) / P.real A := by
  by_cases hPA : P A = 0
  · have h0 : P.real A = 0 := by simp [measureReal_def, hPA]
    simp [cond_eq_zero_of_meas_eq_zero hPA, h0]
  · rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, measureReal_def, measureReal_def]

/-- Two-stage probability measure on `TFAllocation n k × TFSignal n` in the symmetric Test and Find
model with identical testing parameters `a, b ∈ [0, 1]` and uniform prior `tfUniformPrior n k hk`.
-/
noncomputable abbrev tfSymmMeasure (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : Measure (TFAllocation n k × TFSignal n) :=
  tfIdentMeasure a b ha hb (tfUniformPrior n k hk)

theorem tfSymmMeasure_def (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) :
    tfSymmMeasure n k hk a b ha hb = tfIdentMeasure a b ha hb (tfUniformPrior n k hk) := by rfl

/-- `tfSymmMeasure` is a probability measure on `TFAllocation n k × TFSignal n`. -/
scoped instance instIsProbabilityMeasureTfSymmMeasure (n k : ℕ) (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (tfSymmMeasure n k hk a b ha hb) :=
  instIsProbabilityMeasureTfIdentMeasure a b ha hb (tfUniformPrior n k hk)

/-- For `1 ≤ k`, the number of allocations `γ : TFAllocation n k` occupying box `i` (`γ.1 i = 1`)
is `(n - 1).choose (k - 1)`. -/
theorem card_filter_tfAllocation_eq_one {n k : ℕ} (hk1 : 1 ≤ k) (i : Fin n) :
    (Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 1)).card =
      (n - 1).choose (k - 1) := by
  have herase : ((Finset.univ.erase i).powersetCard (k - 1)).card = (n - 1).choose (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  rw [← herase]
  refine Finset.card_bij (fun γ _ ↦ ((tfAllocationEquivPowersetCard n k γ).1).erase i)
    (fun γ hγ ↦ ?_) (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) (fun B hB ↦ ?_)
  · have hi : i ∈ (tfAllocationEquivPowersetCard n k γ).1 := by
      simp [(Finset.mem_filter.mp hγ).2]
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ _), by
      rw [Finset.card_erase_of_mem hi, (tfAllocationEquivPowersetCard n k γ).2]⟩
  · have hi₁ : i ∈ (tfAllocationEquivPowersetCard n k γ₁).1 := by
      simp [(Finset.mem_filter.mp hγ₁).2]
    have hi₂ : i ∈ (tfAllocationEquivPowersetCard n k γ₂).1 := by
      simp [(Finset.mem_filter.mp hγ₂).2]
    refine (tfAllocationEquivPowersetCard n k).injective (Subtype.ext ?_)
    rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
  · rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
    have hiB : i ∉ B := fun hi ↦ (Finset.mem_erase.mp (hBsub hi)).1 rfl
    have hins_card : (insert i B).card = k := by
      rw [Finset.card_insert_of_notMem hiB, hBcard]
      omega
    let γ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm ⟨insert i B, hins_card⟩
    refine ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, ?_⟩, ?_⟩
    · simp [γ]
    · simp [γ, Finset.erase_insert hiB]

/-- The number of allocations `γ : TFAllocation n k` leaving box `i` empty (`γ.1 i = 0`) is
`(n - 1).choose k`. -/
theorem card_filter_tfAllocation_eq_zero {n k : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0)).card = (n - 1).choose k := by
  have herase : ((Finset.univ.erase i).powersetCard k).card = (n - 1).choose k := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  rw [← herase]
  refine Finset.card_bij (fun γ _ ↦ (tfAllocationEquivPowersetCard n k γ).1)
    (fun γ hγ ↦ ?_)
    (fun _ _ _ _ heq ↦ (tfAllocationEquivPowersetCard n k).injective (Subtype.ext heq))
    (fun B hB ↦ ?_)
  · refine Finset.mem_powersetCard.mpr ⟨fun j hj ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩,
      (tfAllocationEquivPowersetCard n k γ).2⟩
    intro hji
    subst j
    have h1 : γ.1 i = 1 := by simpa using hj
    have h0 : γ.1 i = 0 := (Finset.mem_filter.mp hγ).2
    exact absurd (h0.symm.trans h1) (by decide)
  · rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
    have hiB : i ∉ B := fun hi ↦ (Finset.mem_erase.mp (hBsub hi)).1 rfl
    let γ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm ⟨B, hBcard⟩
    refine ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, ?_⟩, ?_⟩
    · simp [γ, hiB]
    · simp [γ]

/-- Under `tfSymmMeasure` with `1 ≤ k ≤ n`, the unconditional probability that box `i` is occupied
equals $\binom{n - 1}{k - 1} / \binom{n}{k}$. -/
theorem tfSymmMeasure_real_fst_coord_one_choose {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (tfSymmMeasure n k hk a b ha hb).real {ω | ω.1.1 i = 1} =
      ((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) := by
  have happ := tfMeasure_real_fst_coord_eq (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) (tfUniformPrior n k hk) i 1
  rw [tfSymmMeasure_def, tfIdentMeasure_def, happ]
  simp_rw [toReal_tfUniformPrior, Finset.sum_const, card_filter_tfAllocation_eq_one hk1 i,
    nsmul_eq_mul, mul_one_div]

/-- Under `tfSymmMeasure` with `k ≤ n`, the unconditional probability that box `i` is occupied
equals $k / n$. -/
theorem tfSymmMeasure_real_fst_coord_one {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (tfSymmMeasure n k hk a b ha hb).real {ω | ω.1.1 i = 1} = (k : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have happ := tfMeasure_real_fst_coord_eq (Function.const (Fin n) a) (Function.const (Fin n) b)
      (fun _ ↦ ha) (fun _ ↦ hb) (tfUniformPrior n 0 hk) i 1
    rw [tfSymmMeasure_def, tfIdentMeasure_def, happ]
    have hempty : Finset.univ.filter (fun γ : TFAllocation n 0 ↦ γ.1 i = 1) = ∅ := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h1
      have hcard := card_filter_eq_one_tfAllocation γ
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ γ.1 j = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
      exact (Finset.card_ne_zero_of_mem hmem) hcard
    simp [hempty]
  · rw [tfSymmMeasure_real_fst_coord_one_choose hkpos hk a b ha hb i]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCk_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    rw [div_eq_div_iff hCk_ne hn_ne]
    have hnat : n * (n - 1).choose (k - 1) = n.choose k * k := by
      simpa [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hkpos] using
        Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hreal : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * (k : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Under `tfSymmMeasure` with `k ≤ n`, the unconditional probability that box `i` is empty equals
$\binom{n - 1}{k} / \binom{n}{k}$. -/
theorem tfSymmMeasure_real_fst_coord_zero_choose {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (tfSymmMeasure n k hk a b ha hb).real {ω | ω.1.1 i = 0} =
      ((n - 1).choose k : ℝ) / (n.choose k : ℝ) := by
  have happ := tfMeasure_real_fst_coord_eq (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) (tfUniformPrior n k hk) i 0
  rw [tfSymmMeasure_def, tfIdentMeasure_def, happ]
  simp_rw [toReal_tfUniformPrior, Finset.sum_const, card_filter_tfAllocation_eq_zero i,
    nsmul_eq_mul, mul_one_div]

/-- Under `tfSymmMeasure` with `k ≤ n`, the unconditional probability that box `i` is empty equals
$(n - k) / n$. -/
theorem tfSymmMeasure_real_fst_coord_zero {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    (tfSymmMeasure n k hk a b ha hb).real {ω | ω.1.1 i = 0} = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
  rw [tfSymmMeasure_real_fst_coord_zero_choose hk a b ha hb i]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCk_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [div_eq_div_iff hCk_ne hn_ne]
  have hnat : (n - k) * n.choose k = n * (n - 1).choose k := by
    simpa [Nat.sub_add_cancel hn1] using sub_mul_choose_succ (n - 1) k (by omega)
  have hreal : ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Marginal signal probability $p(s) = p(s \mid \pi_*)$ in the symmetric Test and Find model. -/
noncomputable def tfSymmMarginalProb (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (s : TFSignal n) : ℝ :=
  tfMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b) (tfUniformPrior n k hk) s

theorem tfSymmMarginalProb_def (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (s : TFSignal n) :
    tfSymmMarginalProb n k hk a b s =
      tfMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfUniformPrior n k hk) s := by rfl

/-- Marginal signal probabilities `tfSymmMarginalProb` sum to `1` over `s : TFSignal n`. -/
@[simp]
theorem sum_tfSymmMarginalProb_eq_one (n k : ℕ) (hk : k ≤ n) (a b : ℝ) :
    ∑ s : TFSignal n, tfSymmMarginalProb n k hk a b s = 1 := by
  simp_rw [tfSymmMarginalProb_def]
  exact sum_tfMarginalProb_eq_one _ _ _

/-- `tfSymmMarginalProb` is nonnegative when `a, b ∈ [0, 1]`. -/
theorem tfSymmMarginalProb_nonneg (n k : ℕ) (hk : k ≤ n) {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (s : TFSignal n) : 0 ≤ tfSymmMarginalProb n k hk a b s := by
  rw [tfSymmMarginalProb_def]
  exact tfMarginalProb_nonneg (fun _ ↦ ha) (fun _ ↦ hb) (tfUniformPrior n k hk) s

/-- Real measure of `{ω | ω.2 = s}` under `tfSymmMeasure` equals `tfSymmMarginalProb`. -/
theorem tfSymmMeasure_real_snd_eq (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (s : TFSignal n) :
    (tfSymmMeasure n k hk a b ha hb).real {ω | ω.2 = s} = tfSymmMarginalProb n k hk a b s := by
  rw [tfSymmMeasure_def, tfIdentMeasure_real_snd_eq, tfSymmMarginalProb_def]

/-- Posterior allocation probability $\theta(\gamma \mid s) = \theta(\gamma \mid s, \pi_*)$ in the
symmetric Test and Find model. -/
noncomputable def tfSymmPosteriorProb (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (γ : TFAllocation n k)
    (s : TFSignal n) : ℝ :=
  tfPosteriorProb (Function.const (Fin n) a) (Function.const (Fin n) b) (tfUniformPrior n k hk) γ s

theorem tfSymmPosteriorProb_def (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (γ : TFAllocation n k)
    (s : TFSignal n) :
    tfSymmPosteriorProb n k hk a b γ s =
      tfPosteriorProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfUniformPrior n k hk) γ s := by rfl

/-- Conditional real probability of `{ω | ω.1 = γ}` given `{ω | ω.2 = s}` under `tfSymmMeasure`
equals `tfSymmPosteriorProb`. -/
theorem tfSymmMeasure_cond_snd_real_fst_eq (n k : ℕ) (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (γ : TFAllocation n k) (s : TFSignal n) :
    (tfSymmMeasure n k hk a b ha hb)[|{ω | ω.2 = s}].real {ω | ω.1 = γ} =
      tfSymmPosteriorProb n k hk a b γ s := by
  have happ := tfMeasure_cond_snd_real_fst_eq (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) (tfUniformPrior n k hk) γ s
  rw [tfSymmMeasure_def, tfIdentMeasure_def, happ, tfSymmPosteriorProb_def]

/-- Posterior empty-box probability $\alpha_i(s) = \alpha_i(s, \pi_*)$ in the symmetric Test and
Find model. -/
noncomputable def tfSymmEmptyBoxProb (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (i : Fin n)
    (s : TFSignal n) : ℝ :=
  tfEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b) (tfUniformPrior n k hk) i s

theorem tfSymmEmptyBoxProb_def (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (i : Fin n) (s : TFSignal n) :
    tfSymmEmptyBoxProb n k hk a b i s =
      tfEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfUniformPrior n k hk) i s := by rfl

/-- Expansion of `tfSymmEmptyBoxProb` as a sum of `tfSymmPosteriorProb` over allocations leaving
box `i` empty. -/
theorem tfSymmEmptyBoxProb_eq_sum (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (i : Fin n) (s : TFSignal n) :
    tfSymmEmptyBoxProb n k hk a b i s =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
        tfSymmPosteriorProb n k hk a b γ s := by
  rw [tfSymmEmptyBoxProb_def, tfEmptyBoxProb_def]
  rfl

/-- Conditional real probability of `{ω | ω.1.1 i = 0}` given `{ω | ω.2 = s}` under `tfSymmMeasure`
equals `tfSymmEmptyBoxProb`. -/
theorem tfSymmMeasure_cond_snd_real_empty (n k : ℕ) (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : TFSignal n) :
    (tfSymmMeasure n k hk a b ha hb)[|{ω | ω.2 = s}].real {ω | ω.1.1 i = 0} =
      tfSymmEmptyBoxProb n k hk a b i s := by
  have happ := tfMeasure_cond_snd_real_empty (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) (tfUniformPrior n k hk) i s
  rw [tfSymmMeasure_def, tfIdentMeasure_def, happ, tfSymmEmptyBoxProb_def]

/-- Conditional expected site reward $R_i(s) = c_i - (c_i + d_i) \alpha_i(s)$ in the symmetric Test
and Find model. -/
noncomputable def tfSymmSiteReward (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (c d : Fin n → ℝ) (i : Fin n)
    (s : TFSignal n) : ℝ :=
  tfSiteReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
    (tfUniformPrior n k hk) i s

theorem tfSymmSiteReward_def (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (c d : Fin n → ℝ) (i : Fin n)
    (s : TFSignal n) :
    tfSymmSiteReward n k hk a b c d i s =
      tfSiteReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) i s := by rfl

/-- Explicit affine formula $R_i(s) = c_i - (c_i + d_i) \alpha_i(s)$ for `tfSymmSiteReward`. -/
theorem tfSymmSiteReward_eq_sub (n k : ℕ) (hk : k ≤ n) (a b : ℝ) (c d : Fin n → ℝ) (i : Fin n)
    (s : TFSignal n) :
    tfSymmSiteReward n k hk a b c d i s =
      c i - (c i + d i) * tfSymmEmptyBoxProb n k hk a b i s := by
  rw [tfSymmSiteReward_def, tfSiteReward_def, tfSymmEmptyBoxProb_def]

/-! ### 2. Marginal Signal Law, Cell Posterior $\theta(t, x)$, Monotonicity, and Check-Sums -/

/-- Under the uniform prior $\pi_*$ (`k ≤ n`), the marginal probability of any signal `s` depends
only on its zero-count $x = M(s)$ and equals $g_{n,k}(M(s)) / \binom{n}{M(s)}$. -/
theorem tfSymmMarginalProb_eq_div_choose {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (s : TFSignal n) :
    tfSymmMarginalProb n k hk a b s =
      tfZeroConvPMF n k a b (tfZeroCount s) / (n.choose (tfZeroCount s) : ℝ) := by
  set x := tfZeroCount s
  have hxn : x ≤ n := tfZeroCount_le s
  have hCx : (n.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxn).ne'
  have hCk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [eq_div_iff hCx, tfSymmMarginalProb_def, tfMarginalProb_eq_sum_mul]
  simp_rw [toReal_tfUniformPrior]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (TFAllocation n k)))
    (t := Finset.Icc ((k + x) - n) (min x k))
    (g := fun γ : TFAllocation n k ↦ tfFalseZeroCount γ.1 s)
    (fun γ _ ↦ Finset.mem_Icc.mpr (tfFalseZeroCount_bounds γ s))
    (fun γ ↦ (1 / (n.choose k : ℝ)) *
      tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s)
  rw [← hfib, Finset.sum_mul]
  have hterm : ∀ t ∈ Finset.Icc ((k + x) - n) (min x k),
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ tfFalseZeroCount γ.1 s = t),
        1 / (n.choose k : ℝ) *
          tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s) *
        (n.choose x : ℝ) = tfJointZeroPMF n k a b t x := by
    intro t ht
    have htk : t ≤ k := (Finset.mem_Icc.mp ht).2.trans (Nat.min_le_right x k)
    have htx : t ≤ x := (Finset.mem_Icc.mp ht).2.trans (Nat.min_le_left x k)
    have hconst : ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ tfFalseZeroCount γ.1 s = t),
        1 / (n.choose k : ℝ) *
          tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
        ∑ _γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ tfFalseZeroCount γ.1 s = t),
          (1 / (n.choose k : ℝ)) * tfIdentCondProb n k a b t x :=
      Finset.sum_congr rfl fun γ hγ ↦ by
        have hcell : (γ, s) ∈ tfZeroCell n k t x :=
          mem_tfZeroCell.mpr ⟨(Finset.mem_filter.mp hγ).2, rfl⟩
        rw [tfCondSignalProb_eq_tfIdentCondProb hcell a b]
    rw [hconst, Finset.sum_const, card_filter_tfFalseZeroCount_of_tfZeroCount rfl htk,
      nsmul_eq_mul]
    have hcard : (n.choose x : ℝ) * ((x.choose t * (n - x).choose (k - t) : ℕ) : ℝ) =
        ((tfZeroCell n k t x).card : ℝ) := by
      rw [card_tfZeroCell_eq_choose_signal htk]
      push_cast
      ring
    calc
      ((x.choose t * (n - x).choose (k - t) : ℕ) : ℝ) *
          (1 / (n.choose k : ℝ) * tfIdentCondProb n k a b t x) * (n.choose x : ℝ)
          = (tfIdentCondProb n k a b t x *
              ((n.choose x : ℝ) * ((x.choose t * (n - x).choose (k - t) : ℕ) : ℝ))) /
              (n.choose k : ℝ) := by ring
      _ = (tfIdentCondProb n k a b t x * ((tfZeroCell n k t x).card : ℝ)) /
            (n.choose k : ℝ) := by rw [hcard]
      _ = ((n.choose k : ℝ) * tfJointZeroPMF n k a b t x) / (n.choose k : ℝ) := by
            rw [tfIdentCondProb_mul_card_tfZeroCell htx a b]
      _ = tfJointZeroPMF n k a b t x := mul_div_cancel_left₀ _ hCk
  rw [Finset.sum_congr rfl hterm, sum_Icc_tfJointZeroPMF_eq_tfZeroConvPMF hk a b x]

/-- Version of `tfSymmMarginalProb_eq_div_choose` with an explicit zero-count parameter
`hs : tfZeroCount s = x`. -/
theorem tfSymmMarginalProb_eq_div_choose_of_tfZeroCount {n k x : ℕ} (hk : k ≤ n) (a b : ℝ)
    {s : TFSignal n} (hs : tfZeroCount s = x) :
    tfSymmMarginalProb n k hk a b s = tfZeroConvPMF n k a b x / (n.choose x : ℝ) := by
  rw [← hs, tfSymmMarginalProb_eq_div_choose]

/-- `tfSymmMarginalProb n k hk a b s` is nonzero if and only if
`tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`. -/
theorem tfSymmMarginalProb_ne_zero_iff {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (s : TFSignal n) :
    tfSymmMarginalProb n k hk a b s ≠ 0 ↔ tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0 := by
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [tfSymmMarginalProb_eq_div_choose, div_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, hCx⟩⟩

/-- Conditional uniformity of signals given the total zero count: when `tfZeroCount s = x` and
`tfZeroConvPMF n k a b x ≠ 0`, the conditional probability of `S = s` given `N = x` under
`tfSymmMeasure` is $1 / \binom{n}{x}$. -/
theorem tfSymmMeasure_cond_zeroCount_real_snd {n k x : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) {s : TFSignal n} (hs : tfZeroCount s = x)
    (hg : tfZeroConvPMF n k a b x ≠ 0) :
    (tfSymmMeasure n k hk a b ha hb)[|{ω | tfRVZeroCount ω = x}].real {ω | ω.2 = s} =
      1 / (n.choose x : ℝ) := by
  have hCx : (n.choose x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hs ▸ tfZeroCount_le s)).ne'
  have hinter : ({ω : TFAllocation n k × TFSignal n | tfRVZeroCount ω = x} ∩ {ω | ω.2 = s}) =
      {ω | ω.2 = s} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, tfRVZeroCount_apply, and_iff_right_iff_imp]
    rintro rfl
    exact hs
  rw [cond_real_apply _ MeasurableSet.of_discrete, hinter, tfSymmMeasure_real_snd_eq,
    tfSymmMeasure_def, tfIdentMeasure_real_zeroCount ha hb (tfUniformPrior n k hk) x,
    tfSymmMarginalProb_eq_div_choose_of_tfZeroCount hk a b hs, div_eq_div_iff hg hCx,
    div_mul_cancel₀ _ hCx, one_mul]

/-- Specialization of `tfSymmMeasure_cond_zeroCount_real_snd` when $1 / 2 \le a, b < 1$. -/
theorem tfSymmMeasure_cond_zeroCount_real_snd_of_half_le {n k x : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) {s : TFSignal n}
    (hs : tfZeroCount s = x) :
    (tfSymmMeasure n k hk a b ⟨by linarith [ha.1], ha.2.le⟩
      ⟨by linarith [hb.1], hb.2.le⟩)[|{ω | tfRVZeroCount ω = x}].real {ω | ω.2 = s} =
      1 / (n.choose x : ℝ) :=
  tfSymmMeasure_cond_zeroCount_real_snd hk ⟨by linarith [ha.1], ha.2.le⟩
    ⟨by linarith [hb.1], hb.2.le⟩ hs
    (tfZeroConvPMF_pos_of_half_le hk (hs ▸ tfZeroCount_le s) ha hb).ne'

/-- Cell-constant symmetric posterior probability
$\theta(t, x) = \frac{\binom{n}{x} p(t, x)}{\binom{n}{k} g_{n,k}(x)}$ for outcomes
$(\gamma, s) \in G(t, x)$ under the uniform prior $\pi_*$. -/
noncomputable def tfSymmCellPosterior (n k : ℕ) (a b : ℝ) (t x : ℕ) : ℝ :=
  (n.choose x : ℝ) * tfIdentCondProb n k a b t x / ((n.choose k : ℝ) * tfZeroConvPMF n k a b x)

theorem tfSymmCellPosterior_def (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    tfSymmCellPosterior n k a b t x =
      (n.choose x : ℝ) * tfIdentCondProb n k a b t x /
        ((n.choose k : ℝ) * tfZeroConvPMF n k a b x) := by rfl

/-- `tfSymmCellPosterior` is nonnegative when `a, b ∈ [0, 1]`. -/
theorem tfSymmCellPosterior_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (t x : ℕ) : 0 ≤ tfSymmCellPosterior n k a b t x := by
  rw [tfSymmCellPosterior_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (tfIdentCondProb_nonneg n k ha hb t x))
    (mul_nonneg (Nat.cast_nonneg _) (tfZeroConvPMF_nonneg n k ha hb x))

/-- For every outcome `ω ∈ tfZeroCell n k t x` with `k ≤ n` and `tfZeroConvPMF n k a b x ≠ 0`,
the symmetric posterior probability `tfSymmPosteriorProb` equals `tfSymmCellPosterior n k a b t x`.
-/
theorem tfSymmPosteriorProb_eq_tfSymmCellPosterior {n k t x : ℕ} (hk : k ≤ n) {a b : ℝ}
    {ω : TFAllocation n k × TFSignal n} (hω : ω ∈ tfZeroCell n k t x)
    (hg : tfZeroConvPMF n k a b x ≠ 0) :
    tfSymmPosteriorProb n k hk a b ω.1 ω.2 = tfSymmCellPosterior n k a b t x := by
  have hsx : tfZeroCount ω.2 = x := (mem_tfZeroCell.mp hω).2
  have hCx : (n.choose x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hsx ▸ tfZeroCount_le ω.2)).ne'
  have hCk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [tfSymmPosteriorProb_def, tfPosteriorProb_eq_div, toReal_tfUniformPrior,
    tfCondSignalProb_eq_tfIdentCondProb hω a b, ← tfSymmMarginalProb_def,
    tfSymmMarginalProb_eq_div_choose_of_tfZeroCount hk a b hsx, tfSymmCellPosterior_def,
    div_eq_div_iff (div_ne_zero hg hCx) (mul_ne_zero hCk hg)]
  field_simp [hCk, hCx]

/-- Specialization of `tfSymmPosteriorProb_eq_tfSymmCellPosterior` when $1 / 2 \le a, b < 1$. -/
theorem tfSymmPosteriorProb_eq_tfSymmCellPosterior_of_half_le {n k t x : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) {ω : TFAllocation n k × TFSignal n}
    (hω : ω ∈ tfZeroCell n k t x) :
    tfSymmPosteriorProb n k hk a b ω.1 ω.2 = tfSymmCellPosterior n k a b t x :=
  tfSymmPosteriorProb_eq_tfSymmCellPosterior hk hω
    (tfZeroConvPMF_pos_of_half_le hk ((mem_tfZeroCell.mp hω).2 ▸ tfZeroCount_le ω.2) ha hb).ne'

/-- Product identity $\theta(t, x) |G(t, x)| = \binom{n}{x} s(t, x) / g_{n,k}(x)$ when `k ≤ n` and
`t ≤ x`. -/
theorem tfSymmCellPosterior_mul_card_tfZeroCell {n k t x : ℕ} (hk : k ≤ n) (htx : t ≤ x)
    (a b : ℝ) :
    tfSymmCellPosterior n k a b t x * ((tfZeroCell n k t x).card : ℝ) =
      (n.choose x : ℝ) * tfJointZeroPMF n k a b t x / tfZeroConvPMF n k a b x := by
  have hCk : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [tfSymmCellPosterior_def, div_mul_eq_mul_div, mul_assoc,
    tfIdentCondProb_mul_card_tfZeroCell htx a b, mul_left_comm (n.choose x : ℝ),
    mul_div_mul_left _ _ hCk]

/-- Alternative representation
$\theta(t, x) = \frac{\binom{n}{x} s(t, x)}{|G(t, x)| g_{n,k}(x)}$ on the feasible false-zero
interval `(k + x) - n ≤ t ≤ min x k` when `tfZeroConvPMF n k a b x ≠ 0`. -/
theorem tfSymmCellPosterior_eq_jointZeroPMF_div {n k t x : ℕ} {a b : ℝ}
    (ht : (k + x) - n ≤ t ∧ t ≤ min x k) (hg : tfZeroConvPMF n k a b x ≠ 0) :
    tfSymmCellPosterior n k a b t x =
      (n.choose x : ℝ) * tfJointZeroPMF n k a b t x /
        (((tfZeroCell n k t x).card : ℝ) * tfZeroConvPMF n k a b x) := by
  have hk : k ≤ n := by omega
  have htx : t ≤ x := ht.2.trans (Nat.min_le_left x k)
  have hcard : ((tfZeroCell n k t x).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_tfZeroCell_pos ht).ne'
  rw [eq_div_iff (mul_ne_zero hcard hg), ← mul_assoc,
    tfSymmCellPosterior_mul_card_tfZeroCell hk htx a b, div_mul_cancel₀ _ hg]

/-- Specialization of `tfSymmCellPosterior_eq_jointZeroPMF_div` when `x ≤ n` and
$1 / 2 \le a, b < 1$. -/
theorem tfSymmCellPosterior_eq_jointZeroPMF_div_of_half_le {n k t x : ℕ} {a b : ℝ} (hx : x ≤ n)
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (ht : (k + x) - n ≤ t ∧ t ≤ min x k) :
    tfSymmCellPosterior n k a b t x =
      (n.choose x : ℝ) * tfJointZeroPMF n k a b t x /
        (((tfZeroCell n k t x).card : ℝ) * tfZeroConvPMF n k a b x) :=
  tfSymmCellPosterior_eq_jointZeroPMF_div ht
    (tfZeroConvPMF_pos_of_half_le (by omega) hx ha hb).ne'

/-- For fixed `x`, `t ↦ tfSymmCellPosterior n k a b t x` is antitone on the feasible false-zero
interval `Set.Icc ((k + x) - n) (min x k)` whenever $1 / 2 \le a \le 1$ and $1 / 2 \le b \le 1$. -/
theorem antitoneOn_tfSymmCellPosterior (n k x : ℕ) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 1)
    (hb : 1 / 2 ≤ b ∧ b ≤ 1) :
    AntitoneOn (fun t ↦ tfSymmCellPosterior n k a b t x) (Set.Icc ((k + x) - n) (min x k)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [tfSymmCellPosterior_def, tfSymmCellPosterior_def]
  have hden : 0 ≤ (n.choose k : ℝ) * tfZeroConvPMF n k a b x :=
    mul_nonneg (Nat.cast_nonneg _)
      (tfZeroConvPMF_nonneg n k ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ x)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (antitoneOn_tfIdentCondProb n k x ha hb ht₁ ht₂ hle)
      (Nat.cast_nonneg _)) hden

/-- For fixed `x ≤ n` and `k ≤ n`, `t ↦ tfSymmCellPosterior n k a b t x` is strictly antitone on
`Set.Icc ((k + x) - n) (min x k)` whenever $1 / 2 \le a, b < 1$ and `a ≠ 1 / 2 ∨ b ≠ 1 / 2`. -/
theorem strictAntiOn_tfSymmCellPosterior {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2) :
    StrictAntiOn (fun t ↦ tfSymmCellPosterior n k a b t x) (Set.Icc ((k + x) - n) (min x k)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [tfSymmCellPosterior_def, tfSymmCellPosterior_def]
  have hCx : 0 < (n.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hx)
  have hden : 0 < (n.choose k : ℝ) * tfZeroConvPMF n k a b x :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (tfZeroConvPMF_pos_of_half_le hk hx ha hb)
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (strictAntiOn_tfIdentCondProb n k x ha hb hne ht₁ ht₂ hlt) hCx) hden

/-- First symmetric check-sum: $\sum_{x, t} p(t, x) |G(t, x)| = \binom{n}{k}$ for `k ≤ n`. -/
theorem sum_tfIdentCondProb_mul_card_tfZeroCell {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
      tfIdentCondProb n k a b t x * ((tfZeroCell n k t x).card : ℝ) = (n.choose k : ℝ) := by
  have hinner : ∀ x ∈ Finset.range (n + 1),
      (∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
        tfIdentCondProb n k a b t x * ((tfZeroCell n k t x).card : ℝ)) =
        (n.choose k : ℝ) * tfZeroConvPMF n k a b x := fun x _ ↦ by
    rw [← sum_Icc_tfJointZeroPMF_eq_tfZeroConvPMF hk a b x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦
      tfIdentCondProb_mul_card_tfZeroCell ((Finset.mem_Icc.mp ht).2.trans (Nat.min_le_left x k)) a b
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_tfZeroConvPMF_eq_one hk a b, mul_one]

/-- Second symmetric check-sum: $\sum_{x, t} \theta(t, x) |G(t, x)| = 2^n$ when `k ≤ n` and
`tfZeroConvPMF n k a b x ≠ 0` for all `x ≤ n`. -/
theorem sum_tfSymmCellPosterior_mul_card_tfZeroCell {n k : ℕ} {a b : ℝ} (hk : k ≤ n)
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) :
    ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
      tfSymmCellPosterior n k a b t x * ((tfZeroCell n k t x).card : ℝ) = (2 : ℝ) ^ n := by
  have hinner : ∀ x ∈ Finset.range (n + 1),
      (∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
        tfSymmCellPosterior n k a b t x * ((tfZeroCell n k t x).card : ℝ)) =
        (n.choose x : ℝ) := fun x hx ↦ by
    have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hcongr : ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
        tfSymmCellPosterior n k a b t x * ((tfZeroCell n k t x).card : ℝ) =
        ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
          (n.choose x : ℝ) * tfJointZeroPMF n k a b t x / tfZeroConvPMF n k a b x :=
      Finset.sum_congr rfl fun t ht ↦
        tfSymmCellPosterior_mul_card_tfZeroCell hk
          ((Finset.mem_Icc.mp ht).2.trans (Nat.min_le_left x k)) a b
    rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum,
      sum_Icc_tfJointZeroPMF_eq_tfZeroConvPMF hk a b x, mul_div_cancel_right₀ _ (hg x hxn)]
  rw [Finset.sum_congr rfl hinner, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Specialization of `sum_tfSymmCellPosterior_mul_card_tfZeroCell` when $1 / 2 \le a, b < 1$. -/
theorem sum_tfSymmCellPosterior_mul_card_tfZeroCell_of_half_le {n k : ℕ} {a b : ℝ} (hk : k ≤ n)
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) :
    ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
      tfSymmCellPosterior n k a b t x * ((tfZeroCell n k t x).card : ℝ) = (2 : ℝ) ^ n :=
  sum_tfSymmCellPosterior_mul_card_tfZeroCell hk
    (fun _ hxn ↦ (tfZeroConvPMF_pos_of_half_le hk hxn ha hb).ne')

/-- Partition cardinality identity: the cell sizes `|G(t, x)|` sum to
`Fintype.card (TFAllocation n k × TFSignal n)`. -/
theorem sum_card_tfZeroCell_eq_card (n k : ℕ) :
    ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
      (tfZeroCell n k t x).card = Fintype.card (TFAllocation n k × TFSignal n) := by
  symm
  simpa using sum_univ_eq_sum_tfZeroCell n k (fun _ ↦ (1 : ℕ))

/-- Third symmetric check-sum: $\sum_{x, t} |G(t, x)| = \binom{n}{k} 2^n$. -/
theorem sum_card_tfZeroCell (n k : ℕ) :
    ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
      (tfZeroCell n k t x).card = n.choose k * 2 ^ n := by
  rw [sum_card_tfZeroCell_eq_card, Fintype.card_prod, card_tfAllocation, card_tfSignal]

/-! ### 3. Posterior Empty-Box Formulas $\alpha^\pm(x, k)$ and Sufficiency of $(S_i, N)$ -/

/-- Posterior empty-box probability formula
$\alpha^-(x, k) = b \frac{n - k}{x} \frac{g_{n-1,k}(x - 1)}{g_{n,k}(x)}$ at a zero-signal site
($s_i = 0$) when $x = M(s)$ total zeros are observed. -/
noncomputable def tfAlphaMinus (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  b * (((n - k : ℕ) : ℝ) / (x : ℝ)) *
    (tfZeroConvPMF (n - 1) k a b (x - 1) / tfZeroConvPMF n k a b x)

theorem tfAlphaMinus_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    tfAlphaMinus n k a b x =
      b * (((n - k : ℕ) : ℝ) / (x : ℝ)) *
        (tfZeroConvPMF (n - 1) k a b (x - 1) / tfZeroConvPMF n k a b x) := by rfl

/-- When all boxes are occupied (`k = n`), `tfAlphaMinus n n a b x = 0`. -/
@[simp, grind =]
theorem tfAlphaMinus_self (n : ℕ) (a b : ℝ) (x : ℕ) : tfAlphaMinus n n a b x = 0 := by
  simp [tfAlphaMinus_def]

/-- `tfAlphaMinus` is nonnegative when `a, b ∈ [0, 1]`. -/
theorem tfAlphaMinus_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (x : ℕ) : 0 ≤ tfAlphaMinus n k a b x := by
  rw [tfAlphaMinus_def]
  exact mul_nonneg (mul_nonneg hb.1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (div_nonneg (tfZeroConvPMF_nonneg _ k ha hb _) (tfZeroConvPMF_nonneg n k ha hb x))

/-- Posterior empty-box probability formula
$\alpha^+(x, k) = (1 - b) \frac{n - k}{n - x} \frac{g_{n-1,k}(x)}{g_{n,k}(x)}$ at a one-signal site
($s_i = 1$) when $x = M(s)$ total zeros are observed. -/
noncomputable def tfAlphaPlus (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  (1 - b) * (((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ)) *
    (tfZeroConvPMF (n - 1) k a b x / tfZeroConvPMF n k a b x)

theorem tfAlphaPlus_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    tfAlphaPlus n k a b x =
      (1 - b) * (((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ)) *
        (tfZeroConvPMF (n - 1) k a b x / tfZeroConvPMF n k a b x) := by rfl

/-- When all boxes are occupied (`k = n`), `tfAlphaPlus n n a b x = 0`. -/
@[simp, grind =]
theorem tfAlphaPlus_self (n : ℕ) (a b : ℝ) (x : ℕ) : tfAlphaPlus n n a b x = 0 := by
  simp [tfAlphaPlus_def]

/-- `tfAlphaPlus` is nonnegative when `a, b ∈ [0, 1]`. -/
theorem tfAlphaPlus_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (x : ℕ) : 0 ≤ tfAlphaPlus n k a b x := by
  rw [tfAlphaPlus_def]
  exact mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hb.2) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (div_nonneg (tfZeroConvPMF_nonneg _ k ha hb x) (tfZeroConvPMF_nonneg n k ha hb x))

private lemma sum_filter_empty_succ {m k : ℕ} (hk : k ≤ m) (a b : ℝ) (i : Fin (m + 1))
    (s : TFSignal (m + 1)) :
    (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation (m + 1) k ↦ γ.1 i = 0),
      (tfUniformPrior (m + 1) k (Nat.le_succ_of_le hk) γ).toReal *
        tfCondSignalProb (Function.const (Fin (m + 1)) a)
          (Function.const (Fin (m + 1)) b) γ.1 s) =
      (((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        tfSiteProb (Function.const (Fin (m + 1)) a) (Function.const (Fin (m + 1)) b) i 0 (s i) *
        tfSymmMarginalProb m k hk a b (fun j ↦ s (i.succAbove j)) := by
  let s' : TFSignal m := fun j ↦ s (i.succAbove j)
  have hext : ∀ γ' : TFAllocation m k,
      ∑ j : Fin (m + 1), ((i.insertNth (α := fun _ ↦ Fin 2) 0 γ'.1 j) : ℕ) = k := fun γ' ↦ by
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.val_zero, zero_add]
    simp_rw [Fin.insertNth_apply_succAbove]
    exact γ'.2
  have hbij : ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation (m + 1) k ↦ γ.1 i = 0),
      (tfUniformPrior (m + 1) k (Nat.le_succ_of_le hk) γ).toReal *
        tfCondSignalProb (Function.const (Fin (m + 1)) a)
          (Function.const (Fin (m + 1)) b) γ.1 s =
      ∑ γ' : TFAllocation m k,
        (1 / ((m + 1).choose k : ℝ)) *
          (tfSiteProb (Function.const (Fin (m + 1)) a) (Function.const (Fin (m + 1)) b) i 0 (s i) *
            tfCondSignalProb (Function.const (Fin m) a) (Function.const (Fin m) b) γ'.1 s') := by
    symm
    refine Finset.sum_bij (fun γ' _ ↦ ⟨i.insertNth (α := fun _ ↦ Fin 2) 0 γ'.1, hext γ'⟩)
      (fun γ' _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.insertNth_apply_same (α := fun _ ↦ Fin 2) i 0 γ'.1⟩)
      (fun γ₁' _ γ₂' _ heq ↦ Subtype.ext <| funext fun j ↦ by
        have hj := congrFun (congrArg Subtype.val heq) (i.succAbove j)
        simpa [Fin.insertNth_apply_succAbove] using hj)
      (fun γ hγ ↦ ?_) (fun γ' _ ↦ ?_)
    · have h0 : γ.1 i = 0 := (Finset.mem_filter.mp hγ).2
      have hsum : ∑ j : Fin m, (γ.1 (i.succAbove j) : ℕ) = k := by
        have htot := γ.2
        rw [Fin.sum_univ_succAbove _ i, h0, Fin.val_zero, zero_add] at htot
        exact htot
      refine ⟨⟨fun j ↦ γ.1 (i.succAbove j), hsum⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      exact funext (i.succAboveCases (by simp [h0]) (fun j ↦ by simp))
    · dsimp only
      rw [toReal_tfUniformPrior, tfCondSignalProb_def, tfCondSignalProb_def,
        Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
      congr 2
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.insertNth_apply_succAbove]
      rcases fin_two_eq_zero_or_one (γ'.1 j) with hγ | hγ <;>
        rcases fin_two_eq_zero_or_one (s' j) with hs | hs <;>
        simp [s', hγ, hs]
  rw [hbij, ← Finset.mul_sum, ← Finset.mul_sum, tfSymmMarginalProb_def, tfMarginalProb_eq_sum_mul]
  simp_rw [toReal_tfUniformPrior, ← Finset.mul_sum]
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hCk_ne : ((m + 1).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_succ_of_le hk)).ne'
  have hCk'_ne : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hratio : (m.choose k : ℝ) / ((m + 1).choose k : ℝ) =
      ((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [div_eq_div_iff hCk_ne hm1_ne]
    have hreal : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
        ((m + 1 - k : ℕ) : ℝ) * ((m + 1).choose k : ℝ) := by
      exact_mod_cast (sub_mul_choose_succ m k (Nat.le_succ_of_le hk)).symm
    linarith
  calc
    1 / ((m + 1).choose k : ℝ) *
        (tfSiteProb (Function.const (Fin (m + 1)) a) (Function.const (Fin (m + 1)) b) i 0 (s i) *
          ∑ x : TFAllocation m k,
            tfCondSignalProb (Function.const (Fin m) a) (Function.const (Fin m) b) x.1 s')
        = ((m.choose k : ℝ) / ((m + 1).choose k : ℝ)) *
            tfSiteProb (Function.const (Fin (m + 1)) a) (Function.const (Fin (m + 1)) b) i 0 (s i) *
            (1 / (m.choose k : ℝ) *
              ∑ x : TFAllocation m k,
                tfCondSignalProb (Function.const (Fin m) a) (Function.const (Fin m) b) x.1 s') := by
          field_simp [hCk_ne, hCk'_ne]
    _ = _ := by rw [hratio]

/-- Division-free numerator identity for empty-box joint probabilities at a zero-signal coordinate
(`s i = 0`) under the uniform prior $\pi_*$. -/
theorem sum_filter_empty_tfUniformPrior_mul_eq_of_eq_zero {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    {i : Fin n} {s : TFSignal n} (hs : s i = 0) :
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
      (tfUniformPrior n k hk γ).toReal *
        tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      b * (((n - k : ℕ) : ℝ) / (tfZeroCount s : ℝ)) *
        tfZeroConvPMF (n - 1) k a b (tfZeroCount s - 1) /
        (n.choose (tfZeroCount s) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
  rcases eq_or_lt_of_le hk with rfl | hklt
  · have hempty : Finset.univ.filter (fun γ : TFAllocation (m + 1) (m + 1) ↦ γ.1 i = 0) = ∅ := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h0
      have hcard := card_filter_eq_zero_tfAllocation γ
      rw [Nat.sub_self] at hcard
      exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩) hcard
    simp [hempty]
  · have hkm : k ≤ m := Nat.lt_succ_iff.mp hklt
    let s' : TFSignal m := fun j ↦ s (i.succAbove j)
    have hzero : tfZeroCount s = tfZeroCount s' + 1 := by
      rw [tfZeroCount_def, Fin.sum_univ_succAbove _ i, hs, Fin.val_zero, Nat.sub_zero,
        tfZeroCount_def, add_comm]
    have hxpos : 1 ≤ tfZeroCount s := pos_tfZeroCount_of_eq_zero hs
    have hxn : tfZeroCount s ≤ m + 1 := tfZeroCount_le s
    rw [sum_filter_empty_succ hkm a b i s, hs, tfSiteProb_zero_zero, Function.const_apply,
      tfSymmMarginalProb_eq_div_choose hkm a b s', Nat.add_sub_cancel]
    have hzs' : tfZeroCount s' = tfZeroCount s - 1 := by omega
    rw [hzs']
    set x := tfZeroCount s
    have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hCx_ne : ((m + 1).choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxn).ne'
    have hCx'_ne : (m.choose (x - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hchoose : ((m + 1 : ℕ) : ℝ) * (m.choose (x - 1) : ℝ) =
        ((m + 1).choose x : ℝ) * (x : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq m (x - 1)
      rw [show x - 1 + 1 = x by omega] at hnat
      exact_mod_cast hnat
    field_simp [hm1_ne, hCx_ne, hCx'_ne, hx_ne]
    linear_combination b * ((m + 1 - k : ℕ) : ℝ) * tfZeroConvPMF m k a b (x - 1) * hchoose.symm

/-- Division-free numerator identity for empty-box joint probabilities at a one-signal coordinate
(`s i = 1`) under the uniform prior $\pi_*$. -/
theorem sum_filter_empty_tfUniformPrior_mul_eq_of_eq_one {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    {i : Fin n} {s : TFSignal n} (hs : s i = 1) :
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
      (tfUniformPrior n k hk γ).toReal *
        tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      (1 - b) * (((n - k : ℕ) : ℝ) / ((n - tfZeroCount s : ℕ) : ℝ)) *
        tfZeroConvPMF (n - 1) k a b (tfZeroCount s) /
        (n.choose (tfZeroCount s) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
  rcases eq_or_lt_of_le hk with rfl | hklt
  · have hempty : Finset.univ.filter (fun γ : TFAllocation (m + 1) (m + 1) ↦ γ.1 i = 0) = ∅ := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h0
      have hcard := card_filter_eq_zero_tfAllocation γ
      rw [Nat.sub_self] at hcard
      exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩) hcard
    simp [hempty]
  · have hkm : k ≤ m := Nat.lt_succ_iff.mp hklt
    let s' : TFSignal m := fun j ↦ s (i.succAbove j)
    have hzero : tfZeroCount s = tfZeroCount s' := by
      rw [tfZeroCount_def, Fin.sum_univ_succAbove _ i, hs]
      simp [tfZeroCount_def, s']
    have hxlt : tfZeroCount s < m + 1 := tfZeroCount_lt_of_eq_one hs
    rw [sum_filter_empty_succ hkm a b i s, hs, tfSiteProb_zero_one, Function.const_apply,
      tfSymmMarginalProb_eq_div_choose hkm a b s', Nat.add_sub_cancel, ← hzero]
    set x := tfZeroCount s
    have hnx_ne : ((m + 1 - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hCx_ne : ((m + 1).choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxlt.le).ne'
    have hCx'_ne : (m.choose x : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hxlt)).ne'
    have hchoose : ((m + 1 : ℕ) : ℝ) * (m.choose x : ℝ) =
        ((m + 1 - x : ℕ) : ℝ) * ((m + 1).choose x : ℝ) := by
      exact_mod_cast (sub_mul_choose_succ m x hxlt.le).symm
    field_simp [hm1_ne, hCx_ne, hCx'_ne, hnx_ne]
    linear_combination (1 - b) * ((m + 1 - k : ℕ) : ℝ) * tfZeroConvPMF m k a b x * hchoose.symm

/-- Numerator identity in terms of `tfAlphaMinus` when `s i = 0` and
`tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`. -/
theorem sum_filter_empty_tfUniformPrior_mul_eq_tfAlphaMinus {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    {i : Fin n} {s : TFSignal n} (hs : s i = 0)
    (hg : tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0) :
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
      (tfUniformPrior n k hk γ).toReal *
        tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      tfAlphaMinus n k a b (tfZeroCount s) *
        (tfZeroConvPMF n k a b (tfZeroCount s) / (n.choose (tfZeroCount s) : ℝ)) := by
  rw [sum_filter_empty_tfUniformPrior_mul_eq_of_eq_zero hk a b hs, tfAlphaMinus_def]
  field_simp [hg]

/-- Numerator identity in terms of `tfAlphaPlus` when `s i = 1` and
`tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`. -/
theorem sum_filter_empty_tfUniformPrior_mul_eq_tfAlphaPlus {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    {i : Fin n} {s : TFSignal n} (hs : s i = 1)
    (hg : tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0) :
    ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
      (tfUniformPrior n k hk γ).toReal *
        tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      tfAlphaPlus n k a b (tfZeroCount s) *
        (tfZeroConvPMF n k a b (tfZeroCount s) / (n.choose (tfZeroCount s) : ℝ)) := by
  rw [sum_filter_empty_tfUniformPrior_mul_eq_of_eq_one hk a b hs, tfAlphaPlus_def]
  field_simp [hg]

/-- At any zero-signal box (`s i = 0`) with `k ≤ n` and `tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`,
`1 ≤ tfZeroCount s ≤ n` and `tfSymmEmptyBoxProb` equals `tfAlphaMinus n k a b (tfZeroCount s)`. -/
theorem tfSymmEmptyBoxProb_eq_tfAlphaMinus {n k : ℕ} (hk : k ≤ n) {a b : ℝ} {i : Fin n}
    {s : TFSignal n} (hs : s i = 0) (hg : tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0) :
    (1 ≤ tfZeroCount s ∧ tfZeroCount s ≤ n) ∧
      tfSymmEmptyBoxProb n k hk a b i s = tfAlphaMinus n k a b (tfZeroCount s) := by
  refine ⟨⟨pos_tfZeroCount_of_eq_zero hs, tfZeroCount_le s⟩, ?_⟩
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [tfSymmEmptyBoxProb_def, tfEmptyBoxProb_eq_div, ← tfMarginalProb_eq_sum_mul,
    ← tfSymmMarginalProb_def, tfSymmMarginalProb_eq_div_choose hk a b s,
    sum_filter_empty_tfUniformPrior_mul_eq_tfAlphaMinus hk hs hg,
    mul_div_cancel_right₀ _ (div_ne_zero hg hCx)]

/-- Specialization of `tfSymmEmptyBoxProb_eq_tfAlphaMinus` when $1 / 2 \le a, b < 1$. -/
theorem tfSymmEmptyBoxProb_eq_tfAlphaMinus_of_half_le {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) {i : Fin n} {s : TFSignal n}
    (hs : s i = 0) :
    (1 ≤ tfZeroCount s ∧ tfZeroCount s ≤ n) ∧
      tfSymmEmptyBoxProb n k hk a b i s = tfAlphaMinus n k a b (tfZeroCount s) :=
  tfSymmEmptyBoxProb_eq_tfAlphaMinus hk hs
    (tfZeroConvPMF_pos_of_half_le hk (tfZeroCount_le s) ha hb).ne'

/-- At any one-signal box (`s i = 1`) with `k ≤ n` and `tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`,
`tfZeroCount s ≤ n - 1` and `tfSymmEmptyBoxProb` equals `tfAlphaPlus n k a b (tfZeroCount s)`. -/
theorem tfSymmEmptyBoxProb_eq_tfAlphaPlus {n k : ℕ} (hk : k ≤ n) {a b : ℝ} {i : Fin n}
    {s : TFSignal n} (hs : s i = 1) (hg : tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0) :
    tfZeroCount s ≤ n - 1 ∧
      tfSymmEmptyBoxProb n k hk a b i s = tfAlphaPlus n k a b (tfZeroCount s) := by
  refine ⟨tfZeroCount_le_pred_of_eq_one hs, ?_⟩
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [tfSymmEmptyBoxProb_def, tfEmptyBoxProb_eq_div, ← tfMarginalProb_eq_sum_mul,
    ← tfSymmMarginalProb_def, tfSymmMarginalProb_eq_div_choose hk a b s,
    sum_filter_empty_tfUniformPrior_mul_eq_tfAlphaPlus hk hs hg,
    mul_div_cancel_right₀ _ (div_ne_zero hg hCx)]

/-- Specialization of `tfSymmEmptyBoxProb_eq_tfAlphaPlus` when $1 / 2 \le a, b < 1$. -/
theorem tfSymmEmptyBoxProb_eq_tfAlphaPlus_of_half_le {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) {i : Fin n} {s : TFSignal n}
    (hs : s i = 1) :
    tfZeroCount s ≤ n - 1 ∧
      tfSymmEmptyBoxProb n k hk a b i s = tfAlphaPlus n k a b (tfZeroCount s) :=
  tfSymmEmptyBoxProb_eq_tfAlphaPlus hk hs
    (tfZeroConvPMF_pos_of_half_le hk (tfZeroCount_le s) ha hb).ne'

/-- Weighted empty-box conservation identity
$x \alpha^-(x, k) + (n - x) \alpha^+(x, k) = n - k$ for `k ≤ n`, `x ≤ n`, and
`tfZeroConvPMF n k a b x ≠ 0`. -/
theorem mul_tfAlphaMinus_add_mul_tfAlphaPlus {n k x : ℕ} {a b : ℝ} (hk : k ≤ n) (hx : x ≤ n)
    (hg : tfZeroConvPMF n k a b x ≠ 0) :
    (x : ℝ) * tfAlphaMinus n k a b x + ((n - x : ℕ) : ℝ) * tfAlphaPlus n k a b x =
      (n : ℝ) - (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hklt
  · simp
  · rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero, tfAlphaPlus_def,
        tfZeroConvPMF_zero_step hklt a b]
      have hstep : (1 - b) * tfZeroConvPMF (n - 1) k a b 0 ≠ 0 := by
        rwa [← tfZeroConvPMF_zero_step hklt a b]
      calc
        (n : ℝ) * ((1 - b) * (((n - k : ℕ) : ℝ) / (n : ℝ)) *
            (tfZeroConvPMF (n - 1) k a b 0 / ((1 - b) * tfZeroConvPMF (n - 1) k a b 0)))
            = ((n - k : ℕ) : ℝ) *
                (((1 - b) * tfZeroConvPMF (n - 1) k a b 0) /
                  ((1 - b) * tfZeroConvPMF (n - 1) k a b 0)) := by
              field_simp [hn_ne]
        _ = ((n - k : ℕ) : ℝ) := by rw [div_self hstep, mul_one]
        _ = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    · rcases eq_or_lt_of_le hx with rfl | hxlt
      · have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxpos.ne'
        have hzero : tfZeroConvPMF (x - 1) k a b x = 0 :=
          tfZeroConvPMF_eq_zero_of_lt (by omega) (by omega) a b
        have hstep : tfZeroConvPMF x k a b x = b * tfZeroConvPMF (x - 1) k a b (x - 1) := by
          rw [tfZeroConvPMF_succ_step hklt hxpos a b, hzero, mul_zero, add_zero]
        rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, tfAlphaMinus_def]
        calc
          (x : ℝ) * (b * (((x - k : ℕ) : ℝ) / (x : ℝ)) *
              (tfZeroConvPMF (x - 1) k a b (x - 1) / tfZeroConvPMF x k a b x))
              = ((x - k : ℕ) : ℝ) *
                  ((b * tfZeroConvPMF (x - 1) k a b (x - 1)) / tfZeroConvPMF x k a b x) := by
                field_simp [hx_ne]
          _ = ((x - k : ℕ) : ℝ) := by rw [← hstep, div_self hg, mul_one]
          _ = (x : ℝ) - (k : ℝ) := Nat.cast_sub hk
      · have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxpos.ne'
        have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hstep := tfZeroConvPMF_succ_step hklt hxpos a b
        rw [tfAlphaMinus_def, tfAlphaPlus_def]
        calc
          (x : ℝ) * (b * (((n - k : ℕ) : ℝ) / (x : ℝ)) *
              (tfZeroConvPMF (n - 1) k a b (x - 1) / tfZeroConvPMF n k a b x)) +
            ((n - x : ℕ) : ℝ) * ((1 - b) * (((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ)) *
              (tfZeroConvPMF (n - 1) k a b x / tfZeroConvPMF n k a b x))
              = ((n - k : ℕ) : ℝ) *
                  ((b * tfZeroConvPMF (n - 1) k a b (x - 1) +
                    (1 - b) * tfZeroConvPMF (n - 1) k a b x) / tfZeroConvPMF n k a b x) := by
                field_simp [hx_ne, hnx_ne]
          _ = ((n - k : ℕ) : ℝ) := by rw [← hstep, div_self hg, mul_one]
          _ = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk

/-- Specialization of `mul_tfAlphaMinus_add_mul_tfAlphaPlus` when $1 / 2 \le a, b < 1$. -/
theorem mul_tfAlphaMinus_add_mul_tfAlphaPlus_of_half_le {n k x : ℕ} {a b : ℝ} (hk : k ≤ n)
    (hx : x ≤ n) (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) :
    (x : ℝ) * tfAlphaMinus n k a b x + ((n - x : ℕ) : ℝ) * tfAlphaPlus n k a b x =
      (n : ℝ) - (k : ℝ) :=
  mul_tfAlphaMinus_add_mul_tfAlphaPlus hk hx (tfZeroConvPMF_pos_of_half_le hk hx ha hb).ne'

/-- Sufficiency of `(S_i, N)` for box `i` occupancy in the symmetric model: under
`tfSymmMeasure`, conditioning on the full signal `S = s` gives the exact same posterior empty-box
probability `P(T_i = 0 | ...)` as conditioning only on `(S_i = s_i, N = M(s))`. -/
theorem tfSymmMeasure_cond_snd_eq_cond_coord_and_zeroCount {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : TFSignal n) :
    (tfSymmMeasure n k hk a b ha hb)[|{ω | ω.2 = s}].real {ω | ω.1.1 i = 0} =
      (tfSymmMeasure n k hk a b ha hb)[|{ω |
        ω.2 i = s i ∧ tfRVZeroCount ω = tfZeroCount s}].real {ω | ω.1.1 i = 0} := by
  let μ := tfSymmMeasure n k hk a b ha hb
  let Seq : Finset (TFSignal n) :=
    Finset.univ.filter (fun s' : TFSignal n ↦ s' i = s i ∧ tfZeroCount s' = tfZeroCount s)
  have hs_mem : s ∈ Seq := Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl, rfl⟩
  have hcard_ne : (Seq.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hs_mem)
  have hpair_sum : ∀ s' : TFSignal n,
      μ.real ({ω | ω.2 = s'} ∩ {ω | ω.1.1 i = 0}) =
        ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
          (tfUniformPrior n k hk γ).toReal *
            tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s' := by
    intro s'
    have hunion : ({ω : TFAllocation n k × TFSignal n | ω.2 = s'} ∩ {ω | ω.1.1 i = 0}) =
        ⋃ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0), {(γ, s')} := by
      ext ⟨γ, s''⟩
      simp [and_comm]
    have hdisj : (Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0) :
        Set (TFAllocation n k)).PairwiseDisjoint
        (fun γ ↦ ({(γ, s')} : Set (TFAllocation n k × TFSignal n))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).1
    rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [show μ.real {(γ, s')} =
        (tfIdentMeasure a b ha hb (tfUniformPrior n k hk)).real {(γ, s')} from rfl,
      tfIdentMeasure_real_singleton, tfJointProb_def]
  have hnum_eq : ∀ s' ∈ Seq,
      μ.real ({ω | ω.2 = s'} ∩ {ω | ω.1.1 i = 0}) =
        μ.real ({ω | ω.2 = s} ∩ {ω | ω.1.1 i = 0}) := by
    intro s' hs'
    rcases (Finset.mem_filter.mp hs').2 with ⟨hsi, hzx⟩
    rw [hpair_sum s', hpair_sum s]
    rcases fin_two_eq_zero_or_one (s i) with h0 | h1
    · rw [sum_filter_empty_tfUniformPrior_mul_eq_of_eq_zero hk a b (hsi.trans h0),
        sum_filter_empty_tfUniformPrior_mul_eq_of_eq_zero hk a b h0, hzx]
    · rw [sum_filter_empty_tfUniformPrior_mul_eq_of_eq_one hk a b (hsi.trans h1),
        sum_filter_empty_tfUniformPrior_mul_eq_of_eq_one hk a b h1, hzx]
  have hden_eq : ∀ s' ∈ Seq, μ.real {ω | ω.2 = s'} = μ.real {ω | ω.2 = s} := by
    intro s' hs'
    rcases (Finset.mem_filter.mp hs').2 with ⟨_, hzx⟩
    change (tfSymmMeasure n k hk a b ha hb).real {ω | ω.2 = s'} =
      (tfSymmMeasure n k hk a b ha hb).real {ω | ω.2 = s}
    rw [tfSymmMeasure_real_snd_eq, tfSymmMeasure_real_snd_eq,
      tfSymmMarginalProb_eq_div_choose, tfSymmMarginalProb_eq_div_choose, hzx]
  have hev_den : {ω : TFAllocation n k × TFSignal n |
      ω.2 i = s i ∧ tfRVZeroCount ω = tfZeroCount s} = ⋃ s' ∈ Seq, {ω | ω.2 = s'} := by
    ext ω
    simp [Seq]
  have hev_num : ({ω : TFAllocation n k × TFSignal n |
      ω.2 i = s i ∧ tfRVZeroCount ω = tfZeroCount s} ∩ {ω | ω.1.1 i = 0}) =
      ⋃ s' ∈ Seq, ({ω | ω.2 = s'} ∩ {ω | ω.1.1 i = 0}) := by
    ext ω
    simp [Seq]
  have hdisj_den : (Seq : Set (TFSignal n)).PairwiseDisjoint
      (fun s' ↦ ({ω : TFAllocation n k × TFSignal n | ω.2 = s'})) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisj_num : (Seq : Set (TFSignal n)).PairwiseDisjoint
      (fun s' ↦ ({ω : TFAllocation n k × TFSignal n | ω.2 = s'} ∩ {ω | ω.1.1 i = 0})) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  change μ[|{ω | ω.2 = s}].real {ω | ω.1.1 i = 0} =
    μ[|{ω | ω.2 i = s i ∧ tfRVZeroCount ω = tfZeroCount s}].real {ω | ω.1.1 i = 0}
  rw [cond_real_apply μ MeasurableSet.of_discrete, cond_real_apply μ MeasurableSet.of_discrete,
    hev_num, hev_den,
    measureReal_biUnion_finset hdisj_num (fun _ _ ↦ MeasurableSet.of_discrete),
    measureReal_biUnion_finset hdisj_den (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.sum_congr rfl hnum_eq, Finset.sum_congr rfl hden_eq,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_mul_left _ _ hcard_ne]

/-! ### 4. Symmetric Optimal Strategy and Optimal Expected Reward -/

/-- Closed-form symmetric empty-box probability function assigning `tfAlphaMinus` when `s i = 0`
and `tfAlphaPlus` when `s i = 1`. -/
noncomputable def tfAlgoThreeAlpha (n k : ℕ) (a b : ℝ) (i : Fin n) (s : TFSignal n) : ℝ :=
  if s i = 0 then tfAlphaMinus n k a b (tfZeroCount s) else tfAlphaPlus n k a b (tfZeroCount s)

theorem tfAlgoThreeAlpha_def (n k : ℕ) (a b : ℝ) (i : Fin n) (s : TFSignal n) :
    tfAlgoThreeAlpha n k a b i s =
      if s i = 0 then tfAlphaMinus n k a b (tfZeroCount s)
      else tfAlphaPlus n k a b (tfZeroCount s) := by rfl

@[simp, grind =]
theorem tfAlgoThreeAlpha_of_eq_zero {n k : ℕ} (a b : ℝ) {i : Fin n} {s : TFSignal n}
    (hs : s i = 0) : tfAlgoThreeAlpha n k a b i s = tfAlphaMinus n k a b (tfZeroCount s) := by
  simp [tfAlgoThreeAlpha_def, hs]

@[simp, grind =]
theorem tfAlgoThreeAlpha_of_eq_one {n k : ℕ} (a b : ℝ) {i : Fin n} {s : TFSignal n}
    (hs : s i = 1) : tfAlgoThreeAlpha n k a b i s = tfAlphaPlus n k a b (tfZeroCount s) := by
  simp [tfAlgoThreeAlpha_def, hs]

/-- Closed-form symmetric site reward $c_i - (c_i + d_i) \alpha_i(s)$ evaluated via
`tfAlgoThreeAlpha`. -/
noncomputable def tfAlgoThreeSiteReward (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (i : Fin n)
    (s : TFSignal n) : ℝ :=
  c i - (c i + d i) * tfAlgoThreeAlpha n k a b i s

theorem tfAlgoThreeSiteReward_def (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (i : Fin n)
    (s : TFSignal n) :
    tfAlgoThreeSiteReward n k a b c d i s =
      c i - (c i + d i) * tfAlgoThreeAlpha n k a b i s := by rfl

/-- When $c_i + d_i > 0$, `tfAlgoThreeSiteReward` is strictly positive iff
`tfAlgoThreeAlpha n k a b i s < c i / (c i + d i)`. -/
theorem tfAlgoThreeSiteReward_pos_iff {n k : ℕ} {a b : ℝ} {c d : Fin n → ℝ} {i : Fin n}
    {s : TFSignal n} (hcd : 0 < c i + d i) :
    0 < tfAlgoThreeSiteReward n k a b c d i s ↔
      tfAlgoThreeAlpha n k a b i s < c i / (c i + d i) := by
  rw [tfAlgoThreeSiteReward_def, sub_pos, mul_comm, ← lt_div_iff₀ hcd]

/-- Pointwise optimality predicate for deterministic tagging strategies in the symmetric Test and
Find model under tag budget `m`, selecting top positive sites with respect to
`tfAlgoThreeSiteReward`. -/
def IsAlgorithmThreeStrategy (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) : Prop :=
  ∀ s : TFSignal n, IsTopPositiveSubset (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) m (I s)

theorem isAlgorithmThreeStrategy_def (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    IsAlgorithmThreeStrategy n k a b c d m I =
      ∀ s : TFSignal n,
        IsTopPositiveSubset (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) m (I s) := by rfl

@[simp, grind =]
theorem isAlgorithmThreeStrategy_iff (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    IsAlgorithmThreeStrategy n k a b c d m I ↔
      ∀ s : TFSignal n,
        IsTopPositiveSubset (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) m (I s) := by rfl

/-- Every strategy satisfying `IsAlgorithmThreeStrategy` places at most `m` tags for every signal.
-/
theorem IsAlgorithmThreeStrategy.card_le {n k : ℕ} {a b : ℝ} {c d : Fin n → ℝ} {m : ℕ}
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I)
    (s : TFSignal n) : (I s).card ≤ m := (hI s).card_le

/-- Canonical deterministic strategy in the symmetric Test and Find model selecting
`topPositiveSubset` of `tfAlgoThreeSiteReward` at each signal `s`. -/
noncomputable def algorithmThreeStrategy (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (m : ℕ)
    (s : TFSignal n) : Finset (Fin n) :=
  topPositiveSubset (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) m

theorem algorithmThreeStrategy_def (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (m : ℕ)
    (s : TFSignal n) :
    algorithmThreeStrategy n k a b c d m s =
      topPositiveSubset (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) m := by rfl

/-- `algorithmThreeStrategy` satisfies `IsAlgorithmThreeStrategy`. -/
theorem isAlgorithmThreeStrategy_algorithmThreeStrategy (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ)
    (m : ℕ) :
    IsAlgorithmThreeStrategy n k a b c d m (algorithmThreeStrategy n k a b c d m) :=
  fun s ↦ isTopPositiveSubset_topPositiveSubset (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) m

/-- `algorithmThreeStrategy` places at most `m` tags for every signal `s`. -/
theorem card_algorithmThreeStrategy_le (n k : ℕ) (a b : ℝ) (c d : Fin n → ℝ) (m : ℕ)
    (s : TFSignal n) : (algorithmThreeStrategy n k a b c d m s).card ≤ m :=
  (isAlgorithmThreeStrategy_algorithmThreeStrategy n k a b c d m).card_le s

/-- When `k ≤ n` and `tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`, `tfAlgoThreeAlpha` agrees with
`tfSymmEmptyBoxProb`. -/
theorem tfAlgoThreeAlpha_eq_tfSymmEmptyBoxProb {n k : ℕ} (hk : k ≤ n) {a b : ℝ} (i : Fin n)
    {s : TFSignal n} (hg : tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0) :
    tfAlgoThreeAlpha n k a b i s = tfSymmEmptyBoxProb n k hk a b i s := by
  rcases fin_two_eq_zero_or_one (s i) with hs | hs
  · rw [tfAlgoThreeAlpha_of_eq_zero a b hs, (tfSymmEmptyBoxProb_eq_tfAlphaMinus hk hs hg).2]
  · rw [tfAlgoThreeAlpha_of_eq_one a b hs, (tfSymmEmptyBoxProb_eq_tfAlphaPlus hk hs hg).2]

/-- Specialization of `tfAlgoThreeAlpha_eq_tfSymmEmptyBoxProb` when $1 / 2 \le a, b < 1$. -/
theorem tfAlgoThreeAlpha_eq_tfSymmEmptyBoxProb_of_half_le {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (i : Fin n) (s : TFSignal n) :
    tfAlgoThreeAlpha n k a b i s = tfSymmEmptyBoxProb n k hk a b i s :=
  tfAlgoThreeAlpha_eq_tfSymmEmptyBoxProb hk i
    (tfZeroConvPMF_pos_of_half_le hk (tfZeroCount_le s) ha hb).ne'

/-- When `k ≤ n` and `tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0`, `tfAlgoThreeSiteReward` agrees
with `tfSymmSiteReward`. -/
theorem tfAlgoThreeSiteReward_eq_tfSymmSiteReward {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (c d : Fin n → ℝ) (i : Fin n) {s : TFSignal n}
    (hg : tfZeroConvPMF n k a b (tfZeroCount s) ≠ 0) :
    tfAlgoThreeSiteReward n k a b c d i s = tfSymmSiteReward n k hk a b c d i s := by
  rw [tfAlgoThreeSiteReward_def, tfAlgoThreeAlpha_eq_tfSymmEmptyBoxProb hk i hg,
    tfSymmSiteReward_eq_sub]

/-- Specialization of `tfAlgoThreeSiteReward_eq_tfSymmSiteReward` when $1 / 2 \le a, b < 1$. -/
theorem tfAlgoThreeSiteReward_eq_tfSymmSiteReward_of_half_le {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin n → ℝ) (i : Fin n)
    (s : TFSignal n) :
    tfAlgoThreeSiteReward n k a b c d i s = tfSymmSiteReward n k hk a b c d i s :=
  tfAlgoThreeSiteReward_eq_tfSymmSiteReward hk c d i
    (tfZeroConvPMF_pos_of_half_le hk (tfZeroCount_le s) ha hb).ne'

/-- Whenever `k ≤ n` and `tfZeroConvPMF n k a b x ≠ 0` for all `x ≤ n`,
`IsAlgorithmThreeStrategy` is equivalent to `IsAlgorithmOneStrategy` under identical testing and
`tfUniformPrior n k hk`. -/
theorem isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) (c d : Fin n → ℝ) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    IsAlgorithmThreeStrategy n k a b c d m I ↔
      IsAlgorithmOneStrategy (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) m I := by
  rw [isAlgorithmThreeStrategy_iff, isAlgorithmOneStrategy_iff]
  refine forall_congr' fun s ↦ ?_
  have hfun : (fun i ↦ tfAlgoThreeSiteReward n k a b c d i s) =
      fun i ↦ tfSiteReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) i s :=
    funext fun i ↦ (tfAlgoThreeSiteReward_eq_tfSymmSiteReward hk c d i
      (hg (tfZeroCount s) (tfZeroCount_le s))).trans (tfSymmSiteReward_def n k hk a b c d i s)
  rw [hfun]

/-- Specialization of `isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy` when
$1 / 2 \le a, b < 1$. -/
theorem isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy_of_half_le {n k : ℕ} (hk : k ≤ n)
    {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin n → ℝ) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    IsAlgorithmThreeStrategy n k a b c d m I ↔
      IsAlgorithmOneStrategy (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) m I :=
  isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy hk
    (fun _ hx ↦ (tfZeroConvPMF_pos_of_half_le hk hx ha hb).ne') c d m I

/-- Whenever `k ≤ n` and `tfZeroConvPMF n k a b x ≠ 0` for all `x ≤ n`, `algorithmThreeStrategy`
coincides with `algorithmOneStrategy` under identical testing and `tfUniformPrior n k hk`. -/
theorem algorithmThreeStrategy_eq_algorithmOneStrategy {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) (c d : Fin n → ℝ) (m : ℕ) :
    algorithmThreeStrategy n k a b c d m =
      algorithmOneStrategy (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) m := by
  ext s i
  rw [algorithmThreeStrategy_def, algorithmOneStrategy_def]
  have hfun : (fun j ↦ tfAlgoThreeSiteReward n k a b c d j s) =
      fun j ↦ tfSiteReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) j s :=
    funext fun j ↦ (tfAlgoThreeSiteReward_eq_tfSymmSiteReward hk c d j
      (hg (tfZeroCount s) (tfZeroCount_le s))).trans (tfSymmSiteReward_def n k hk a b c d j s)
  rw [hfun]

/-- Every strategy `I` satisfying `IsAlgorithmThreeStrategy` achieves `tfOptimalReward` under
`tfUniformPrior n k hk` whenever `a, b ∈ [0, 1]` and `tfZeroConvPMF n k a b x ≠ 0` for all
`x ≤ n`. -/
theorem tfStrategyExpectedReward_eq_tfOptimalReward_of_algorithmThree {n k m : ℕ}
    (hk : k ≤ n) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I) :
    tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) I =
      tfOptimalReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) m :=
  tfStrategyExpectedReward_eq_tfOptimalReward c d (fun _ ↦ ha) (fun _ ↦ hb)
    (tfUniformPrior n k hk)
    ((isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy hk hg c d m I).mp hI)

/-- Specialization of `tfStrategyExpectedReward_eq_tfOptimalReward_of_algorithmThree` when
$1 / 2 \le a, b < 1$. -/
theorem tfStrategyExpectedReward_eq_of_algorithmThree_of_half_le
    {n k m : ℕ} (hk : k ≤ n) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1)
    (c d : Fin n → ℝ) {I : TFSignal n → Finset (Fin n)}
    (hI : IsAlgorithmThreeStrategy n k a b c d m I) :
    tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) I =
      tfOptimalReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) m :=
  tfStrategyExpectedReward_eq_tfOptimalReward_of_algorithmThree hk
    ⟨by linarith [ha.1], ha.2.le⟩ ⟨by linarith [hb.1], hb.2.le⟩
    (fun _ hx ↦ (tfZeroConvPMF_pos_of_half_le hk hx ha hb).ne') c d hI

/-- Deterministic optimality in the symmetric model: any strategy `I` satisfying
`IsAlgorithmThreeStrategy` maximizes `tfStrategyExpectedReward` over all deterministic strategies
`J` placing at most `m` tags whenever `a, b ∈ [0, 1]` and `tfZeroConvPMF n k a b x ≠ 0` for all
`x ≤ n`. -/
theorem tfStrategyExpectedReward_le_of_algorithmThree {n k m : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0)
    (c d : Fin n → ℝ) {I J : TFSignal n → Finset (Fin n)}
    (hI : IsAlgorithmThreeStrategy n k a b c d m I) (hJ : ∀ s, (J s).card ≤ m) :
    tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) J ≤
      tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) I :=
  tfStrategyExpectedReward_le_of_isAlgorithmOneStrategy c d (fun _ ↦ ha) (fun _ ↦ hb)
    (tfUniformPrior n k hk)
    ((isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy hk hg c d m I).mp hI) hJ

/-- Specialization of `tfStrategyExpectedReward_le_of_algorithmThree` when $1 / 2 \le a, b < 1$. -/
theorem tfStrategyExpectedReward_le_of_algorithmThree_of_half_le {n k m : ℕ}
    (hk : k ≤ n) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin n → ℝ)
    {I J : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I)
    (hJ : ∀ s, (J s).card ≤ m) :
    tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) J ≤
      tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) I :=
  tfStrategyExpectedReward_le_of_algorithmThree hk ⟨by linarith [ha.1], ha.2.le⟩
    ⟨by linarith [hb.1], hb.2.le⟩ (fun _ hx ↦ (tfZeroConvPMF_pos_of_half_le hk hx ha hb).ne')
    c d hI hJ

/-- Randomized optimality in the symmetric model: any deterministic strategy `I` satisfying
`IsAlgorithmThreeStrategy` maximizes expected total reward over all randomized strategies `μ`
respecting tag budget `m` whenever `a, b ∈ [0, 1]` and `tfZeroConvPMF n k a b x ≠ 0` for all
`x ≤ n`. -/
theorem tfRandStrategyExpectedReward_le_of_algorithmThree {n k m : ℕ} (hk : k ≤ n)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I)
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) μ ≤
      tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) I :=
  tfRandStrategyExpectedReward_le_of_isAlgorithmOneStrategy c d (fun _ ↦ ha) (fun _ ↦ hb)
    (tfUniformPrior n k hk)
    ((isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy hk hg c d m I).mp hI) μ

/-- Specialization of `tfRandStrategyExpectedReward_le_of_algorithmThree` when
$1 / 2 \le a, b < 1$. -/
theorem tfRandStrategyExpectedReward_le_of_algorithmThree_of_half_le {n k m : ℕ}
    (hk : k ≤ n) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I)
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) μ ≤
      tfStrategyExpectedReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) I :=
  tfRandStrategyExpectedReward_le_of_algorithmThree hk ⟨by linarith [ha.1], ha.2.le⟩
    ⟨by linarith [hb.1], hb.2.le⟩ (fun _ hx ↦ (tfZeroConvPMF_pos_of_half_le hk hx ha hb).ne')
    c d hI μ

/-- Closed-form optimal expected reward
$R_{\mathrm{opt}}(\pi_*) = \sum_{s \in \Sigma} \sum_{i \in \mathcal{I}_s} R_i(s)
\frac{g_{n,k}(M(s))}{\binom{n}{M(s)}}$ for any strategy `I` satisfying `IsAlgorithmThreeStrategy`
when `k ≤ n` and `tfZeroConvPMF n k a b x ≠ 0` for all `x ≤ n`. -/
theorem tfOptimalReward_eq_sum_of_algorithmThree {n k m : ℕ} (hk : k ≤ n) {a b : ℝ}
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I) :
    tfOptimalReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) m =
      ∑ s : TFSignal n, ∑ i ∈ I s,
        tfSymmSiteReward n k hk a b c d i s *
          (tfZeroConvPMF n k a b (tfZeroCount s) / (n.choose (tfZeroCount s) : ℝ)) := by
  have hI1 : ∀ s : TFSignal n, IsTopPositiveSubset
      (fun i ↦ tfSiteReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
        (tfUniformPrior n k hk) i s) m (I s) :=
    (isAlgorithmOneStrategy_iff _ _ _ _ _ _ _).mp
      ((isAlgorithmThreeStrategy_iff_isAlgorithmOneStrategy hk hg c d m I).mp hI)
  rw [tfOptimalReward_eq_sum_tfMarginalProb]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tfSignalOptReward_eq_sum_of_isTopPositiveSubset (hI1 s), ← tfSymmMarginalProb_def,
    tfSymmMarginalProb_eq_div_choose hk a b s, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← tfSymmSiteReward_def]

/-- Specialization of `tfOptimalReward_eq_sum_of_algorithmThree` when $1 / 2 \le a, b < 1$. -/
theorem tfOptimalReward_eq_sum_of_algorithmThree_of_half_le {n k m : ℕ} (hk : k ≤ n)
    {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I) :
    tfOptimalReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) m =
      ∑ s : TFSignal n, ∑ i ∈ I s,
        tfSymmSiteReward n k hk a b c d i s *
          (tfZeroConvPMF n k a b (tfZeroCount s) / (n.choose (tfZeroCount s) : ℝ)) :=
  tfOptimalReward_eq_sum_of_algorithmThree hk
    (fun _ hx ↦ (tfZeroConvPMF_pos_of_half_le hk hx ha hb).ne') c d hI

/-- Closed-form optimal expected reward expressed directly in terms of `tfAlgoThreeSiteReward` for
any strategy `I` satisfying `IsAlgorithmThreeStrategy`. -/
theorem tfOptimalReward_eq_sum_tfAlgoThreeSiteReward {n k m : ℕ} (hk : k ≤ n) {a b : ℝ}
    (hg : ∀ x ≤ n, tfZeroConvPMF n k a b x ≠ 0) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmThreeStrategy n k a b c d m I) :
    tfOptimalReward (Function.const (Fin n) a) (Function.const (Fin n) b) c d
      (tfUniformPrior n k hk) m =
      ∑ s : TFSignal n, ∑ i ∈ I s,
        tfAlgoThreeSiteReward n k a b c d i s *
          (tfZeroConvPMF n k a b (tfZeroCount s) / (n.choose (tfZeroCount s) : ℝ)) := by
  rw [tfOptimalReward_eq_sum_of_algorithmThree hk hg c d hI]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tfAlgoThreeSiteReward_eq_tfSymmSiteReward hk c d i
    (hg (tfZeroCount s) (tfZeroCount_le s))]

end Papers.arxiv_2608_29390
