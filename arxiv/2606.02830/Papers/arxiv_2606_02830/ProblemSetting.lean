module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Fazla, Abolfazl Hashemi, "Mitigating
   Spurious Correlations with Memorization-Guided Dataset De-Biasing", arXiv:2606.02830 (v1),
   https://arxiv.org/abs/2606.02830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.ConditionalProbability

import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Problem Setting, Losses, Two-Stage Training, TCSL, and Coreset Selection

This module formalizes the problem formulation (Section 2.1), two-stage training and Two-Stage
Cumulative Sample Loss (TCSL, Section 3 and Appendix B), and the helper coreset-selection
algorithms including weighted $K$-means (Algorithm 3), bottom selection (Algorithm 4),
histogram selection (Algorithm 5), and TCSL-guided coreset selection (Algorithm 2) from
Fazla and Hashemi (`arXiv:2606.02830v1`).

## Main declarations

- **Binary signs, groups, and spurious dataset structure**:
  `IsBinarySign`, `majorityGroup`, `minorityGroup`, `majorityFraction`, `IsSpuriousDataset`,
  `sum_spurious_mul_label_eq`.
- **Logistic loss, margin loss, ERM, SGD, ACC, and WGA**:
  `logisticLoss`, `marginLoss`, `logisticLossDeriv`, `hasDerivAt_logisticLoss`,
  `strictAnti_marginLoss`, `marginLoss_lt_log_two_iff`, `marginLoss_gt_log_two_iff`,
  `ermLoss`, `miniBatchLoss`, `sgdStep`, `testAcc`, `groupAcc`, `testWGA`, `finiteGroupAcc`,
  `finiteWGA`.
- **Two-stage training, memorization, CSL, and TCSL**:
  `stageOneWeight`, `stageTwoBatchLoss`, `memScore`, `csl`, `tcslS`, `tcslC`, `tcsl`.
- **Weighted $K$-means and coreset selection algorithms**:
  `weightedClusterWCSS`, `weightedCentroid`, `weightedClusterWCSS_eq_centroid_add`,
  `weightedClusterWCSS_centroid_le`, `weightedPartitionWCSS`,
  `weightedPartitionWCSS_voronoiCluster_le`, `weightedPartitionWCSS_lloydStep_le`,
  `selectBot`, `equalSizeBins`, `selectHist`, `tcslCoreset`.
- **Non-vacuity witnesses**: `exists_nontrivial_spuriousDataset_witness`.

## Source correspondence

- `sec/dist_feats.tex` (Section 2.1, `sec:problem_setting`): binary labels/spurious attributes,
  `majorityGroup`, `minorityGroup`, `ermLoss`, Eq. (1) (`eq:mini_batch_loss`, `miniBatchLoss`),
  `sgdStep`, `testAcc`, `testWGA`.
- `sec/model.tex`: Algorithm 1 (`alg:two_stage`, `stageOneWeight`), Eq. (2) (`eq:core_loss`,
  `stageTwoBatchLoss`), Section 3.2 (`sec:memo_proxy`, `tcslS`, `tcslC`, `tcsl`),
  Algorithm 2 (`alg:tcsl_coreset`, `tcslCoreset`).
- `appendix/sec_b.tex`: `memScore`, `csl`.
- `appendix/sec_c.tex`: Algorithm 3 (`alg:wkmeans`, `weightedClusterWCSS`, `weightedCentroid`,
  `weightedPartitionWCSS_lloydStep_le`), Algorithm 4 (`alg:select-bottom`, `selectBot`),
  Algorithm 5 (`alg:select-hist`, `selectHist`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2606_02830

/-! ### 1. Binary Sign Labels, Group Partitions, and Dataset Structure -/

section DatasetStructure

/-- Predicate asserting that every coordinate of `v : ι → ℝ` lies in `{-1, 1}`. -/
@[expose] def IsBinarySign {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ i, v i = 1 ∨ v i = -1

/-- Unfolding lemma for `IsBinarySign`. -/
lemma isBinarySign_def {ι : Type*} (v : ι → ℝ) :
    IsBinarySign v = (∀ i, v i = 1 ∨ v i = -1) := by rfl

/-- Characterization of `IsBinarySign`. -/
@[simp, grind =]
lemma isBinarySign_iff {ι : Type*} (v : ι → ℝ) :
    IsBinarySign v ↔ ∀ i, v i = 1 ∨ v i = -1 := by exact Iff.rfl

/-- Every coordinate of a binary sign vector squares to `1`. -/
lemma IsBinarySign.sq_eq_one {ι : Type*} {v : ι → ℝ} (hv : IsBinarySign v) (i : ι) :
    v i ^ 2 = 1 := by
  rcases hv i with h | h <;> rw [h] <;> norm_num

/-- Every coordinate of a binary sign vector multiplies with itself to `1`. -/
lemma IsBinarySign.mul_self {ι : Type*} {v : ι → ℝ} (hv : IsBinarySign v) (i : ι) :
    v i * v i = 1 := by
  rw [← sq, hv.sq_eq_one i]

/-- Every coordinate of a binary sign vector has absolute value `1`. -/
lemma IsBinarySign.abs_eq_one {ι : Type*} {v : ι → ℝ} (hv : IsBinarySign v) (i : ι) :
    |v i| = 1 := by
  rcases hv i with h | h <;> rw [h] <;> norm_num

/-- Every coordinate of a binary sign vector is nonzero. -/
lemma IsBinarySign.ne_zero {ι : Type*} {v : ι → ℝ} (hv : IsBinarySign v) (i : ι) :
    v i ≠ 0 := by
  rcases hv i with h | h <;> rw [h] <;> norm_num

/-- Product of two binary sign vectors is a binary sign vector. -/
lemma IsBinarySign.mul {ι : Type*} {u v : ι → ℝ} (hu : IsBinarySign u) (hv : IsBinarySign v) :
    IsBinarySign (fun i ↦ u i * v i) := by
  intro i
  rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]

/-- A binary sign vector `u` equals either `v` or `-v` at every index. -/
lemma IsBinarySign.eq_or_eq_neg {ι : Type*} {u v : ι → ℝ}
    (hu : IsBinarySign u) (hv : IsBinarySign v) (i : ι) :
    u i = v i ∨ u i = -v i := by
  rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]

/-- Product of two binary signs equals `1` iff they agree. -/
lemma IsBinarySign.mul_eq_one_iff {ι : Type*} {u v : ι → ℝ}
    (hu : IsBinarySign u) (hv : IsBinarySign v) (i : ι) :
    u i * v i = 1 ↔ u i = v i := by
  rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]; norm_num

/-- Product of two binary signs equals `-1` iff they disagree. -/
lemma IsBinarySign.mul_eq_neg_one_iff {ι : Type*} {u v : ι → ℝ}
    (hu : IsBinarySign u) (hv : IsBinarySign v) (i : ι) :
    u i * v i = -1 ↔ u i = -v i := by
  rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]; norm_num

/-- Majority group `G₁ = {i : y i = a i}`. -/
@[expose] noncomputable def majorityGroup {n : ℕ} (y a : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i = a i

/-- Unfolding lemma for `majorityGroup`. -/
lemma majorityGroup_def {n : ℕ} (y a : Fin n → ℝ) :
    majorityGroup y a = Finset.univ.filter fun i ↦ y i = a i := by rfl

/-- Membership characterization for `majorityGroup`. -/
@[simp, grind =]
lemma mem_majorityGroup_iff {n : ℕ} (y a : Fin n → ℝ) (i : Fin n) :
    i ∈ majorityGroup y a ↔ y i = a i := by
  simp [majorityGroup_def]

/-- Minority group `G₂ = {i : y i = -a i}`. -/
@[expose] noncomputable def minorityGroup {n : ℕ} (y a : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i = -a i

/-- Unfolding lemma for `minorityGroup`. -/
lemma minorityGroup_def {n : ℕ} (y a : Fin n → ℝ) :
    minorityGroup y a = Finset.univ.filter fun i ↦ y i = -a i := by rfl

/-- Membership characterization for `minorityGroup`. -/
@[simp, grind =]
lemma mem_minorityGroup_iff {n : ℕ} (y a : Fin n → ℝ) (i : Fin n) :
    i ∈ minorityGroup y a ↔ y i = -a i := by
  simp [minorityGroup_def]

/-- Empirical majority fraction `α = |G₁| / n`. -/
@[expose] noncomputable def majorityFraction {n : ℕ} (y a : Fin n → ℝ) : ℝ :=
  ((majorityGroup y a).card : ℝ) / (n : ℝ)

/-- Unfolding lemma for `majorityFraction`. -/
lemma majorityFraction_def {n : ℕ} (y a : Fin n → ℝ) :
    majorityFraction y a = ((majorityGroup y a).card : ℝ) / (n : ℝ) := by rfl

/-- Majority and minority groups are disjoint whenever `a i ≠ 0` everywhere. -/
lemma majorityGroup_disjoint {n : ℕ} {y a : Fin n → ℝ} (ha : IsBinarySign a) :
    Disjoint (majorityGroup y a) (minorityGroup y a) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_majorityGroup_iff] at h1
  rw [mem_minorityGroup_iff] at h2
  have : a i = 0 := by linarith
  exact ha.ne_zero i this

/-- Majority and minority groups cover all sample indices for binary sign labels and attributes. -/
lemma majorityGroup_union_minorityGroup {n : ℕ} {y a : Fin n → ℝ}
    (hy : IsBinarySign y) (ha : IsBinarySign a) :
    majorityGroup y a ∪ minorityGroup y a = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_majorityGroup_iff, mem_minorityGroup_iff, Finset.mem_univ,
    iff_true]
  exact hy.eq_or_eq_neg ha i

/-- The cardinalities of majority and minority groups sum to `n`. -/
theorem card_majorityGroup_add_card_minorityGroup {n : ℕ} {y a : Fin n → ℝ}
    (hy : IsBinarySign y) (ha : IsBinarySign a) :
    (majorityGroup y a).card + (minorityGroup y a).card = n := by
  rw [← Finset.card_union_of_disjoint (majorityGroup_disjoint ha),
    majorityGroup_union_minorityGroup hy ha, Finset.card_univ, Fintype.card_fin]

/-- Sum of spurious-label products equals majority count minus minority count. -/
theorem sum_spurious_mul_label_eq_sub {n : ℕ} {y a : Fin n → ℝ}
    (hy : IsBinarySign y) (ha : IsBinarySign a) :
    ∑ i : Fin n, a i * y i =
      ((majorityGroup y a).card : ℝ) - ((minorityGroup y a).card : ℝ) := by
  have hpart : ∑ i : Fin n, a i * y i =
      (∑ i ∈ majorityGroup y a, a i * y i) + (∑ i ∈ minorityGroup y a, a i * y i) := by
    rw [← Finset.sum_union (majorityGroup_disjoint ha),
      majorityGroup_union_minorityGroup hy ha]
  have hm1 : ∑ i ∈ majorityGroup y a, a i * y i = ((majorityGroup y a).card : ℝ) := by
    calc ∑ i ∈ majorityGroup y a, a i * y i
        = ∑ i ∈ majorityGroup y a, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(mem_majorityGroup_iff y a i).mp hi]
          exact ha.mul_self i
      _ = ((majorityGroup y a).card : ℝ) := by simp
  have hm2 : ∑ i ∈ minorityGroup y a, a i * y i = -((minorityGroup y a).card : ℝ) := by
    calc ∑ i ∈ minorityGroup y a, a i * y i
        = ∑ i ∈ minorityGroup y a, (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(mem_minorityGroup_iff y a i).mp hi, mul_neg, ha.mul_self i]
      _ = -((minorityGroup y a).card : ℝ) := by simp
  rw [hpart, hm1, hm2, sub_eq_add_neg]

/-- Spurious dataset structure matching Assumption 3 (`assum:data_structure`):
nonempty dataset of size `n` with binary sign labels `y`, binary sign spurious attributes `a`,
and empirical majority fraction `α ∈ (1/2, 1]`. -/
@[expose] def IsSpuriousDataset (n : ℕ) (y a : Fin n → ℝ) (α : ℝ) : Prop :=
  0 < n ∧ IsBinarySign y ∧ IsBinarySign a ∧
    α = majorityFraction y a ∧ 1 / 2 < α ∧ α ≤ 1

/-- Unfolding lemma for `IsSpuriousDataset`. -/
lemma isSpuriousDataset_def (n : ℕ) (y a : Fin n → ℝ) (α : ℝ) :
    IsSpuriousDataset n y a α = (0 < n ∧ IsBinarySign y ∧ IsBinarySign a ∧
      α = majorityFraction y a ∧ 1 / 2 < α ∧ α ≤ 1) := by rfl

/-- Characterization of `IsSpuriousDataset`. -/
@[simp, grind =]
lemma isSpuriousDataset_iff (n : ℕ) (y a : Fin n → ℝ) (α : ℝ) :
    IsSpuriousDataset n y a α ↔ 0 < n ∧ IsBinarySign y ∧ IsBinarySign a ∧
      α = majorityFraction y a ∧ 1 / 2 < α ∧ α ≤ 1 := by exact Iff.rfl

/-- Under `IsSpuriousDataset`, `∑ i, a i * y i = n * (2 * α - 1)`. -/
theorem sum_spurious_mul_label_eq {n : ℕ} {y a : Fin n → ℝ} {α : ℝ}
    (h : IsSpuriousDataset n y a α) :
    ∑ i : Fin n, a i * y i = (n : ℝ) * (2 * α - 1) := by
  rcases h with ⟨hn, hy, ha, hα, _, _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : ((majorityGroup y a).card : ℝ) = α * (n : ℝ) := by
    rw [hα, majorityFraction_def, div_mul_cancel₀ _ hn_pos.ne']
  have hsum_card : ((majorityGroup y a).card : ℝ) + ((minorityGroup y a).card : ℝ) = n := by
    exact_mod_cast card_majorityGroup_add_card_minorityGroup hy ha
  rw [sum_spurious_mul_label_eq_sub hy ha]
  linarith

/-- Under `IsSpuriousDataset`, `0 < 2 * α - 1`. -/
lemma IsSpuriousDataset.two_mul_alpha_sub_one_pos {n : ℕ} {y a : Fin n → ℝ} {α : ℝ}
    (h : IsSpuriousDataset n y a α) : 0 < 2 * α - 1 := by
  linarith [h.2.2.2.2.1]

/-- Under `IsSpuriousDataset`, `2 * α - 1 ≤ 1`. -/
lemma IsSpuriousDataset.two_mul_alpha_sub_one_le_one {n : ℕ} {y a : Fin n → ℝ} {α : ℝ}
    (h : IsSpuriousDataset n y a α) : 2 * α - 1 ≤ 1 := by
  linarith [h.2.2.2.2.2]

end DatasetStructure

/-! ### 2. Logistic Loss, Margin Loss, ERM, SGD, and Accuracy Metrics -/

section LossAndMetrics

/-- Binary logistic loss `ℓ(y, h) = log (1 + exp (-y * h))`. -/
@[expose] noncomputable def logisticLoss (y h : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-y * h))

/-- Unfolding lemma for `logisticLoss`. -/
lemma logisticLoss_def (y h : ℝ) :
    logisticLoss y h = Real.log (1 + Real.exp (-y * h)) := by rfl

/-- Margin logistic loss `ℓ(m) = log (1 + exp (-m))`. -/
@[expose] noncomputable def marginLoss (m : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-m))

/-- Unfolding lemma for `marginLoss`. -/
lemma marginLoss_def (m : ℝ) : marginLoss m = Real.log (1 + Real.exp (-m)) := by rfl

/-- `logisticLoss y h` equals `marginLoss (y * h)`. -/
@[simp]
lemma logisticLoss_eq_marginLoss (y h : ℝ) : logisticLoss y h = marginLoss (y * h) := by
  simp [logisticLoss_def, marginLoss_def, neg_mul]

/-- Logistic loss is everywhere nonnegative. -/
lemma logisticLoss_nonneg (y h : ℝ) : 0 ≤ logisticLoss y h := by
  rw [logisticLoss_def]
  exact Real.log_nonneg (by linarith [Real.exp_pos (-y * h)])

/-- Margin loss is everywhere nonnegative. -/
lemma marginLoss_nonneg (m : ℝ) : 0 ≤ marginLoss m := by
  simpa using logisticLoss_nonneg 1 m

/-- Margin loss at zero equals `log 2`. -/
@[simp]
lemma marginLoss_zero : marginLoss 0 = Real.log 2 := by
  simp [marginLoss_def]
  norm_num

/-- Margin loss is strictly antitone (`m₁ < m₂ → marginLoss m₂ < marginLoss m₁`). -/
theorem strictAnti_marginLoss : StrictAnti marginLoss := by
  intro a b hab
  simp only [marginLoss_def]
  refine Real.log_lt_log (by positivity) ?_
  gcongr

/-- Margin loss is strictly less than `log 2` iff the margin is positive. -/
@[simp]
theorem marginLoss_lt_log_two_iff {m : ℝ} : marginLoss m < Real.log 2 ↔ 0 < m := by
  rw [← marginLoss_zero]
  exact strictAnti_marginLoss.lt_iff_gt

/-- Margin loss is strictly greater than `log 2` iff the margin is negative. -/
@[simp]
theorem marginLoss_gt_log_two_iff {m : ℝ} : Real.log 2 < marginLoss m ↔ m < 0 := by
  rw [← marginLoss_zero]
  exact strictAnti_marginLoss.lt_iff_gt

/-- Derivative of `logisticLoss y` with respect to logit `h`: `-y * σ(-y * h)`. -/
@[expose] noncomputable def logisticLossDeriv (y h : ℝ) : ℝ :=
  -y * Real.sigmoid (-y * h)

/-- Unfolding lemma for `logisticLossDeriv`. -/
lemma logisticLossDeriv_def (y h : ℝ) :
    logisticLossDeriv y h = -y * Real.sigmoid (-y * h) := by rfl

/-- Exact derivative of `h ↦ logisticLoss y h`. -/
theorem hasDerivAt_logisticLoss (y h : ℝ) :
    HasDerivAt (logisticLoss y) (logisticLossDeriv y h) h := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -y * u) (-y) h := by
    simpa using (hasDerivAt_id h).const_mul (-y)
  have h2 := (Real.hasDerivAt_log_one_add_exp (-y * h)).comp h h1
  refine (h2.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_def, logisticLoss_def]
  · simp only [logisticLossDeriv_def, mul_comm]

/-- Derivative of `logisticLoss y` at `0` equals `-y / 2`. -/
@[simp]
lemma logisticLossDeriv_zero (y : ℝ) : logisticLossDeriv y 0 = -y / 2 := by
  simp [logisticLossDeriv_def]
  ring

/-- Magnitude bound `|logisticLossDeriv y h| ≤ |y|`. -/
lemma abs_logisticLossDeriv_le (y h : ℝ) : |logisticLossDeriv y h| ≤ |y| := by
  rw [logisticLossDeriv_def, abs_mul, abs_neg]
  calc |y| * |Real.sigmoid (-y * h)|
      = |y| * Real.sigmoid (-y * h) := by rw [abs_of_nonneg (Real.sigmoid_nonneg _)]
    _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (Real.sigmoid_le_one _) (abs_nonneg y)
    _ = |y| := mul_one _

/-- Empirical risk minimization (ERM) objective `(1 / n) ∑ i, ℓ (y i) (f (x i) w)`. -/
@[expose] noncomputable def ermLoss {X P : Type*} {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (f : X → P → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (w : P) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (y i) (f (x i) w)

/-- Unfolding lemma for `ermLoss`. -/
lemma ermLoss_def {X P : Type*} {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (f : X → P → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (w : P) :
    ermLoss ℓ f x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (y i) (f (x i) w) := by rfl

/-- Weighted mini-batch loss `∑ i ∈ B, λ i * ℓ (y i) (f (x i) w)` (Eq. (1),
`eq:mini_batch_loss`). -/
noncomputable def miniBatchLoss {X P ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (f : X → P → ℝ) (x : ι → X) (y : ι → ℝ) (w : P) : ℝ :=
  ∑ i ∈ B, lam i * ℓ (y i) (f (x i) w)

/-- Unfolding lemma for `miniBatchLoss`. -/
lemma miniBatchLoss_def {X P ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (f : X → P → ℝ) (x : ι → X) (y : ι → ℝ) (w : P) :
    miniBatchLoss B lam ℓ f x y w = ∑ i ∈ B, lam i * ℓ (y i) (f (x i) w) := by rfl

/-- Single stochastic gradient descent (SGD) parameter update `w - η • gradL`. -/
def sgdStep {P : Type*} [Sub P] [SMul ℝ P] (η : ℝ) (gradL w : P) : P :=
  w - η • gradL

/-- Unfolding lemma for `sgdStep`. -/
lemma sgdStep_def {P : Type*} [Sub P] [SMul ℝ P] (η : ℝ) (gradL w : P) :
    sgdStep η gradL w = w - η • gradL := by rfl

/-- Measure-theoretic average test accuracy `P.real {ω | pred ω = y ω}`. -/
noncomputable def testAcc {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y : Ω → ι) : ℝ :=
  P.real {ω | pred ω = y ω}

/-- Unfolding lemma for `testAcc`. -/
lemma testAcc_def {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y : Ω → ι) :
    testAcc P pred y = P.real {ω | pred ω = y ω} := by rfl

/-- Group-conditioned test accuracy `(P[| {ω | y ω = y₀ ∧ a ω = a₀}]).real {ω | pred ω = y ω}`. -/
noncomputable def groupAcc {Ω ι κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y : Ω → ι) (a : Ω → κ) (y₀ : ι) (a₀ : κ) : ℝ :=
  (P[|{ω | y ω = y₀ ∧ a ω = a₀}]).real {ω | pred ω = y ω}

/-- Unfolding lemma for `groupAcc`. -/
lemma groupAcc_def {Ω ι κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y : Ω → ι) (a : Ω → κ) (y₀ : ι) (a₀ : κ) :
    groupAcc P pred y a y₀ a₀ = (P[|{ω | y ω = y₀ ∧ a ω = a₀}]).real {ω | pred ω = y ω} := by rfl

/-- Worst-group accuracy (WGA) across the four `(y₀, a₀) ∈ {±1} × {±1}` groups. -/
noncomputable def testWGA {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y a : Ω → ℝ) : ℝ :=
  min (min (groupAcc P pred y a 1 1) (groupAcc P pred y a 1 (-1)))
      (min (groupAcc P pred y a (-1) 1) (groupAcc P pred y a (-1) (-1)))

/-- Unfolding lemma for `testWGA`. -/
lemma testWGA_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y a : Ω → ℝ) :
    testWGA P pred y a =
      min (min (groupAcc P pred y a 1 1) (groupAcc P pred y a 1 (-1)))
          (min (groupAcc P pred y a (-1) 1) (groupAcc P pred y a (-1) (-1))) := by rfl

/-- `testWGA` is bounded above by the accuracy on every `(y₀, a₀)` group in `{±1} × {±1}`. -/
theorem testWGA_le_groupAcc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pred y a : Ω → ℝ) {y₀ a₀ : ℝ}
    (hy₀ : y₀ = 1 ∨ y₀ = -1) (ha₀ : a₀ = 1 ∨ a₀ = -1) :
    testWGA P pred y a ≤ groupAcc P pred y a y₀ a₀ := by
  rw [testWGA_def]
  rcases hy₀ with rfl | rfl <;> rcases ha₀ with rfl | rfl
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Finite-sample group accuracy built on `ProbabilityTheory.classificationAccuracy`. -/
noncomputable def finiteGroupAcc {n : ℕ} (pred y a : Fin n → ℝ) (y₀ a₀ : ℝ) : ℝ :=
  classificationAccuracy (Finset.univ.filter fun i ↦ y i = y₀ ∧ a i = a₀) pred y

/-- Unfolding lemma for `finiteGroupAcc`. -/
lemma finiteGroupAcc_def {n : ℕ} (pred y a : Fin n → ℝ) (y₀ a₀ : ℝ) :
    finiteGroupAcc pred y a y₀ a₀ =
      classificationAccuracy (Finset.univ.filter fun i ↦ y i = y₀ ∧ a i = a₀) pred y := by rfl

/-- Finite-sample worst-group accuracy over `(±1, ±1)` groups. -/
noncomputable def finiteWGA {n : ℕ} (pred y a : Fin n → ℝ) : ℝ :=
  min (min (finiteGroupAcc pred y a 1 1) (finiteGroupAcc pred y a 1 (-1)))
      (min (finiteGroupAcc pred y a (-1) 1) (finiteGroupAcc pred y a (-1) (-1)))

/-- Unfolding lemma for `finiteWGA`. -/
lemma finiteWGA_def {n : ℕ} (pred y a : Fin n → ℝ) :
    finiteWGA pred y a =
      min (min (finiteGroupAcc pred y a 1 1) (finiteGroupAcc pred y a 1 (-1)))
          (min (finiteGroupAcc pred y a (-1) 1) (finiteGroupAcc pred y a (-1) (-1))) := by rfl

/-- `finiteWGA` lies in `[0, 1]`. -/
theorem finiteWGA_mem_Icc {n : ℕ} (pred y a : Fin n → ℝ) :
    finiteWGA pred y a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [finiteWGA_def]
  refine ⟨le_min (le_min ?_ ?_) (le_min ?_ ?_), ?_⟩
  · exact classificationAccuracy_nonneg _ _ _
  · exact classificationAccuracy_nonneg _ _ _
  · exact classificationAccuracy_nonneg _ _ _
  · exact classificationAccuracy_nonneg _ _ _
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (classificationAccuracy_le_one _ _ _))

end LossAndMetrics

/-! ### 3. Two-Stage Model Training, Memorization Score, CSL, and TCSL -/

section TwoStageAndTCSL

/-- Stage-1 sample weight update `exp (-ℓ_i / medLoss)` in Algorithm 1 (`alg:two_stage`). -/
noncomputable def stageOneWeight (loss : ℝ) (medLoss : ℝ) : ℝ :=
  Real.exp (-(loss / medLoss))

/-- Unfolding lemma for `stageOneWeight`. -/
lemma stageOneWeight_def (loss medLoss : ℝ) :
    stageOneWeight loss medLoss = Real.exp (-(loss / medLoss)) := by rfl

/-- Stage-1 sample weights are strictly positive. -/
lemma stageOneWeight_pos (loss medLoss : ℝ) : 0 < stageOneWeight loss medLoss :=
  Real.exp_pos _

/-- Lower-loss samples receive larger Stage-1 weights when `0 < medLoss`. -/
theorem stageOneWeight_le_of_le {l₁ l₂ medLoss : ℝ} (hmed : 0 < medLoss) (hle : l₁ ≤ l₂) :
    stageOneWeight l₂ medLoss ≤ stageOneWeight l₁ medLoss := by
  simp only [stageOneWeight_def, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hle hmed.le

/-- Stage-2 logit-corrected batch loss (Eq. (2), `eq:core_loss`). -/
noncomputable def stageTwoBatchLoss {X P ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (fc : X → P → ℝ) (fsProb : X → ℝ) (x : ι → X) (y : ι → ℝ) (wc : P) : ℝ :=
  ∑ i ∈ B, lam i * ℓ (y i) (fc (x i) wc + Real.log (fsProb (x i)))

/-- Unfolding lemma for `stageTwoBatchLoss`. -/
lemma stageTwoBatchLoss_def {X P ι : Type*} (B : Finset ι) (lam : ι → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (fc : X → P → ℝ) (fsProb : X → ℝ) (x : ι → X) (y : ι → ℝ) (wc : P) :
    stageTwoBatchLoss B lam ℓ fc fsProb x y wc =
      ∑ i ∈ B, lam i * ℓ (y i) (fc (x i) wc + Real.log (fsProb (x i))) := by rfl

/-- Feldman's memorization score `P_{D}(correct on i) - P_{D \ i}(correct on i)` (Appendix B). -/
noncomputable def memScore {Ω : Type*} [MeasurableSpace Ω]
    (P_full P_loo : Measure Ω) (correct : Ω → Prop) : ℝ :=
  P_full.real {ω | correct ω} - P_loo.real {ω | correct ω}

/-- Unfolding lemma for `memScore`. -/
lemma memScore_def {Ω : Type*} [MeasurableSpace Ω]
    (P_full P_loo : Measure Ω) (correct : Ω → Prop) :
    memScore P_full P_loo correct = P_full.real {ω | correct ω} - P_loo.real {ω | correct ω} := by
  rfl

/-- For probability measures, `memScore` lies in `[-1, 1]`. -/
theorem memScore_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P_full P_loo : Measure Ω) [IsProbabilityMeasure P_full] [IsProbabilityMeasure P_loo]
    (correct : Ω → Prop) :
    memScore P_full P_loo correct ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : P_full.real {ω | correct ω} ≤ 1 := measureReal_le_one
  have h2 : P_loo.real {ω | correct ω} ≤ 1 := measureReal_le_one
  have h1n : 0 ≤ P_full.real {ω | correct ω} := ENNReal.toReal_nonneg
  have h2n : 0 ≤ P_loo.real {ω | correct ω} := ENNReal.toReal_nonneg
  rw [memScore_def]
  exact ⟨by linarith, by linarith⟩

/-- Cumulative Sample Loss (CSL): `(1 / T) ∑_{t=1}^T ℓ(y, f(x; W_t))` (Appendix B). -/
noncomputable def csl (T : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ) (traj : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ℓ y (traj t)

/-- Unfolding lemma for `csl`. -/
lemma csl_def (T : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ) (traj : Fin T → ℝ) :
    csl T ℓ y traj = (T : ℝ)⁻¹ * ∑ t : Fin T, ℓ y (traj t) := by rfl

/-- Spurious component `TCSL_s(x)` of Two-Stage Cumulative Sample Loss (Section 3.2). -/
@[expose] noncomputable def tcslS (Ts : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ) (trajS : Fin Ts → ℝ) : ℝ :=
  csl Ts ℓ y trajS

/-- Unfolding lemma for `tcslS`. -/
lemma tcslS_def (Ts : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ) (trajS : Fin Ts → ℝ) :
    tcslS Ts ℓ y trajS = csl Ts ℓ y trajS := by rfl

/-- Core component `TCSL_c(x)` of Two-Stage Cumulative Sample Loss (Section 3.2). -/
@[expose] noncomputable def tcslC (Tc : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ) (trajC : Fin Tc → ℝ) : ℝ :=
  csl Tc ℓ y trajC

/-- Unfolding lemma for `tcslC`. -/
lemma tcslC_def (Tc : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ) (trajC : Fin Tc → ℝ) :
    tcslC Tc ℓ y trajC = csl Tc ℓ y trajC := by rfl

/-- Two-Stage Cumulative Sample Loss pair `(TCSL_s(x), TCSL_c(x))`. -/
@[expose] noncomputable def tcsl (Ts Tc : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ)
    (trajS : Fin Ts → ℝ) (trajC : Fin Tc → ℝ) : ℝ × ℝ :=
  (tcslS Ts ℓ y trajS, tcslC Tc ℓ y trajC)

/-- Unfolding lemma for `tcsl`. -/
lemma tcsl_def (Ts Tc : ℕ) (ℓ : ℝ → ℝ → ℝ) (y : ℝ)
    (trajS : Fin Ts → ℝ) (trajC : Fin Tc → ℝ) :
    tcsl Ts Tc ℓ y trajS trajC = (tcslS Ts ℓ y trajS, tcslC Tc ℓ y trajC) := by rfl

/-- Nonnegativity of `csl` for nonnegative loss functions. -/
lemma csl_nonneg (T : ℕ) {ℓ : ℝ → ℝ → ℝ} (hℓ : ∀ y h, 0 ≤ ℓ y h)
    (y : ℝ) (traj : Fin T → ℝ) : 0 ≤ csl T ℓ y traj := by
  rw [csl_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ hℓ y (traj t))

/-- Nonnegativity of `tcslS` for nonnegative loss functions. -/
lemma tcslS_nonneg (Ts : ℕ) {ℓ : ℝ → ℝ → ℝ} (hℓ : ∀ y h, 0 ≤ ℓ y h)
    (y : ℝ) (trajS : Fin Ts → ℝ) : 0 ≤ tcslS Ts ℓ y trajS :=
  csl_nonneg Ts hℓ y trajS

/-- Nonnegativity of `tcslC` for nonnegative loss functions. -/
lemma tcslC_nonneg (Tc : ℕ) {ℓ : ℝ → ℝ → ℝ} (hℓ : ∀ y h, 0 ≤ ℓ y h)
    (y : ℝ) (trajC : Fin Tc → ℝ) : 0 ≤ tcslC Tc ℓ y trajC :=
  csl_nonneg Tc hℓ y trajC

end TwoStageAndTCSL

/-! ### 4. Weighted K-Means (`alg:wkmeans`) and Coreset Selection Algorithms -/

section WeightedKMeans

variable {κ α E : Type*}

/-- Weighted within-cluster sum of squares `∑ k ∈ s, w k * ‖x k - μ‖ ^ 2`. -/
noncomputable def weightedClusterWCSS [NormedAddCommGroup E]
    (w : κ → ℝ) (s : Finset κ) (x : κ → E) (μ : E) : ℝ :=
  ∑ k ∈ s, w k * ‖x k - μ‖ ^ 2

/-- Unfolding lemma for `weightedClusterWCSS`. -/
lemma weightedClusterWCSS_def [NormedAddCommGroup E] (w : κ → ℝ) (s : Finset κ) (x : κ → E) :
    weightedClusterWCSS w s x = fun μ ↦ ∑ k ∈ s, w k * ‖x k - μ‖ ^ 2 := by rfl

/-- Pointwise evaluation of `weightedClusterWCSS`. -/
@[simp, grind =]
lemma weightedClusterWCSS_apply [NormedAddCommGroup E]
    (w : κ → ℝ) (s : Finset κ) (x : κ → E) (μ : E) :
    weightedClusterWCSS w s x μ = ∑ k ∈ s, w k * ‖x k - μ‖ ^ 2 := by rfl

/-- Weighted mean centroid `(∑ k ∈ s, w k)⁻¹ • ∑ k ∈ s, w k • x k` (Algorithm 3 update step). -/
noncomputable def weightedCentroid [AddCommGroup E] [Module ℝ E]
    (w : κ → ℝ) (s : Finset κ) (x : κ → E) : E :=
  (∑ k ∈ s, w k)⁻¹ • ∑ k ∈ s, w k • x k

/-- Unfolding lemma for `weightedCentroid`. -/
lemma weightedCentroid_def [AddCommGroup E] [Module ℝ E]
    (w : κ → ℝ) (s : Finset κ) (x : κ → E) :
    weightedCentroid w s x = (∑ k ∈ s, w k)⁻¹ • ∑ k ∈ s, w k • x k := by rfl

/-- Weighted deviations from `weightedCentroid` sum to zero when total weight is nonzero. -/
theorem sum_smul_sub_weightedCentroid [AddCommGroup E] [Module ℝ E]
    {w : κ → ℝ} {s : Finset κ} (hw : ∑ k ∈ s, w k ≠ 0) (x : κ → E) :
    ∑ k ∈ s, w k • (x k - weightedCentroid w s x) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, weightedCentroid_def,
    smul_smul, mul_inv_cancel₀ hw, one_smul, sub_self]

/-- **Weighted Pythagorean centroid identity** for Algorithm 3 (`alg:wkmeans`). -/
theorem weightedClusterWCSS_eq_centroid_add [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : κ → ℝ} {s : Finset κ} (hw : ∑ k ∈ s, w k ≠ 0) (x : κ → E) (μ : E) :
    weightedClusterWCSS w s x μ =
      weightedClusterWCSS w s x (weightedCentroid w s x) +
        (∑ k ∈ s, w k) * ‖weightedCentroid w s x - μ‖ ^ 2 := by
  let c : E := weightedCentroid w s x
  have hexp : ∀ k ∈ s, w k * ‖x k - μ‖ ^ 2 =
      w k * ‖x k - c‖ ^ 2 + 2 * ⟪w k • (x k - c), c - μ⟫ + w k * ‖c - μ‖ ^ 2 := by
    intro k _
    have hnorm : ‖x k - μ‖ ^ 2 = ‖x k - c‖ ^ 2 + 2 * ⟪x k - c, c - μ⟫ + ‖c - μ‖ ^ 2 := by
      rw [show x k - μ = (x k - c) + (c - μ) by abel]
      exact norm_add_sq_real (x k - c) (c - μ)
    rw [hnorm, real_inner_smul_left]
    ring
  have hcross : ∑ k ∈ s, ⟪w k • (x k - c), c - μ⟫ = 0 := by
    rw [← sum_inner, sum_smul_sub_weightedCentroid hw x, inner_zero_left]
  simp only [weightedClusterWCSS_apply]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul]

/-- **Weighted centroid optimality**: for weights with positive cluster total weight,
the `wKMeans` update formula `weightedCentroid` minimizes `weightedClusterWCSS`. -/
theorem weightedClusterWCSS_centroid_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : κ → ℝ} {s : Finset κ} (hw_sum : 0 < ∑ k ∈ s, w k)
    (x : κ → E) (μ : E) :
    weightedClusterWCSS w s x (weightedCentroid w s x) ≤ weightedClusterWCSS w s x μ := by
  rw [weightedClusterWCSS_eq_centroid_add hw_sum.ne' x μ]
  have hnn : 0 ≤ (∑ k ∈ s, w k) * ‖weightedCentroid w s x - μ‖ ^ 2 :=
    mul_nonneg hw_sum.le (sq_nonneg _)
  linarith

/-- Total weighted partition WCSS across clusters `C`. -/
noncomputable def weightedPartitionWCSS [NormedAddCommGroup E]
    (w : κ → ℝ) (C : Finset α) (K : α → Finset κ) (x : κ → E) (μ : α → E) : ℝ :=
  ∑ c ∈ C, weightedClusterWCSS w (K c) x (μ c)

/-- Unfolding lemma for `weightedPartitionWCSS`. -/
lemma weightedPartitionWCSS_def [NormedAddCommGroup E]
    (w : κ → ℝ) (C : Finset α) (K : α → Finset κ) (x : κ → E) (μ : α → E) :
    weightedPartitionWCSS w C K x μ = ∑ c ∈ C, weightedClusterWCSS w (K c) x (μ c) := by rfl

/-- Voronoi reassignment in `wKMeans` monotonically non-increases `weightedPartitionWCSS`. -/
theorem weightedPartitionWCSS_voronoiCluster_le [NormedAddCommGroup E]
    [DecidableEq κ] [DecidableEq α]
    {w : κ → ℝ} {S : Finset κ} (hw : ∀ k ∈ S, 0 ≤ w k) {C : Finset α}
    {K : α → Finset κ} (hK : IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ k ∈ S, assign k ∈ C) (x : κ → E) (μ : α → E)
    (hvor : ∀ k ∈ S, ∀ c ∈ C, ‖x k - μ (assign k)‖ ≤ ‖x k - μ c‖) :
    weightedPartitionWCSS w C (voronoiCluster S assign) x μ ≤
      weightedPartitionWCSS w C K x μ := by
  have hV := isClusterPartition_voronoiCluster hassign
  have hlhs : weightedPartitionWCSS w C (voronoiCluster S assign) x μ =
      ∑ k ∈ S, w k * ‖x k - μ (assign k)‖ ^ 2 := by
    calc weightedPartitionWCSS w C (voronoiCluster S assign) x μ
        = ∑ c ∈ C, ∑ k ∈ voronoiCluster S assign c, w k * ‖x k - μ c‖ ^ 2 := by
          simp [weightedPartitionWCSS_def]
      _ = ∑ c ∈ C, ∑ k ∈ voronoiCluster S assign c, w k * ‖x k - μ (assign k)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [(mem_voronoiCluster_iff S assign c k).mp hk |>.2]
      _ = ∑ k ∈ S, w k * ‖x k - μ (assign k)‖ ^ 2 := (hV.sum_biUnion _).symm
  rw [hlhs, hK.sum_biUnion (fun k ↦ w k * ‖x k - μ (assign k)‖ ^ 2), weightedPartitionWCSS_def]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  rw [weightedClusterWCSS_apply]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hmem := hK.subset hc hk
  refine mul_le_mul_of_nonneg_left ?_ (hw k hmem)
  exact sq_le_sq' (by linarith [norm_nonneg (x k - μ (assign k)), norm_nonneg (x k - μ c)])
    (hvor k hmem c hc)

/-- One full Voronoi + weighted centroid iteration of `wKMeans` (Algorithm 3) monotonically
non-increases `weightedPartitionWCSS`. -/
theorem weightedPartitionWCSS_lloydStep_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq κ] [DecidableEq α]
    {w : κ → ℝ} {S : Finset κ} (hw : ∀ k ∈ S, 0 ≤ w k) {C : Finset α}
    {K : α → Finset κ} (hK : IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ k ∈ S, assign k ∈ C) (x : κ → E) (μ : α → E)
    (hvor : ∀ k ∈ S, ∀ c ∈ C, ‖x k - μ (assign k)‖ ≤ ‖x k - μ c‖)
    (hne : ∀ c ∈ C, 0 < ∑ k ∈ voronoiCluster S assign c, w k) :
    weightedPartitionWCSS w C (voronoiCluster S assign) x
        (fun c ↦ weightedCentroid w (voronoiCluster S assign c) x) ≤
      weightedPartitionWCSS w C K x μ := by
  have h1 : weightedPartitionWCSS w C (voronoiCluster S assign) x
      (fun c ↦ weightedCentroid w (voronoiCluster S assign c) x) ≤
      weightedPartitionWCSS w C (voronoiCluster S assign) x μ := by
    simp only [weightedPartitionWCSS_def]
    refine Finset.sum_le_sum fun c hc ↦ weightedClusterWCSS_centroid_le (hne c hc) x (μ c)
  exact h1.trans (weightedPartitionWCSS_voronoiCluster_le hw hK hassign x μ hvor)

end WeightedKMeans

section CoresetAlgorithms

/-- Bottom selection `SelectBot(G, ñ)` taking the first `ñ` elements of `G` (Algorithm 4). -/
def selectBot {α : Type*} (G : List α) (nTilde : ℕ) : List α :=
  G.take nTilde

/-- Unfolding lemma for `selectBot`. -/
lemma selectBot_def {α : Type*} (G : List α) (nTilde : ℕ) :
    selectBot G nTilde = G.take nTilde := by rfl

/-- Length of `selectBot G nTilde`. -/
@[simp]
lemma selectBot_length {α : Type*} (G : List α) (nTilde : ℕ) :
    (selectBot G nTilde).length = min nTilde G.length :=
  List.length_take

/-- Partition a list into `B` contiguous bins of approximately equal size for `SelectHist`. -/
@[expose] def equalSizeBins {α : Type*} (G : List α) (B : ℕ) : List (List α) :=
  if B = 0 then []
  else
    let q := G.length / B
    let r := G.length % B
    List.ofFn fun b : Fin B ↦
      let start := b.1 * q + min b.1 r
      let sz := q + if b.1 < r then 1 else 0
      (G.drop start).take sz

/-- Unfolding lemma for `equalSizeBins`. -/
lemma equalSizeBins_def {α : Type*} (G : List α) (B : ℕ) :
    equalSizeBins G B =
      if B = 0 then []
      else
        let q := G.length / B
        let r := G.length % B
        List.ofFn fun b : Fin B ↦
          let start := b.1 * q + min b.1 r
          let sz := q + if b.1 < r then 1 else 0
          (G.drop start).take sz := by rfl

/-- Round-robin pop across bins used by `SelectHist` (Algorithm 5). -/
@[expose] def roundRobinSelect {α : Type*} : List (List α) → ℕ → ℕ → List α
  | _, 0, _ => []
  | _, _, 0 => []
  | bins, nTilde + 1, fuel + 1 =>
      let heads := bins.filterMap List.head?
      let tails := bins.map List.tail
      let takeNow := heads.take (nTilde + 1)
      if takeNow.length < nTilde + 1 then
        takeNow ++ roundRobinSelect tails (nTilde + 1 - takeNow.length) fuel
      else
        takeNow

/-- Histogram-based selection `SelectHist(G, ñ, B)` (Algorithm 5). -/
@[expose] def selectHist {α : Type*} (G : List α) (nTilde B : ℕ) : List α :=
  roundRobinSelect (equalSizeBins G B) nTilde (G.length + 1)

/-- Unfolding lemma for `selectHist`. -/
lemma selectHist_def {α : Type*} (G : List α) (nTilde B : ℕ) :
    selectHist G nTilde B = roundRobinSelect (equalSizeBins G B) nTilde (G.length + 1) := by rfl

/-- Length of `roundRobinSelect` is bounded above by the quota `nTilde`. -/
lemma roundRobinSelect_length_le {α : Type*} (bins : List (List α)) (nTilde fuel : ℕ) :
    (roundRobinSelect bins nTilde fuel).length ≤ nTilde := by
  induction fuel generalizing bins nTilde with
  | zero =>
      cases nTilde <;> simp [roundRobinSelect]
  | succ f ih =>
      cases nTilde with
      | zero => simp [roundRobinSelect]
      | succ m =>
          simp only [roundRobinSelect]
          split_ifs with hlt
          · have hrec := ih (bins.map List.tail)
              (m + 1 - ((bins.filterMap List.head?).take (m + 1)).length)
            rw [List.length_append]
            omega
          · exact List.length_take_le _ _

/-- Every element returned by `roundRobinSelect` originates from some bin in `bins`. -/
lemma mem_roundRobinSelect {α : Type*} {bins : List (List α)} {nTilde fuel : ℕ} {x : α}
    (hx : x ∈ roundRobinSelect bins nTilde fuel) : ∃ b ∈ bins, x ∈ b := by
  induction fuel generalizing bins nTilde with
  | zero =>
      cases nTilde <;> simp [roundRobinSelect] at hx
  | succ f ih =>
      cases nTilde with
      | zero => simp [roundRobinSelect] at hx
      | succ m =>
          simp only [roundRobinSelect] at hx
          split_ifs at hx with hlt
          · rw [List.mem_append] at hx
            rcases hx with hx1 | hx2
            · have hx_heads : x ∈ bins.filterMap List.head? := List.mem_of_mem_take hx1
              rw [List.mem_filterMap] at hx_heads
              obtain ⟨b, hb, hhead⟩ := hx_heads
              exact ⟨b, hb, List.mem_of_head? hhead⟩
            · obtain ⟨b', hb', hxb'⟩ := ih hx2
              rw [List.mem_map] at hb'
              obtain ⟨b, hb, rfl⟩ := hb'
              exact ⟨b, hb, List.mem_of_mem_tail hxb'⟩
          · have hx_heads : x ∈ bins.filterMap List.head? := List.mem_of_mem_take hx
            rw [List.mem_filterMap] at hx_heads
            obtain ⟨b, hb, hhead⟩ := hx_heads
            exact ⟨b, hb, List.mem_of_head? hhead⟩

/-- Length of `selectHist G nTilde B` is bounded above by `nTilde`. -/
lemma selectHist_length_le {α : Type*} (G : List α) (nTilde B : ℕ) :
    (selectHist G nTilde B).length ≤ nTilde :=
  roundRobinSelect_length_le _ _ _

/-- Deterministic Stage-2 fill step of TCSL-guided Coreset Selection (Algorithm 2):
given sorted `gLow`, remaining quota `nTilde`, selection ratio `r`, threshold `τ`, and bin count
`B`, select via `selectBot` when `r ≥ τ` and `selectHist` otherwise. -/
@[expose] noncomputable def tcslCoresetStageTwo {α : Type*} (gLow : List α) (nTilde : ℕ) (r τ : ℝ)
    (B : ℕ) : List α :=
  if τ ≤ r then selectBot gLow nTilde else selectHist gLow nTilde B

/-- Unfolding lemma for `tcslCoresetStageTwo`. -/
lemma tcslCoresetStageTwo_def {α : Type*} (gLow : List α) (nTilde : ℕ) (r τ : ℝ) (B : ℕ) :
    tcslCoresetStageTwo gLow nTilde r τ B =
      if τ ≤ r then selectBot gLow nTilde else selectHist gLow nTilde B := by rfl

/-- Full TCSL-guided Coreset Selection combining a Stage-1 selection `dHigh` from `G_high` with
Stage-2 quota completion from `G_low` (Algorithm 2, `alg:tcsl_coreset`). -/
@[expose] noncomputable def tcslCoreset {α : Type*} (dHigh gLow : List α) (targetSize : ℕ)
    (r τ : ℝ) (B : ℕ) : List α :=
  if dHigh.length < targetSize then
    dHigh ++ tcslCoresetStageTwo gLow (targetSize - dHigh.length) r τ B
  else
    dHigh.take targetSize

/-- Unfolding lemma for `tcslCoreset`. -/
lemma tcslCoreset_def {α : Type*} (dHigh gLow : List α) (targetSize : ℕ) (r τ : ℝ) (B : ℕ) :
    tcslCoreset dHigh gLow targetSize r τ B =
      if dHigh.length < targetSize then
        dHigh ++ tcslCoresetStageTwo gLow (targetSize - dHigh.length) r τ B
      else
        dHigh.take targetSize := by rfl

/-- Total size of `tcslCoreset` never exceeds `targetSize`. -/
theorem tcslCoreset_length_le {α : Type*} (dHigh gLow : List α) (targetSize : ℕ)
    (r τ : ℝ) (B : ℕ) :
    (tcslCoreset dHigh gLow targetSize r τ B).length ≤ targetSize := by
  simp only [tcslCoreset]
  split_ifs with hlt
  · rw [List.length_append]
    simp only [tcslCoresetStageTwo]
    split_ifs
    · simp only [selectBot_length]
      omega
    · have h := selectHist_length_le gLow (targetSize - dHigh.length) B
      omega
  · exact List.length_take_le _ _

end CoresetAlgorithms

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 6` spurious dataset (`4` majority samples with `a = y` and `2` minority samples
with `a = -y`, `α = 2 / 3 > 1 / 2`) in which all four `(±1, ±1)` groups are nonempty, witnessing
joint satisfiability of `IsSpuriousDataset`, `sum_spurious_mul_label_eq`, `finiteGroupAcc`, and
non-vacuous `finiteWGA` (`1` for the oracle predictor `y` and `0` for the spurious predictor
`pred = a`). -/
theorem exists_nontrivial_spuriousDataset_witness :
    ∃ (y a pred : Fin 6 → ℝ),
      IsSpuriousDataset 6 y a (2 / 3) ∧
      ∑ i : Fin 6, a i * y i = 2 ∧
      finiteWGA y y a = 1 ∧
      finiteGroupAcc pred y a 1 1 = 1 ∧
      finiteWGA pred y a = 0 := by
  let y : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
  let a : Fin 6 → ℝ := ![1, 1, -1, -1, -1, 1]
  let pred : Fin 6 → ℝ := ![1, 1, -1, -1, -1, 1]
  refine ⟨y, a, pred, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
    · intro i; fin_cases i <;> simp [y]
    · intro i; fin_cases i <;> simp [a]
    · rw [majorityFraction_def, majorityGroup_def]
      have hcard : (Finset.univ.filter fun i : Fin 6 ↦ y i = a i).card = 4 := by
        rw [Finset.card_filter, Fin.sum_univ_six]
        simp [y, a]
        norm_num
      rw [hcard]
      norm_num
  · simp [Fin.sum_univ_six, y, a]
    norm_num
  · have hgrp : ∀ y₀ a₀ : ℝ, (y₀ = 1 ∨ y₀ = -1) → (a₀ = 1 ∨ a₀ = -1) →
        finiteGroupAcc y y a y₀ a₀ = 1 := by
      intro y₀ a₀ hy₀ ha₀
      simp only [finiteGroupAcc_def, classificationAccuracy_apply, Finset.filter_true]
      have hne : 0 < (Finset.univ.filter fun i : Fin 6 ↦ y i = y₀ ∧ a i = a₀).card := by
        rw [Finset.card_pos]
        rcases hy₀ with rfl | rfl <;> rcases ha₀ with rfl | rfl
        · exact ⟨0, by simp [y, a]⟩
        · exact ⟨2, by simp [y, a]⟩
        · exact ⟨5, by simp [y, a]⟩
        · exact ⟨3, by simp [y, a]⟩
      exact div_self (Nat.cast_ne_zero.mpr hne.ne')
    rw [finiteWGA_def, hgrp 1 1 (Or.inl rfl) (Or.inl rfl), hgrp 1 (-1) (Or.inl rfl) (Or.inr rfl),
      hgrp (-1) 1 (Or.inr rfl) (Or.inl rfl), hgrp (-1) (-1) (Or.inr rfl) (Or.inr rfl)]
    norm_num
  · simp only [finiteGroupAcc_def, classificationAccuracy_apply]
    have hnum : ((Finset.univ.filter fun i : Fin 6 ↦ y i = 1 ∧ a i = 1).filter
        fun i ↦ pred i = y i).card = 2 := by
      rw [Finset.filter_filter, Finset.card_filter, Fin.sum_univ_six]
      simp [y, a, pred]
      norm_num
    have hden : (Finset.univ.filter fun i : Fin 6 ↦ y i = 1 ∧ a i = 1).card = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_six]
      simp [y, a]
      norm_num
    rw [hnum, hden]
    norm_num
  · have h1m1 : finiteGroupAcc pred y a 1 (-1) = 0 := by
      simp only [finiteGroupAcc_def, classificationAccuracy_apply]
      have hnum : ((Finset.univ.filter fun i : Fin 6 ↦ y i = 1 ∧ a i = -1).filter
          fun i ↦ pred i = y i).card = 0 := by
        rw [Finset.filter_filter, Finset.card_filter, Fin.sum_univ_six]
        simp [y, a, pred]
        norm_num
      rw [hnum]
      simp
    have h0le := (finiteWGA_mem_Icc pred y a).1
    have hle0 : finiteWGA pred y a ≤ 0 := by
      rw [finiteWGA_def]
      calc min (min (finiteGroupAcc pred y a 1 1) (finiteGroupAcc pred y a 1 (-1)))
              (min (finiteGroupAcc pred y a (-1) 1) (finiteGroupAcc pred y a (-1) (-1)))
          ≤ min (finiteGroupAcc pred y a 1 1) (finiteGroupAcc pred y a 1 (-1)) :=
            min_le_left _ _
        _ ≤ finiteGroupAcc pred y a 1 (-1) := min_le_right _ _
        _ = 0 := h1m1
    exact le_antisymm hle0 h0le

end Witnesses

end Papers.arxiv_2606_02830
