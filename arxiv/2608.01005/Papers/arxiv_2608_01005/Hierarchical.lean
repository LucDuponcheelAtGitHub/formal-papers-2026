module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Young, "Hierarchical Solomonoff
   Induction: An Unbounded Machine Learning Model", arXiv:2608.01005 (v1),
   https://arxiv.org/abs/2608.01005v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_01005.Equivalence
public import Papers.arxiv_2608_01005.MonotoneTM
public import Papers.arxiv_2608_01005.Semimeasure
public import Papers.arxiv_2608_01005.Universality

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Hierarchical Solomonoff Induction, Dataset Optimality, and Excess Error Bounds

This module formalizes Hierarchical Solomonoff Induction (HSI), conditioned hyperpriors over
individual sequences and finite datasets, excess log-loss bounds, the Footnote 3 prefix-encoding
analysis and concrete UTM-only counterexample, and average error decay (Sections 3.1 and 3.3,
Equations 1–8 and Footnote 3) of Nathan Young, *"Hierarchical Solomonoff Induction: An Unbounded
Machine Learning Model"* (`arXiv:2608.01005v1`):

- **Section 3.1 (Equations 1–4 and line 239)**: the HSI prior `hsiPrior` ($P_\Eta(x) = \sum_i
  \Eta(U_i) P_{U_i}(x)$), single-sequence conditioned hyperprior `condHyperpriorSeq`
  ($\Eta(U_i \mid x) = \Eta(U_i) P_{U_i}(x)$), conditional sequence prediction `hsiCondPriorSeq`
  ($P_\Eta(y \mid x)$), normalized conditioned hyperprior `normCondHyperpriorSeq`, and normalized
  conditional sequence prediction `normHsiCondPriorSeq` with invariance of next-symbol conditional
  predictions (`normHsiCondPriorSeq_next_symbol_eq`).
- **Section 3.3 (Equations 5–6 and line 359)**: individual machine dataset probability
  `tmDatasetProb` ($P_M(X) = \prod_{x \in X} P_M(x)$), HSI dataset probability `hsiDatasetProb`
  ($P_\Eta(X)$) and its permutation invariance (`hsiDatasetProb_perm`), dataset-conditioned
  hyperprior `condHyperpriorDataset` ($\Eta(U_i \mid X)$), dataset-conditioned HSI prior
  `hsiCondPriorDataset` ($P_\Eta(x \mid X)$), its enumerable semimeasure property
  (`isEnumerableSemimeasure_hsiCondPriorDataset`), membership in `universalMixtureClassNonempty`,
  `hsiPriorClassOf U`, and `solomonoffPriorClass` for **every** UTM-containing domain
  `ContainsAllUTMs U` without requiring surjectivity of non-universal machines
  (`hsiCondPriorDataset_mem_universalMixtureClassNonempty`,
  `hsiCondPriorDataset_mem_hsiPriorClassOf`, `exists_utm_eqOnNonempty_hsiCondPriorDataset`,
  instantiated on `enumMonotoneTM`), and the normalized predictive distribution `hsiPredictiveProb`
  with its sequential chain rule (`prod_hsiPredictiveProb_eq_div`,
  `prod_hsiPredictiveProb_eq_hsiDatasetProb`).
- **Section 3.3 (Equations 7–8 and Footnote 3)**:
  - Excess log-loss bound (`hsiDatasetProb_gt_of_mem_domain`,
    `hsiDatasetProb_div_gt_of_mem_domain`, `hsi_excess_log_loss_lt`, and zero-extra-binder domain
    form `hsi_excess_log_loss_lt_of_containsAllUTMs`).
  - Footnote 3 sharp prefix-encoded bound (`tmDatasetProb_ge_pow_of_prefix_bound`,
    `hsi_excess_log_loss_lt_of_prefix_bound`,
    `hsi_excess_log_loss_lt_of_prefix_bound_of_containsAllUTMs`) together with the `allZeroesTM`
    counterexample on replicated datasets `zeroDataset` (`tmDatasetProb_allZeroesTM_zeroDataset`,
    `solomonoffSemimeasure_false_lt_one_of_true_pos`, `tendsto_hsiDatasetProb_zeroDataset_zero`,
    `exists_not_hsi_footnote3_bound_of_all_surjective`, and concrete UTM-only domain refutation
    `not_hsi_footnote3_bound_canonicalUTMEnum`).
  - Average excess log-loss bound (`hsi_average_excess_log_loss_lt`,
    `hsi_average_excess_log_loss_lt_of_containsAllUTMs`, `tendsto_hsi_average_error_bound_zero`).

## Main declarations

- `Papers.arxiv_2608_01005.hsiPrior`, `Papers.arxiv_2608_01005.condHyperpriorSeq`,
  `Papers.arxiv_2608_01005.hsiCondPriorSeq`, `Papers.arxiv_2608_01005.normCondHyperpriorSeq`,
  `Papers.arxiv_2608_01005.normHsiCondPriorSeq`,
  `Papers.arxiv_2608_01005.normHsiCondPriorSeq_next_symbol_eq`.
- `Papers.arxiv_2608_01005.tmDatasetProb`, `Papers.arxiv_2608_01005.hsiDatasetProb`,
  `Papers.arxiv_2608_01005.condHyperpriorDataset`,
  `Papers.arxiv_2608_01005.hsiCondPriorDataset`,
  `Papers.arxiv_2608_01005.hsiCondPriorDataset_mem_universalMixtureClassNonempty`,
  `Papers.arxiv_2608_01005.hsiCondPriorDataset_mem_hsiPriorClassOf`,
  `Papers.arxiv_2608_01005.exists_utm_eqOnNonempty_hsiCondPriorDataset`,
  `Papers.arxiv_2608_01005.hsiPredictiveProb`.
- `Papers.arxiv_2608_01005.hsi_excess_log_loss_lt`,
  `Papers.arxiv_2608_01005.hsi_excess_log_loss_lt_of_containsAllUTMs`,
  `Papers.arxiv_2608_01005.hsi_excess_log_loss_lt_of_prefix_bound`,
  `Papers.arxiv_2608_01005.hsi_excess_log_loss_lt_of_prefix_bound_of_containsAllUTMs`,
  `Papers.arxiv_2608_01005.zeroDataset`,
  `Papers.arxiv_2608_01005.tendsto_hsiDatasetProb_zeroDataset_zero`,
  `Papers.arxiv_2608_01005.exists_not_hsi_footnote3_bound_of_all_surjective`,
  `Papers.arxiv_2608_01005.not_hsi_footnote3_bound_canonicalUTMEnum`.
- `Papers.arxiv_2608_01005.hsi_average_excess_log_loss_lt`,
  `Papers.arxiv_2608_01005.hsi_average_excess_log_loss_lt_of_containsAllUTMs`,
  `Papers.arxiv_2608_01005.tendsto_hsi_average_error_bound_zero`.

## Source correspondence

Corresponds to `arXiv_version_1.tex`:
- Section 3.1 (lines 208–241, Equations 1–4): `hsiPrior`, `condHyperpriorSeq`, `hsiCondPriorSeq`,
  `normCondHyperpriorSeq`, `normHsiCondPriorSeq`, `normHsiCondPriorSeq_next_symbol_eq`.
- Section 3.3 (lines 338–366, Equations 5–6): `tmDatasetProb`, `hsiDatasetProb`,
  `condHyperpriorDataset`, `hsiCondPriorDataset`, `isMixtureWeight_condHyperpriorDataset`,
  `hsiCondPriorDataset_mem_universalMixtureClassNonempty`,
  `hsiCondPriorDataset_mem_hsiPriorClassOf`, `exists_utm_eqOnNonempty_hsiCondPriorDataset`,
  `hsiPredictiveProb`, `prod_hsiPredictiveProb_eq_div`,
  `prod_hsiPredictiveProb_eq_hsiDatasetProb`.
- Section 3.3 (lines 368–389, Footnote 3 and Equations 7–8): `hsi_excess_log_loss_lt`,
  `hsi_excess_log_loss_lt_of_containsAllUTMs`, `hsi_excess_log_loss_lt_of_prefix_bound`,
  `hsi_excess_log_loss_lt_of_prefix_bound_of_containsAllUTMs`,
  `exists_not_hsi_footnote3_bound_of_all_surjective`, `not_hsi_footnote3_bound_canonicalUTMEnum`,
  `hsi_average_excess_log_loss_lt`, `hsi_average_excess_log_loss_lt_of_containsAllUTMs`,
  `tendsto_hsi_average_error_bound_zero`.

## Formalization Notes

In Section 3.3 Footnote 3 (line 368), when the true dataset generator $U_\mu$ is not in the
hyperprior domain $\{U_j\}_{j \in \mathbb{N}}$ and is instead emulated on some $U_{j_0}$ via a
prefix program $p$ of length $\ell(p)$, each sample $x \in X$ incurs the prefix coding factor
$2^{-\ell(p)}$ independently, yielding $P_{U_{j_0}}(X) \ge 2^{-|X|\ell(p)} P_{U_\mu}(X)$ and an
excess log-loss upper bound $-\log_2 \Eta(U_{j_0}) + |X|\ell(p)$
(`tmDatasetProb_ge_pow_of_prefix_bound`, `hsi_excess_log_loss_lt_of_prefix_bound`,
`hsi_average_excess_log_loss_lt_of_prefix_bound`) rather than a dataset-size-independent constant
$-\log_2(2^{-\ell(p)} \Eta(U_{j_0}))$. Indeed, when every machine in the hyperprior domain assigns
positive probability to `[true]` (as holds for all universal, optimal, or surjective TMs, and
concretely for the UTM-only enumeration `canonicalUTMEnum`) and $U_\mu = U_0$ (`allZeroesTM`), the
dataset $X_n = (\text{``0''}, \dots, \text{``0''})$ of $n$ copies of `"0"` satisfies
$P_{U_0}(X_n) = 1$ while $P_\Eta(X_n) \to 0$ as $n \to \infty$
(`tendsto_hsiDatasetProb_zeroDataset_zero`, `exists_not_hsi_footnote3_bound_of_all_surjective`,
`not_hsi_footnote3_bound_canonicalUTMEnum`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_01005

/-! ### Section 3.1: Hierarchical Solomonoff Induction Definitions (Equations 1–4) -/

/-- The Hierarchical Solomonoff Induction (HSI) prior
$P_\Eta(x) := \sum_{i \in \mathbb{N}} \Eta(U_i) P_{U_i}(x)$ over an indexed family of monotone
Turing machines `U : ℕ → MonotoneTM` with hyperprior weights `η : ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def hsiPrior (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool) : ℝ :=
  ∑' i : ℕ, η i * solomonoffSemimeasure (U i) x

/-- Definitional unfolding of `hsiPrior`. -/
lemma hsiPrior_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool) :
    hsiPrior U η x = ∑' i : ℕ, η i * solomonoffSemimeasure (U i) x := by rfl

/-- `hsiPrior U η` coincides with the semimeasure mixture `semimeasureMixture` of the family
`i ↦ solomonoffSemimeasure (U i)` with weight function `η`. -/
theorem hsiPrior_eq_semimeasureMixture (U : ℕ → MonotoneTM) (η : ℕ → ℝ) :
    hsiPrior U η = semimeasureMixture (fun i ↦ solomonoffSemimeasure (U i)) η := by
  funext x; rw [hsiPrior_def, semimeasureMixture_def]

/-- At the empty string `[]`, `hsiPrior U η []` equals the total hyperprior mass `∑' i : ℕ, η i`. -/
@[simp, grind =] theorem hsiPrior_nil (U : ℕ → MonotoneTM) (η : ℕ → ℝ) :
    hsiPrior U η [] = ∑' i : ℕ, η i := by
  simp [hsiPrior_def]

/-- For any family of monotone TMs `U` and mixture weight `η`, the series defining `hsiPrior U η x`
is summable. -/
theorem summable_hsiPrior (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (x : List Bool) : Summable (fun i : ℕ ↦ η i * solomonoffSemimeasure (U i) x) :=
  summable_semimeasureMixture (fun i ↦ isSemimeasure_solomonoffSemimeasure (U i)) hη x

/-- When the hyperprior weights `η` are nonnegative, `hsiPrior U η x` is nonnegative. -/
theorem hsiPrior_nonneg (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (x : List Bool) : 0 ≤ hsiPrior U η x :=
  tsum_nonneg fun i ↦ mul_nonneg (hη i) (solomonoffSemimeasure_nonneg (U i) x)

/-- For any mixture weight `η`, `hsiPrior U η` is a semimeasure. -/
theorem isSemimeasure_hsiPrior (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η) :
    IsSemimeasure (hsiPrior U η) := by
  rw [hsiPrior_eq_semimeasureMixture]
  exact isSemimeasure_semimeasureMixture (fun i ↦ isSemimeasure_solomonoffSemimeasure (U i)) hη

/-- For any mixture weight `η`, `hsiPrior U η x ≤ 1` for every binary string `x`. -/
theorem hsiPrior_le_one (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (x : List Bool) : hsiPrior U η x ≤ 1 :=
  (isSemimeasure_hsiPrior U hη).le_one x

/-- Single-sequence unnormalized conditioned hyperprior
$\Eta(U_i \mid x) := \Eta(U_i) P_{U_i}(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def condHyperpriorSeq (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool) (i : ℕ) : ℝ :=
  η i * solomonoffSemimeasure (U i) x

/-- Definitional unfolding of `condHyperpriorSeq`. -/
lemma condHyperpriorSeq_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool) (i : ℕ) :
    condHyperpriorSeq U η x i = η i * solomonoffSemimeasure (U i) x := by rfl

/-- Conditioning on the empty string `[]` leaves the hyperprior weight unchanged. -/
@[simp, grind =] theorem condHyperpriorSeq_nil (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (i : ℕ) :
    condHyperpriorSeq U η [] i = η i := by
  simp [condHyperpriorSeq_def]

/-- For nonnegative hyperprior weights `η`, `condHyperpriorSeq U η x i` is nonnegative. -/
theorem condHyperpriorSeq_nonneg (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (x : List Bool) (i : ℕ) : 0 ≤ condHyperpriorSeq U η x i :=
  mul_nonneg (hη i) (solomonoffSemimeasure_nonneg (U i) x)

/-- Conditioning on `x` does not increase nonnegative hyperprior weights:
$\Eta(U_i \mid x) \le \Eta(U_i)$. -/
theorem condHyperpriorSeq_le (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (x : List Bool) (i : ℕ) : condHyperpriorSeq U η x i ≤ η i :=
  mul_le_of_le_one_right (hη i) (solomonoffSemimeasure_le_one (U i) x)

/-- For any mixture weight `η`, `condHyperpriorSeq U η x` is summable over `i : ℕ`. -/
theorem summable_condHyperpriorSeq (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (x : List Bool) : Summable (condHyperpriorSeq U η x) :=
  summable_hsiPrior U hη x

/-- The total weight of the single-sequence conditioned hyperprior equals `hsiPrior U η x`. -/
theorem tsum_condHyperpriorSeq_eq_hsiPrior (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool) :
    (∑' i : ℕ, condHyperpriorSeq U η x i) = hsiPrior U η x := by rfl

/-- Unnormalized HSI conditional prior for the next sequence `y` given an observed sequence `x`:
$P_\Eta(y \mid x) := \sum_{i \in \mathbb{N}} \Eta(U_i \mid x) P_{U_i}(y)$. -/
@[nolint defsWithUnderscore]
noncomputable def hsiCondPriorSeq (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) : ℝ :=
  ∑' i : ℕ, condHyperpriorSeq U η x i * solomonoffSemimeasure (U i) y

/-- Definitional unfolding of `hsiCondPriorSeq`. -/
lemma hsiCondPriorSeq_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) :
    hsiCondPriorSeq U η x y =
      ∑' i : ℕ, condHyperpriorSeq U η x i * solomonoffSemimeasure (U i) y := by rfl

/-- Expansion of `hsiCondPriorSeq` as $\sum_i \Eta(U_i) P_{U_i}(x) P_{U_i}(y)$. -/
theorem hsiCondPriorSeq_eq_tsum_mul (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) :
    hsiCondPriorSeq U η x y =
      ∑' i : ℕ, η i * solomonoffSemimeasure (U i) x * solomonoffSemimeasure (U i) y := by rfl

/-- Exchangeability of `hsiCondPriorSeq` in the two sequences `x` and `y`. -/
theorem hsiCondPriorSeq_comm (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) :
    hsiCondPriorSeq U η x y = hsiCondPriorSeq U η y x := by
  refine tsum_congr fun i ↦ ?_
  dsimp only [condHyperpriorSeq]; ring

/-- Renormalized single-sequence conditioned hyperprior
$\Eta_{\mathrm{norm}}(U_i \mid x) := \Eta(U_i) \frac{P_{U_i}(x)}{P_\Eta(x)}$. -/
@[nolint defsWithUnderscore]
noncomputable def normCondHyperpriorSeq (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool)
    (i : ℕ) : ℝ :=
  η i * (solomonoffSemimeasure (U i) x / hsiPrior U η x)

/-- Definitional unfolding of `normCondHyperpriorSeq`. -/
lemma normCondHyperpriorSeq_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool) (i : ℕ) :
    normCondHyperpriorSeq U η x i = η i * (solomonoffSemimeasure (U i) x / hsiPrior U η x) := by rfl

/-- Explicit ratio-of-series representation of `normCondHyperpriorSeq`. -/
theorem normCondHyperpriorSeq_eq_div_tsum (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x : List Bool)
    (i : ℕ) : normCondHyperpriorSeq U η x i =
      (η i * solomonoffSemimeasure (U i) x) / ∑' j : ℕ, η j * solomonoffSemimeasure (U j) x := by
  rw [normCondHyperpriorSeq_def, mul_div_assoc', hsiPrior_def]

/-- Whenever `0 < hsiPrior U η x`, the renormalized conditioned hyperprior weights sum to `1`. -/
theorem tsum_normCondHyperpriorSeq_eq_one (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (x : List Bool)
    (hpos : 0 < hsiPrior U η x) : (∑' i : ℕ, normCondHyperpriorSeq U η x i) = 1 := by
  have hEq : (fun i : ℕ ↦ normCondHyperpriorSeq U η x i) =
      fun i : ℕ ↦ (η i * solomonoffSemimeasure (U i) x) / hsiPrior U η x := by
    funext i; exact mul_div_assoc' _ _ _
  rw [hEq, tsum_div_const, ← hsiPrior_def, div_self hpos.ne']

/-- Renormalized single-sequence conditional HSI prior
$P_{\Eta_{\mathrm{norm}}(\cdot \mid x)}(y) := \sum_i \Eta_{\mathrm{norm}}(U_i \mid x) P_{U_i}(y)$.
-/
@[nolint defsWithUnderscore]
noncomputable def normHsiCondPriorSeq (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) : ℝ :=
  ∑' i : ℕ, normCondHyperpriorSeq U η x i * solomonoffSemimeasure (U i) y

/-- Definitional unfolding of `normHsiCondPriorSeq`. -/
lemma normHsiCondPriorSeq_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) :
    normHsiCondPriorSeq U η x y =
      ∑' i : ℕ, normCondHyperpriorSeq U η x i * solomonoffSemimeasure (U i) y := by rfl

/-- `normHsiCondPriorSeq U η x y` equals `hsiCondPriorSeq U η x y / hsiPrior U η x`. -/
theorem normHsiCondPriorSeq_eq_div (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (x y : List Bool) :
    normHsiCondPriorSeq U η x y = hsiCondPriorSeq U η x y / hsiPrior U η x := by
  rw [normHsiCondPriorSeq_def, hsiCondPriorSeq_def, ← tsum_div_const]
  refine tsum_congr fun i ↦ ?_
  rw [normCondHyperpriorSeq_def, condHyperpriorSeq_def]
  ring

/-- **Section 3.1 (line 239)**: Renormalizing the conditioned hyperprior divides every sequence
probability by the same positive factor `hsiPrior U η x`, leaving next-symbol conditional
predictions $P(y \mathbin{+\!+} [b] \mid x) / P(y \mid x)$ identical. -/
theorem normHsiCondPriorSeq_next_symbol_eq (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    {x : List Bool} (hpos : 0 < hsiPrior U η x) (y : List Bool) (b : Bool) :
    normHsiCondPriorSeq U η x (y ++ [b]) / normHsiCondPriorSeq U η x y =
      hsiCondPriorSeq U η x (y ++ [b]) / hsiCondPriorSeq U η x y := by
  rw [normHsiCondPriorSeq_eq_div, normHsiCondPriorSeq_eq_div, div_div_div_cancel_right₀ hpos.ne']

/-! ### Section 3.3: Dataset Probability, Conditioned Hyperprior, and Predictive Chain Rule -/

/-- Individual monotone TM dataset probability $P_M(X) := \prod_{x \in X} P_M(x)$ for a finite
ordered dataset `X : List (List Bool)` of binary sequences. -/
@[nolint defsWithUnderscore]
noncomputable def tmDatasetProb (M : MonotoneTM) (X : List (List Bool)) : ℝ :=
  (X.map (solomonoffSemimeasure M)).prod

/-- Definitional unfolding of `tmDatasetProb`. -/
lemma tmDatasetProb_def (M : MonotoneTM) (X : List (List Bool)) :
    tmDatasetProb M X = (X.map (solomonoffSemimeasure M)).prod := by rfl

/-- On the empty dataset `[]`, `tmDatasetProb M [] = 1`. -/
@[simp, grind =] theorem tmDatasetProb_nil (M : MonotoneTM) : tmDatasetProb M [] = 1 := by rfl

/-- On a cons dataset `x :: X`, `tmDatasetProb M (x :: X)` factors as
`solomonoffSemimeasure M x * tmDatasetProb M X`. -/
@[simp, grind =] theorem tmDatasetProb_cons (M : MonotoneTM) (x : List Bool)
    (X : List (List Bool)) :
    tmDatasetProb M (x :: X) = solomonoffSemimeasure M x * tmDatasetProb M X := by
  simp [tmDatasetProb_def]

/-- On a singleton dataset `[x]`, `tmDatasetProb M [x] = solomonoffSemimeasure M x`. -/
@[grind =] theorem tmDatasetProb_singleton (M : MonotoneTM) (x : List Bool) :
    tmDatasetProb M [x] = solomonoffSemimeasure M x := by
  simp [tmDatasetProb_def]

/-- `tmDatasetProb M` is multiplicative across dataset concatenation `X₁ ++ X₂`. -/
theorem tmDatasetProb_append (M : MonotoneTM) (X₁ X₂ : List (List Bool)) :
    tmDatasetProb M (X₁ ++ X₂) = tmDatasetProb M X₁ * tmDatasetProb M X₂ := by
  simp [tmDatasetProb_def M]

/-- `tmDatasetProb M` is invariant under arbitrary dataset permutations `X₁.Perm X₂`. -/
theorem tmDatasetProb_perm (M : MonotoneTM) {X₁ X₂ : List (List Bool)} (h : X₁.Perm X₂) :
    tmDatasetProb M X₁ = tmDatasetProb M X₂ :=
  (h.map (solomonoffSemimeasure M)).prod_eq

/-- For every monotone TM `M` and dataset `X`, `0 ≤ tmDatasetProb M X`. -/
theorem tmDatasetProb_nonneg (M : MonotoneTM) (X : List (List Bool)) : 0 ≤ tmDatasetProb M X := by
  induction X with
  | nil => exact zero_le_one
  | cons x X ih =>
    rw [tmDatasetProb_cons]
    exact mul_nonneg (solomonoffSemimeasure_nonneg M x) ih

/-- For every monotone TM `M` and dataset `X`, `tmDatasetProb M X ≤ 1`. -/
theorem tmDatasetProb_le_one (M : MonotoneTM) (X : List (List Bool)) : tmDatasetProb M X ≤ 1 := by
  induction X with
  | nil => exact le_rfl
  | cons x X ih =>
    rw [tmDatasetProb_cons]
    exact (mul_le_of_le_one_left (tmDatasetProb_nonneg M X)
      (solomonoffSemimeasure_le_one M x)).trans ih

/-- `tmDatasetProb M X` is strictly positive iff `solomonoffSemimeasure M x > 0` for every sequence
`x ∈ X`. -/
theorem tmDatasetProb_pos_iff {M : MonotoneTM} {X : List (List Bool)} :
    0 < tmDatasetProb M X ↔ ∀ x ∈ X, 0 < solomonoffSemimeasure M x := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [tmDatasetProb_cons, List.forall_mem_cons]
    refine ⟨fun h ↦ ?_, fun ⟨hx, hX⟩ ↦ mul_pos hx (ih.mpr hX)⟩
    have hx : 0 < solomonoffSemimeasure M x := by
      rcases (solomonoffSemimeasure_nonneg M x).eq_or_lt with h0 | hpos
      · exfalso; rw [← h0, zero_mul] at h; exact lt_irrefl 0 h
      · exact hpos
    have hX : 0 < tmDatasetProb M X := by
      rcases (tmDatasetProb_nonneg M X).eq_or_lt with h0 | hpos
      · exfalso; rw [← h0, mul_zero] at h; exact lt_irrefl 0 h
      · exact hpos
    exact ⟨hx, ih.mp hX⟩

private lemma isLeftCE_tmDatasetProb_of_isLeftCE {α : Type*} [Primcodable α]
    (U : α → MonotoneTM)
    (hU : Computability.IsLeftCE (fun p : α × List Bool ↦ solomonoffSemimeasure (U p.1) p.2))
    (X : List (List Bool)) :
    Computability.IsLeftCE (fun a : α ↦ tmDatasetProb (U a) X) := by
  induction X with
  | nil =>
    simpa [tmDatasetProb_nil] using (Computability.isLeftCEReal_ratCast 1).isLeftCE_const
  | cons x X ih =>
    have hx : Computability.IsLeftCE (fun a : α ↦ solomonoffSemimeasure (U a) x) :=
      hU.comp (Computable.id.pair (Computable.const x))
    refine (isLeftCE_mul_of_nonneg hx ih (fun a ↦ solomonoffSemimeasure_nonneg (U a) x)
      (fun a ↦ tmDatasetProb_nonneg (U a) X)).of_eq fun ⟨a, q⟩ ↦ ?_
    simp [tmDatasetProb_cons]

/-- HSI dataset probability $P_\Eta(X) := \sum_{j \in \mathbb{N}} \Eta(U_j) P_{U_j}(X)$. -/
@[nolint defsWithUnderscore]
noncomputable def hsiDatasetProb (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool)) : ℝ :=
  ∑' j : ℕ, η j * tmDatasetProb (U j) X

/-- Definitional unfolding of `hsiDatasetProb`. -/
lemma hsiDatasetProb_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool)) :
    hsiDatasetProb U η X = ∑' j : ℕ, η j * tmDatasetProb (U j) X := by rfl

/-- Explicit product-over-dataset expansion of `hsiDatasetProb`. -/
theorem hsiDatasetProb_eq_tsum_prod (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool)) :
    hsiDatasetProb U η X = ∑' j : ℕ, η j * (X.map (solomonoffSemimeasure (U j))).prod := by rfl

/-- On the empty dataset `[]`, `hsiDatasetProb U η [] = ∑' j : ℕ, η j`. -/
@[simp, grind =] theorem hsiDatasetProb_nil (U : ℕ → MonotoneTM) (η : ℕ → ℝ) :
    hsiDatasetProb U η [] = ∑' j : ℕ, η j := by
  simp [hsiDatasetProb_def]

/-- On a singleton dataset `[x]`, `hsiDatasetProb U η [x] = hsiPrior U η x`. -/
@[simp, grind =] theorem hsiDatasetProb_singleton (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (x : List Bool) : hsiDatasetProb U η [x] = hsiPrior U η x := by
  simp [hsiDatasetProb_def, hsiPrior_def]

/-- Order-independence (exchangeability) of HSI dataset probability under dataset permutations
`X₁.Perm X₂`. -/
theorem hsiDatasetProb_perm (U : ℕ → MonotoneTM) (η : ℕ → ℝ) {X₁ X₂ : List (List Bool)}
    (h : X₁.Perm X₂) : hsiDatasetProb U η X₁ = hsiDatasetProb U η X₂ := by
  refine tsum_congr fun j ↦ ?_
  rw [tmDatasetProb_perm (U j) h]

/-- For any mixture weight `η` and dataset `X`, the series defining `hsiDatasetProb U η X` is
summable. -/
theorem summable_hsiDatasetProb (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (X : List (List Bool)) : Summable (fun j : ℕ ↦ η j * tmDatasetProb (U j) X) :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (hη.nonneg j) (tmDatasetProb_nonneg (U j) X))
    (fun j ↦ mul_le_of_le_one_right (hη.nonneg j) (tmDatasetProb_le_one (U j) X))
    hη.summable

/-- For nonnegative hyperprior weights `η`, `hsiDatasetProb U η X` is nonnegative. -/
theorem hsiDatasetProb_nonneg (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ j : ℕ, 0 ≤ η j)
    (X : List (List Bool)) : 0 ≤ hsiDatasetProb U η X :=
  tsum_nonneg fun j ↦ mul_nonneg (hη j) (tmDatasetProb_nonneg (U j) X)

/-- For any mixture weight `η` and dataset `X`, `hsiDatasetProb U η X ≤ 1`. -/
theorem hsiDatasetProb_le_one (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (X : List (List Bool)) : hsiDatasetProb U η X ≤ 1 :=
  (((summable_hsiDatasetProb U hη X).tsum_le_tsum
    (fun j ↦ mul_le_of_le_one_right (hη.nonneg j) (tmDatasetProb_le_one (U j) X))
    hη.summable).trans hη.tsum_le_one)

/-- Dataset-conditioned hyperprior $\Eta(U_i \mid X) := \Eta(U_i) \prod_{x \in X} P_{U_i}(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def condHyperpriorDataset (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (i : ℕ) : ℝ :=
  η i * tmDatasetProb (U i) X

/-- Definitional unfolding of `condHyperpriorDataset`. -/
lemma condHyperpriorDataset_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool)) (i : ℕ) :
    condHyperpriorDataset U η X i = η i * tmDatasetProb (U i) X := by rfl

/-- Explicit product expansion of `condHyperpriorDataset`. -/
theorem condHyperpriorDataset_eq_mul_prod (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (i : ℕ) :
    condHyperpriorDataset U η X i = η i * (X.map (solomonoffSemimeasure (U i))).prod := by rfl

/-- Conditioning on the empty dataset `[]` leaves the hyperprior weight unchanged. -/
@[simp, grind =] theorem condHyperpriorDataset_nil (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (i : ℕ) :
    condHyperpriorDataset U η [] i = η i := by
  simp [condHyperpriorDataset_def]

/-- Conditioning on a singleton dataset `[x]` agrees with `condHyperpriorSeq U η x`. -/
@[simp, grind =] theorem condHyperpriorDataset_singleton (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (x : List Bool) (i : ℕ) : condHyperpriorDataset U η [x] i = condHyperpriorSeq U η x i := by
  simp [condHyperpriorDataset_def, condHyperpriorSeq_def]

/-- Conditioning sequentially on `X₁ ++ X₂` factors as conditioning on `X₁` followed by multiplying
by `tmDatasetProb (U i) X₂`. -/
theorem condHyperpriorDataset_append (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X₁ X₂ : List (List Bool))
    (i : ℕ) :
    condHyperpriorDataset U η (X₁ ++ X₂) i =
      condHyperpriorDataset U η X₁ i * tmDatasetProb (U i) X₂ := by
  rw [condHyperpriorDataset_def, condHyperpriorDataset_def, tmDatasetProb_append, mul_assoc]

/-- For nonnegative hyperprior weights `η`, `condHyperpriorDataset U η X i` is nonnegative. -/
theorem condHyperpriorDataset_nonneg (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (X : List (List Bool)) (i : ℕ) : 0 ≤ condHyperpriorDataset U η X i :=
  mul_nonneg (hη i) (tmDatasetProb_nonneg (U i) X)

/-- Conditioning on a dataset `X` does not increase nonnegative hyperprior weights:
$\Eta(U_i \mid X) \le \Eta(U_i)$. -/
theorem condHyperpriorDataset_le (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : ∀ i : ℕ, 0 ≤ η i)
    (X : List (List Bool)) (i : ℕ) : condHyperpriorDataset U η X i ≤ η i :=
  mul_le_of_le_one_right (hη i) (tmDatasetProb_le_one (U i) X)

/-- For any mixture weight `η`, `condHyperpriorDataset U η X` is summable over `i : ℕ`. -/
theorem summable_condHyperpriorDataset (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (X : List (List Bool)) : Summable (condHyperpriorDataset U η X) :=
  summable_hsiDatasetProb U hη X

/-- The sum of the dataset-conditioned hyperprior weights equals `hsiDatasetProb U η X`:
$P_\Eta(X) = \sum_{i \in \mathbb{N}} \Eta(U_i \mid X)$. -/
theorem tsum_condHyperpriorDataset_eq_hsiDatasetProb (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) : (∑' i : ℕ, condHyperpriorDataset U η X i) = hsiDatasetProb U η X := by
  rfl

/-- If `0 < η i` and `U i` assigns positive Solomonoff semimeasure to every sequence `x ∈ X`, then
the dataset-conditioned hyperprior weight `condHyperpriorDataset U η X i` is strictly positive. -/
theorem condHyperpriorDataset_pos {U : ℕ → MonotoneTM} {η : ℕ → ℝ} {X : List (List Bool)} {i : ℕ}
    (hη : 0 < η i) (hU : ∀ x ∈ X, 0 < solomonoffSemimeasure (U i) x) :
    0 < condHyperpriorDataset U η X i :=
  mul_pos hη (tmDatasetProb_pos_iff.mpr hU)

/-- When `(i, x) ↦ solomonoffSemimeasure (U i) x` is uniformly left-c.e. and `η` is a nonnegative
left-c.e. weight function, the dataset-conditioned hyperprior `condHyperpriorDataset U η X` is
left-c.e. for every dataset `X`. -/
theorem isLeftCE_condHyperpriorDataset {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : Computability.IsLeftCE (fun p : ℕ × List Bool ↦ solomonoffSemimeasure (U p.1) p.2))
    (hη : Computability.IsLeftCE η) (hη0 : ∀ i : ℕ, 0 ≤ η i) (X : List (List Bool)) :
    Computability.IsLeftCE (condHyperpriorDataset U η X) :=
  isLeftCE_mul_of_nonneg hη (isLeftCE_tmDatasetProb_of_isLeftCE U hU X) hη0
    (fun i ↦ tmDatasetProb_nonneg (U i) X)

/-- Unnormalized dataset-conditioned HSI prior for extrapolating a new sequence `x` from a dataset
`X`: $P_\Eta(x \mid X) := \sum_{j \in \mathbb{N}} \Eta(U_j \mid X) P_{U_j}(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def hsiCondPriorDataset (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) : ℝ :=
  ∑' j : ℕ, condHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x

/-- Definitional unfolding of `hsiCondPriorDataset`. -/
lemma hsiCondPriorDataset_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) : hsiCondPriorDataset U η X x =
      ∑' j : ℕ, condHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x := by rfl

/-- On the empty dataset `[]`, `hsiCondPriorDataset U η []` reduces to `hsiPrior U η`. -/
@[simp, grind =] theorem hsiCondPriorDataset_nil (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (x : List Bool) : hsiCondPriorDataset U η [] x = hsiPrior U η x := by
  simp [hsiCondPriorDataset_def, hsiPrior_def]

/-- On a singleton dataset `[x]`, `hsiCondPriorDataset U η [x] y` agrees with
`hsiCondPriorSeq U η x y`. -/
@[simp, grind =] theorem hsiCondPriorDataset_singleton (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (x y : List Bool) : hsiCondPriorDataset U η [x] y = hsiCondPriorSeq U η x y := by
  simp [hsiCondPriorDataset_def, hsiCondPriorSeq_def]

/-- At the empty string `[]`, `hsiCondPriorDataset U η X [] = hsiDatasetProb U η X`. -/
@[simp, grind =] theorem hsiCondPriorDataset_nil_right (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) : hsiCondPriorDataset U η X [] = hsiDatasetProb U η X := by
  simp [hsiCondPriorDataset_def, tsum_condHyperpriorDataset_eq_hsiDatasetProb]

/-- `hsiCondPriorDataset U η X x` equals the joint dataset probability
`hsiDatasetProb U η (X ++ [x])`. -/
theorem hsiCondPriorDataset_eq_hsiDatasetProb_append (U : ℕ → MonotoneTM) (η : ℕ → ℝ)
    (X : List (List Bool)) (x : List Bool) :
    hsiCondPriorDataset U η X x = hsiDatasetProb U η (X ++ [x]) := by
  refine tsum_congr fun j ↦ ?_
  rw [condHyperpriorDataset_def, tmDatasetProb_append, tmDatasetProb_singleton, mul_assoc]

/-- For any mixture weight `η` and dataset `X`, the series defining `hsiCondPriorDataset U η X x`
is summable. -/
theorem summable_hsiCondPriorDataset (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (X : List (List Bool)) (x : List Bool) :
    Summable (fun j : ℕ ↦ condHyperpriorDataset U η X j * solomonoffSemimeasure (U j) x) :=
  (summable_hsiDatasetProb U hη (X ++ [x])).congr fun j ↦ by
    rw [condHyperpriorDataset_def, tmDatasetProb_append, tmDatasetProb_singleton, mul_assoc]

/-- For any mixture weight `η` and dataset `X`, `hsiCondPriorDataset U η X` is a semimeasure. -/
theorem isSemimeasure_hsiCondPriorDataset (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (X : List (List Bool)) : IsSemimeasure (hsiCondPriorDataset U η X) := by
  refine ⟨fun x ↦ tsum_nonneg fun j ↦ mul_nonneg (condHyperpriorDataset_nonneg U hη.nonneg X j)
    (solomonoffSemimeasure_nonneg (U j) x), ?_, fun x ↦ ?_⟩
  · rw [hsiCondPriorDataset_nil_right]; exact hsiDatasetProb_le_one U hη X
  · have hsf := summable_hsiCondPriorDataset U hη X (x ++ [false])
    have hst := summable_hsiCondPriorDataset U hη X (x ++ [true])
    rw [hsiCondPriorDataset_def, hsiCondPriorDataset_def, ← hsf.tsum_add hst]
    exact (hsf.add hst).tsum_le_tsum
      (fun j ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (solomonoffSemimeasure_step_le (U j) x)
          (condHyperpriorDataset_nonneg U hη.nonneg X j))
      (summable_hsiCondPriorDataset U hη X x)

/-- Whenever `(j, x) ↦ solomonoffSemimeasure (U j) x` is uniformly left-c.e. and `η` is a mixture
weight, the dataset-conditioned HSI prior `hsiCondPriorDataset U η X` is an enumerable semimeasure
for every dataset `X`. -/
theorem isEnumerableSemimeasure_hsiCondPriorDataset {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : Computability.IsLeftCE (fun p : ℕ × List Bool ↦ solomonoffSemimeasure (U p.1) p.2))
    (hη : IsMixtureWeight η) (X : List (List Bool)) :
    IsEnumerableSemimeasure (hsiCondPriorDataset U η X) := by
  refine ⟨isSemimeasure_hsiCondPriorDataset U hη X, ?_⟩
  have hcond : Computability.IsLeftCE (fun p : ℕ × List Bool ↦ condHyperpriorDataset U η X p.1) :=
    (isLeftCE_condHyperpriorDataset hU hη.isLeftCE hη.nonneg X).comp Computable.fst
  exact isLeftCE_tsum_of_nonneg
    (isLeftCE_mul_of_nonneg hcond hU
      (fun p ↦ condHyperpriorDataset_nonneg U hη.nonneg X p.1)
      (fun p ↦ solomonoffSemimeasure_nonneg (U p.1) p.2))
    (fun j x ↦ mul_nonneg (condHyperpriorDataset_nonneg U hη.nonneg X j)
      (solomonoffSemimeasure_nonneg (U j) x))
    (summable_hsiCondPriorDataset U hη X)

/-- For any machine enumeration `U : ℕ → MonotoneTM` of surjective TMs whose Solomonoff semimeasures
are uniformly left-c.e. and any mixture weight `η`, the dataset-conditioned hyperprior
`condHyperpriorDataset U η X` is a valid mixture weight for every dataset `X`. -/
theorem isMixtureWeight_condHyperpriorDataset {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : Computability.IsLeftCE (fun p : ℕ × List Bool ↦ solomonoffSemimeasure (U p.1) p.2))
    (hsurj : ∀ i : ℕ, IsSurjectiveTM (U i)) (hη : IsMixtureWeight η) (X : List (List Bool)) :
    IsMixtureWeight (condHyperpriorDataset U η X) :=
  ⟨isLeftCE_condHyperpriorDataset hU hη.isLeftCE hη.nonneg X,
    fun i ↦ condHyperpriorDataset_pos (hη.pos i)
      (fun x _ ↦ isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp (hsurj i) x),
    summable_condHyperpriorDataset U hη X,
    (tsum_condHyperpriorDataset_eq_hsiDatasetProb U η X).trans_le (hsiDatasetProb_le_one U hη X)⟩

private lemma isLeftCE_ite_nat {p : ℕ → Prop} [DecidablePred p] {f g : ℕ → ℝ}
    (hp : ComputablePred p) (hf : Computability.IsLeftCE f) (hg : Computability.IsLeftCE g) :
    Computability.IsLeftCE (fun n ↦ if p n then f n else g n) := by
  have hp_pair : ComputablePred (fun x : ℕ × ℚ ↦ p x.1) := by
    rcases hp with ⟨_, hp_comp⟩
    exact ⟨inferInstance, hp_comp.comp Computable.fst⟩
  have h1 : REPred (fun x : ℕ × ℚ ↦ p x.1 ∧ (x.2 : ℝ) < f x.1) := hp_pair.to_re.and hf
  have h2 : REPred (fun x : ℕ × ℚ ↦ ¬ p x.1 ∧ (x.2 : ℝ) < g x.1) := hp_pair.not.to_re.and hg
  refine (h1.or h2).of_eq fun ⟨n, q⟩ ↦ ?_
  by_cases h : p n <;> simp [h]

/-- Whenever `U : ℕ → MonotoneTM` contains all UTMs (`ContainsAllUTMs U`) and `η` is a mixture
weight, the dataset-conditioned HSI prior `hsiCondPriorDataset U η X` belongs to
`universalMixtureClassNonempty` for every finite dataset `X`, without assuming surjectivity of
non-universal machines in `U`. -/
theorem hsiCondPriorDataset_mem_universalMixtureClassNonempty {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) (X : List (List Bool)) :
    hsiCondPriorDataset U η X ∈ universalMixtureClassNonempty := by
  have henum := isEnumerableSemimeasure_hsiCondPriorDataset hU.1.2 hη X
  rw [mem_universalMixtureClassNonempty_iff_normalizeRoot henum]
  have hcan_sol : canonicalUniversalMixture ∈ solomonoffPriorClass := by
    rw [solomonoffPriorClass_eq_universalMixtureClassNonempty]
    exact subset_universalMixtureClassNonempty mem_universalMixtureClass_canonicalUniversalMixture
  rcases hcan_sol with ⟨_, V, hV, hV_eq⟩
  obtain ⟨j₀, hj₀⟩ := hU.2 V hV
  have hj₀_can : EqOnNonempty (solomonoffSemimeasure (U j₀)) canonicalUniversalMixture :=
    hj₀.trans hV_eq.symm
  have hsurj₀ : IsSurjectiveTM (U j₀) := by
    rw [isSurjectiveTM_iff_solomonoffSemimeasure_pos]
    intro x
    by_cases hx : x = []
    · subst hx; simp
    · rw [hj₀ x hx]
      exact isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp hV.isOptimalTM.isSurjectiveTM x
  have hc₀_pos : 0 < condHyperpriorDataset U η X j₀ :=
    condHyperpriorDataset_pos (hη.pos j₀)
      (fun x _ ↦ isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp hsurj₀ x)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc₀_pos (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hδ_lt_c₀ : (((2 : ℚ)⁻¹ ^ (k + 1) : ℚ) : ℝ) < condHyperpriorDataset U η X j₀ := by
    push_cast
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)).trans_lt hk
  set δ : ℚ := (2 : ℚ)⁻¹ ^ (k + 1)
  have hδ_pos : (0 : ℚ) < δ := pow_pos (by norm_num) (k + 1)
  have hδ_lt_one : δ < 1 := by
    change (2 : ℚ)⁻¹ ^ (k + 1) < 1
    rw [pow_succ']
    have hle : (2 : ℚ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith
  have h1δ_pos : (0 : ℚ) < 1 - δ := sub_pos.mpr hδ_lt_one
  have h1δ_posR : (0 : ℝ) < ((1 - δ : ℚ) : ℝ) := Rat.cast_pos.mpr h1δ_pos
  have h1δ_inv_pos : (0 : ℚ) < (1 - δ)⁻¹ := inv_pos.mpr h1δ_pos
  let c : ℕ → ℝ := condHyperpriorDataset U η X
  let w_raw : ℕ → ℝ := fun j ↦ if j = j₀ then c j - (δ : ℝ) else c j
  let w_rem : ℕ → ℝ := fun j ↦ (((1 - δ)⁻¹ : ℚ) : ℝ) * w_raw j
  have hw_raw_nonneg : ∀ j : ℕ, 0 ≤ w_raw j := by
    intro j; dsimp only [w_raw]
    split_ifs with h
    · subst h; exact sub_nonneg.mpr hδ_lt_c₀.le
    · exact condHyperpriorDataset_nonneg U hη.nonneg X j
  have hw_rem_nonneg : ∀ j : ℕ, 0 ≤ w_rem j := fun j ↦
    mul_nonneg (Rat.cast_nonneg.mpr h1δ_inv_pos.le) (hw_raw_nonneg j)
  have hc_sum : Summable c := summable_condHyperpriorDataset U hη X
  have hw_raw_eq : w_raw = fun j ↦ c j - if j = j₀ then (δ : ℝ) else 0 := by
    funext j; dsimp only [w_raw]; split_ifs <;> ring
  have hw_raw_sum : Summable w_raw := by
    rw [hw_raw_eq]; exact hc_sum.sub (hasSum_ite_eq j₀ (δ : ℝ)).summable
  have hw_rem_sum : Summable w_rem := hw_raw_sum.mul_left _
  have hw_rem_tsum_le : (∑' j : ℕ, w_rem j) ≤ 1 := by
    have hraw_le : (∑' j : ℕ, w_raw j) ≤ ((1 - δ : ℚ) : ℝ) := by
      rw [hw_raw_eq, hc_sum.tsum_sub (hasSum_ite_eq j₀ (δ : ℝ)).summable,
        (hasSum_ite_eq j₀ (δ : ℝ)).tsum_eq, Rat.cast_sub, Rat.cast_one]
      have htsum : (∑' j : ℕ, c j) ≤ 1 :=
        (tsum_condHyperpriorDataset_eq_hsiDatasetProb U η X).trans_le (hsiDatasetProb_le_one U hη X)
      linarith
    calc (∑' j : ℕ, w_rem j) = (((1 - δ)⁻¹ : ℚ) : ℝ) * (∑' j : ℕ, w_raw j) := tsum_mul_left
      _ ≤ (((1 - δ)⁻¹ : ℚ) : ℝ) * ((1 - δ : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_left hraw_le (Rat.cast_nonneg.mpr h1δ_inv_pos.le)
      _ = 1 := by rw [Rat.cast_inv, inv_mul_cancel₀ h1δ_posR.ne']
  have hw_rem_ce : Computability.IsLeftCE w_rem := by
    have hc_ce : Computability.IsLeftCE c :=
      isLeftCE_condHyperpriorDataset hU.1.2 hη.isLeftCE hη.nonneg X
    have hsub_ce : Computability.IsLeftCE (fun j : ℕ ↦ c j - (δ : ℝ)) := by
      have hadd := hc_ce.add (Computability.isLeftCEReal_ratCast (-δ)).isLeftCE_const
      refine hadd.of_eq fun ⟨j, q⟩ ↦ ?_
      simp [sub_eq_add_neg]
    have heq_pred : ComputablePred (fun j : ℕ ↦ j = j₀) :=
      (Primrec.eq.comp Primrec.id (Primrec.const j₀)).computablePred
    have hw_raw_ce : Computability.IsLeftCE w_raw := isLeftCE_ite_nat heq_pred hsub_ce hc_ce
    exact isLeftCE_mul_of_nonneg
      (Computability.isLeftCEReal_ratCast (1 - δ)⁻¹).isLeftCE_const hw_raw_ce
      (fun _ ↦ Rat.cast_nonneg.mpr h1δ_inv_pos.le) hw_raw_nonneg
  let μ_rem : List Bool → ℝ := fun x ↦ ∑' j : ℕ, w_rem j * solomonoffSemimeasure (U j) x
  have hμ_rem_summable : ∀ x : List Bool, Summable (fun j : ℕ ↦
      w_rem j * solomonoffSemimeasure (U j) x) := fun x ↦
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hw_rem_nonneg j) (solomonoffSemimeasure_nonneg (U j) x))
      (fun j ↦ mul_le_of_le_one_right (hw_rem_nonneg j) (solomonoffSemimeasure_le_one (U j) x))
      hw_rem_sum
  have hμ_rem_enum : IsEnumerableSemimeasure μ_rem := by
    refine ⟨⟨fun x ↦ tsum_nonneg fun j ↦
        mul_nonneg (hw_rem_nonneg j) (solomonoffSemimeasure_nonneg (U j) x), ?_, fun x ↦ ?_⟩, ?_⟩
    · simp only [μ_rem, solomonoffSemimeasure_nil, mul_one]; exact hw_rem_tsum_le
    · dsimp only [μ_rem]
      rw [← (hμ_rem_summable (x ++ [false])).tsum_add (hμ_rem_summable (x ++ [true]))]
      refine ((hμ_rem_summable (x ++ [false])).add (hμ_rem_summable (x ++ [true]))).tsum_le_tsum
        (fun j ↦ ?_) (hμ_rem_summable x)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (solomonoffSemimeasure_step_le (U j) x) (hw_rem_nonneg j)
    · exact isLeftCE_tsum_of_nonneg
        (isLeftCE_mul_of_nonneg (hw_rem_ce.comp Computable.fst) hU.1.2
          (fun p ↦ hw_rem_nonneg p.1) (fun p ↦ solomonoffSemimeasure_nonneg (U p.1) p.2))
        (fun j x ↦ mul_nonneg (hw_rem_nonneg j) (solomonoffSemimeasure_nonneg (U j) x))
        hμ_rem_summable
  obtain ⟨e, he⟩ := isUniversalSemimeasureEnum_enumSemimeasure.2 μ_rem hμ_rem_enum
  refine ⟨canonicalUMEnum (Nat.pair e k), isUniversalMixtureEnum_canonicalUMEnum.2.1 _, ?_⟩
  intro x hx
  rw [canonicalUMEnum_def, Nat.unpair_pair, he, ← hj₀_can x hx]
  have hraw_mul_sum : Summable (fun j : ℕ ↦ w_raw j * solomonoffSemimeasure (U j) x) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hw_raw_nonneg j) (solomonoffSemimeasure_nonneg (U j) x))
      (fun j ↦ mul_le_of_le_one_right (hw_raw_nonneg j) (solomonoffSemimeasure_le_one (U j) x))
      hw_raw_sum
  have h1δ_mul :
      ((1 - δ : ℚ) : ℝ) * μ_rem x = ∑' j : ℕ, w_raw j * solomonoffSemimeasure (U j) x := by
    dsimp only [μ_rem, w_rem]
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [← mul_assoc, ← mul_assoc, Rat.cast_inv, mul_inv_cancel₀ h1δ_posR.ne', one_mul]
  change hsiCondPriorDataset U η X x =
    ((1 - δ : ℚ) : ℝ) * μ_rem x + (δ : ℝ) * solomonoffSemimeasure (U j₀) x
  rw [h1δ_mul, ← (hasSum_ite_eq j₀ ((δ : ℝ) * solomonoffSemimeasure (U j₀) x)).tsum_eq,
    ← hraw_mul_sum.tsum_add (hasSum_ite_eq j₀ ((δ : ℝ) * solomonoffSemimeasure (U j₀) x)).summable,
    hsiCondPriorDataset_def]
  refine tsum_congr fun j ↦ ?_
  dsimp only [w_raw, c]
  split_ifs with h
  · subst h; ring
  · ring

/-- Whenever `U : ℕ → MonotoneTM` contains all UTMs and `η` is a mixture weight, the
dataset-conditioned HSI prior `hsiCondPriorDataset U η X` belongs to `hsiPriorClassOf U`. -/
theorem hsiCondPriorDataset_mem_hsiPriorClassOf {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) (X : List (List Bool)) :
    hsiCondPriorDataset U η X ∈ hsiPriorClassOf U := by
  rw [hsiPriorClassOf_eq_universalMixtureClassNonempty hU]
  exact hsiCondPriorDataset_mem_universalMixtureClassNonempty hU hη X

/-- Whenever `U : ℕ → MonotoneTM` contains all UTMs and `η` is a mixture weight, the
dataset-conditioned HSI prior `hsiCondPriorDataset U η X` belongs to `solomonoffPriorClass`. -/
theorem hsiCondPriorDataset_mem_solomonoffPriorClass {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) (X : List (List Bool)) :
    hsiCondPriorDataset U η X ∈ solomonoffPriorClass := by
  rw [solomonoffPriorClass_eq_universalMixtureClassNonempty]
  exact hsiCondPriorDataset_mem_universalMixtureClassNonempty hU hη X

/-- Whenever `U : ℕ → MonotoneTM` contains all UTMs (`ContainsAllUTMs U`) and `η` is a mixture
weight, the dataset-conditioned HSI prior `hsiCondPriorDataset U η X` is equivalent on nonempty
strings to the Solomonoff prior $P_V$ of some universal Turing machine `V`. -/
theorem exists_utm_eqOnNonempty_hsiCondPriorDataset {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) (X : List (List Bool)) :
    ∃ V : MonotoneTM, IsUniversalByAdjunction V ∧
      EqOnNonempty (hsiCondPriorDataset U η X) (solomonoffSemimeasure V) := by
  rcases hsiCondPriorDataset_mem_solomonoffPriorClass hU hη X with ⟨_, V, hV, heq⟩
  exact ⟨V, hV, heq⟩

/-- Non-vacuous instantiation of `exists_utm_eqOnNonempty_hsiCondPriorDataset` on the canonical
enumeration `enumMonotoneTM` of all monotone Turing machines (including non-surjective machines). -/
theorem exists_utm_eqOnNonempty_hsiCondPriorDataset_enumMonotoneTM {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (X : List (List Bool)) :
    ∃ V : MonotoneTM, IsUniversalByAdjunction V ∧
      EqOnNonempty (hsiCondPriorDataset enumMonotoneTM η X) (solomonoffSemimeasure V) :=
  exists_utm_eqOnNonempty_hsiCondPriorDataset containsAllUTMs_enumMonotoneTM hη X


/-- Normalized predictive distribution $P_{\Eta(\cdot \mid X)}(x) := P_\Eta(x \mid X) / P_\Eta(X)$
for a new sequence `x` given dataset `X`. -/
@[nolint defsWithUnderscore]
noncomputable def hsiPredictiveProb (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) : ℝ :=
  hsiCondPriorDataset U η X x / hsiDatasetProb U η X

/-- Definitional unfolding of `hsiPredictiveProb`. -/
lemma hsiPredictiveProb_def (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) :
    hsiPredictiveProb U η X x = hsiCondPriorDataset U η X x / hsiDatasetProb U η X := by rfl

/-- `hsiPredictiveProb U η X x` is the ratio of joint dataset probabilities
$P_\Eta(X \mathbin{+\!+} [x]) / P_\Eta(X)$. -/
theorem hsiPredictiveProb_eq_div_append (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (x : List Bool) :
    hsiPredictiveProb U η X x = hsiDatasetProb U η (X ++ [x]) / hsiDatasetProb U η X := by
  rw [hsiPredictiveProb_def, hsiCondPriorDataset_eq_hsiDatasetProb_append]

private lemma list_take_succ_getD {α : Type*} (X : List α) (default : α) {i : ℕ}
    (hi : i < X.length) : X.take (i + 1) = X.take i ++ [X.getD i default] := by
  rw [List.take_succ_eq_append_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- Sequential predictive chain rule for HSI: the product of the normalized conditional predictions
$\prod_{i < |X|} P_{\Eta(\cdot \mid X_{< i})}(x_i)$ telescopes to $P_\Eta(X) / P_\Eta([])$. -/
theorem prod_hsiPredictiveProb_eq_div (U : ℕ → MonotoneTM) (η : ℕ → ℝ) (X : List (List Bool))
    (hpos : ∀ i ≤ X.length, 0 < hsiDatasetProb U η (X.take i)) :
    (∏ i ∈ Finset.range X.length, hsiPredictiveProb U η (X.take i) (X.getD i [])) =
      hsiDatasetProb U η X / hsiDatasetProb U η [] := by
  suffices ∀ k ≤ X.length,
      (∏ i ∈ Finset.range k, hsiPredictiveProb U η (X.take i) (X.getD i [])) =
        hsiDatasetProb U η (X.take k) / hsiDatasetProb U η [] by
    simpa [List.take_length] using this X.length le_rfl
  intro k hk
  induction k with
  | zero =>
    have h0 : hsiDatasetProb U η [] ≠ 0 := by simpa using (hpos 0 (Nat.zero_le _)).ne'
    rw [Finset.prod_range_zero, List.take_zero, div_self h0]
  | succ k ih =>
    have hk_lt : k < X.length := Nat.lt_of_succ_le hk
    rw [Finset.prod_range_succ, ih hk_lt.le, hsiPredictiveProb_eq_div_append,
      ← list_take_succ_getD X [] hk_lt, div_mul_div_cancel₀' (hpos k hk_lt.le).ne']

/-- When the hyperprior weights sum to `1` ($\sum_j \Eta(U_j) = 1$), the sequential product of
normalized predictive probabilities equals $P_\Eta(X)$. -/
theorem prod_hsiPredictiveProb_eq_hsiDatasetProb (U : ℕ → MonotoneTM) {η : ℕ → ℝ}
    (hη : (∑' j : ℕ, η j) = 1) (X : List (List Bool))
    (hpos : ∀ i ≤ X.length, 0 < hsiDatasetProb U η (X.take i)) :
    (∏ i ∈ Finset.range X.length, hsiPredictiveProb U η (X.take i) (X.getD i [])) =
      hsiDatasetProb U η X := by
  rw [prod_hsiPredictiveProb_eq_div U η X hpos, hsiDatasetProb_nil, hη, div_one]

/-! ### Section 3.3: Excess Error Bound, Footnote 3 Analysis, and Average Error (Equations 7–8) -/

/-- For every machine index `j₀ : ℕ` and mixture weight `η`, the HSI dataset probability dominates
the `j₀`-th component contribution: $\Eta(U_{j_0}) P_{U_{j_0}}(X) \le P_\Eta(X)$. -/
theorem hsiDatasetProb_ge_of_mem_domain (U : ℕ → MonotoneTM) {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    (X : List (List Bool)) (j₀ : ℕ) :
    η j₀ * tmDatasetProb (U j₀) X ≤ hsiDatasetProb U η X := by
  rw [hsiDatasetProb_def]
  simpa using (summable_hsiDatasetProb U hη X).sum_le_tsum {j₀}
    fun j _ ↦ mul_nonneg (hη.nonneg j) (tmDatasetProb_nonneg (U j) X)

/-- Strict lower bound $P_\Eta(X) > \Eta(U_{j_0}) P_{U_{j_0}}(X)$ whenever at least one distinct
machine $U_{j_1}$ ($j_1 \ne j_0$) in the hyperprior assigns positive probability to $X$. -/
theorem hsiDatasetProb_gt_of_mem_domain {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    {X : List (List Bool)} {j₀ j₁ : ℕ} (hne : j₁ ≠ j₀)
    (hpos₁ : 0 < tmDatasetProb (U j₁) X) :
    η j₀ * tmDatasetProb (U j₀) X < hsiDatasetProb U η X := by
  rw [hsiDatasetProb_def]
  have hpair := (summable_hsiDatasetProb U hη X).sum_le_tsum {j₀, j₁}
    fun j _ ↦ mul_nonneg (hη.nonneg j) (tmDatasetProb_nonneg (U j) X)
  rw [Finset.sum_pair hne.symm] at hpair
  have hterm₁ : 0 < η j₁ * tmDatasetProb (U j₁) X := mul_pos (hη.pos j₁) hpos₁
  linarith

/-- Strict likelihood ratio bound $P_\Eta(X) / P_{U_{j_0}}(X) > \Eta(U_{j_0})$ when $U_{j_0}$ is in
the hyperprior domain and some distinct $U_{j_1}$ assigns positive probability to $X$. -/
theorem hsiDatasetProb_div_gt_of_mem_domain {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {X : List (List Bool)} {j₀ j₁ : ℕ} (hne : j₁ ≠ j₀)
    (hpos₀ : 0 < tmDatasetProb (U j₀) X) (hpos₁ : 0 < tmDatasetProb (U j₁) X) :
    η j₀ < hsiDatasetProb U η X / tmDatasetProb (U j₀) X :=
  (lt_div_iff₀ hpos₀).mpr (hsiDatasetProb_gt_of_mem_domain hη hne hpos₁)

/-- Strict lower bound $P_\Eta(X) > \Eta(U_{j_0}) P_{U_{j_0}}(X)$ for any hyperprior domain `U`
containing all UTMs (`ContainsAllUTMs U`) and any machine index `j₀ : ℕ`, with no auxiliary index
binder needed. -/
theorem hsiDatasetProb_gt_of_containsAllUTMs {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) (X : List (List Bool)) (j₀ : ℕ) :
    η j₀ * tmDatasetProb (U j₀) X < hsiDatasetProb U η X := by
  obtain ⟨j₁, hne, hsurj₁⟩ := exists_ne_isSurjectiveTM_of_containsAllUTMs hU j₀
  exact hsiDatasetProb_gt_of_mem_domain hη hne
    (dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM hsurj₁ X)

/-- **HSI dataset excess log-loss bound**: when the dataset generator $U_{j_0}$ appears in the
hyperprior domain and some distinct $U_{j_1}$ also assigns positive probability to $X$,
$-\log_2(P_\Eta(X) / P_{U_{j_0}}(X)) < -\log_2 \Eta(U_{j_0})$. -/
theorem hsi_excess_log_loss_lt {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    {X : List (List Bool)} {j₀ j₁ : ℕ} (hne : j₁ ≠ j₀)
    (hpos₀ : 0 < tmDatasetProb (U j₀) X) (hpos₁ : 0 < tmDatasetProb (U j₁) X) :
    -Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb (U j₀) X) < -Real.logb 2 (η j₀) :=
  neg_lt_neg (Real.logb_lt_logb one_lt_two (hη.pos j₀)
    (hsiDatasetProb_div_gt_of_mem_domain hη hne hpos₀ hpos₁))

/-- **HSI dataset excess log-loss bound (Equation 7, UTM-containing domain form)**: for any domain
`U` containing all UTMs (`ContainsAllUTMs U`), mixture weight `η`, and machine index `j₀ : ℕ` with
$P_{U_{j_0}}(X) > 0$, $-\log_2(P_\Eta(X) / P_{U_{j_0}}(X)) < -\log_2 \Eta(U_{j_0})$. -/
theorem hsi_excess_log_loss_lt_of_containsAllUTMs {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) {X : List (List Bool)} {j₀ : ℕ}
    (hpos₀ : 0 < tmDatasetProb (U j₀) X) :
    -Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb (U j₀) X) < -Real.logb 2 (η j₀) := by
  obtain ⟨j₁, hne, hsurj₁⟩ := exists_ne_isSurjectiveTM_of_containsAllUTMs hU j₀
  exact hsi_excess_log_loss_lt hη hne hpos₀
    (dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM hsurj₁ X)

/-- Prefix-emulation dataset probability lower bound (Footnote 3 analysis): if $U_0$ emulates $M$
via a prefix program $p$ so that $P_{U_0}(x) \ge 2^{-\ell(p)} P_M(x)$ for every $x \in X$, then
$P_{U_0}(X) \ge (2^{-\ell(p)})^{|X|} P_M(X)$. -/
theorem tmDatasetProb_ge_pow_of_prefix_bound {U₀ M : MonotoneTM} {p : List Bool}
    {X : List (List Bool)}
    (hp : ∀ x ∈ X, (2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure M x ≤ solomonoffSemimeasure U₀ x) :
    ((2 : ℝ)⁻¹ ^ p.length) ^ X.length * tmDatasetProb M X ≤ tmDatasetProb U₀ X := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.length_cons, pow_succ', tmDatasetProb_cons, tmDatasetProb_cons]
    have hx := hp x List.mem_cons_self
    have hX := ih (fun y hy ↦ hp y (List.mem_cons_of_mem x hy))
    calc (2 : ℝ)⁻¹ ^ p.length * ((2 : ℝ)⁻¹ ^ p.length) ^ X.length *
          (solomonoffSemimeasure M x * tmDatasetProb M X)
        = ((2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure M x) *
            (((2 : ℝ)⁻¹ ^ p.length) ^ X.length * tmDatasetProb M X) := by ring
      _ ≤ solomonoffSemimeasure U₀ x * tmDatasetProb U₀ X :=
          mul_le_mul hx hX (mul_nonneg (by positivity) (tmDatasetProb_nonneg M X))
            (solomonoffSemimeasure_nonneg U₀ x)

/-- Sharp prefix-encoded excess log-loss bound (repaired Footnote 3 statement): if $M$ is emulated
on $U_{j_0}$ with prefix $p$, then the excess log-loss of $P_\Eta(X)$ relative to $P_M(X)$ is
strictly bounded by $-\log_2 \Eta(U_{j_0}) + |X| \cdot \ell(p)$. -/
theorem hsi_excess_log_loss_lt_of_prefix_bound {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {M : MonotoneTM} {p : List Bool} {X : List (List Bool)}
    {j₀ j₁ : ℕ} (hne : j₁ ≠ j₀)
    (hp : ∀ x ∈ X,
      (2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x)
    (hposM : 0 < tmDatasetProb M X) (hpos₁ : 0 < tmDatasetProb (U j₁) X) :
    -Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb M X) <
      -Real.logb 2 (η j₀) + (X.length : ℝ) * (p.length : ℝ) := by
  have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ p.length) ^ X.length := by positivity
  have hle₀ := tmDatasetProb_ge_pow_of_prefix_bound hp
  have hgt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle₀ (hη.nonneg j₀))
    (hsiDatasetProb_gt_of_mem_domain hη hne hpos₁)
  have hdiv : η j₀ * ((2 : ℝ)⁻¹ ^ p.length) ^ X.length <
      hsiDatasetProb U η X / tmDatasetProb M X := by
    rw [lt_div_iff₀ hposM]; linarith
  have hlog := neg_lt_neg
    (Real.logb_lt_logb one_lt_two (mul_pos (hη.pos j₀) hpow_pos) hdiv)
  have hlog_pow : Real.logb 2 (((2 : ℝ)⁻¹ ^ p.length) ^ X.length) =
      -((X.length : ℝ) * (p.length : ℝ)) := by
    rw [← pow_mul, inv_pow, Real.logb_inv, ← Real.rpow_natCast,
      Real.logb_rpow zero_lt_two one_lt_two.ne', Nat.cast_mul, mul_comm]
  rw [Real.logb_mul (hη.pos j₀).ne' hpow_pos.ne', hlog_pow] at hlog
  linarith

/-- Sharp prefix-encoded excess log-loss bound (repaired Footnote 3, UTM-containing domain form):
if `U` contains all UTMs and $U_{j_0}$ emulates $M$ with prefix $p$, then the excess log-loss of
$P_\Eta(X)$ relative to $P_M(X)$ is strictly bounded by $-\log_2 \Eta(U_{j_0}) + |X| \cdot \ell(p)$.
-/
theorem hsi_excess_log_loss_lt_of_prefix_bound_of_containsAllUTMs {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) {M : MonotoneTM} {p : List Bool}
    {X : List (List Bool)} {j₀ : ℕ}
    (hp : EmulatesWithPrefix (U j₀) M p) (hposM : 0 < tmDatasetProb M X) :
    -Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb M X) <
      -Real.logb 2 (η j₀) + (X.length : ℝ) * (p.length : ℝ) := by
  obtain ⟨j₁, hne, hsurj₁⟩ := exists_ne_isSurjectiveTM_of_containsAllUTMs hU j₀
  exact hsi_excess_log_loss_lt_of_prefix_bound hη hne
    (fun x _ ↦ two_inv_pow_mul_solomonoffSemimeasure_le_of_emulatesWithPrefix hp x) hposM
    (dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM hsurj₁ X)

/-- The benchmark dataset $X_n := (\text{``0''}, \dots, \text{``0''})$ consisting of $n$ copies of
the 1-bit string `[false]`. -/
@[nolint defsWithUnderscore] def zeroDataset (n : ℕ) : List (List Bool) :=
  List.replicate n [false]

/-- Definitional unfolding of `zeroDataset`. -/
lemma zeroDataset_def (n : ℕ) : zeroDataset n = List.replicate n [false] := by rfl

/-- The length of `zeroDataset n` is `n`. -/
@[simp, grind =] theorem length_zeroDataset (n : ℕ) : (zeroDataset n).length = n :=
  List.length_replicate

/-- For any monotone TM `M`,
`tmDatasetProb M (zeroDataset n) = (solomonoffSemimeasure M [false]) ^ n`. -/
@[simp] theorem tmDatasetProb_zeroDataset (M : MonotoneTM) (n : ℕ) :
    tmDatasetProb M (zeroDataset n) = (solomonoffSemimeasure M [false]) ^ n := by
  simp [tmDatasetProb_def M, zeroDataset_def]

/-- The all-zeroes monotone Turing machine `allZeroesTM` ($U_0$) assigns probability `1` to
`zeroDataset n` for every `n : ℕ`. -/
theorem tmDatasetProb_allZeroesTM_zeroDataset (n : ℕ) :
    tmDatasetProb allZeroesTM (zeroDataset n) = 1 := by
  have h1 : solomonoffSemimeasure allZeroesTM [false] = 1 :=
    solomonoffSemimeasure_allZeroesTM_replicate 1
  rw [tmDatasetProb_zeroDataset, h1, one_pow]

/-- Any monotone TM `M` that assigns positive probability to `[true]` must assign probability
strictly less than `1` to `[false]`. -/
theorem solomonoffSemimeasure_false_lt_one_of_true_pos {M : MonotoneTM}
    (h : 0 < solomonoffSemimeasure M [true]) : solomonoffSemimeasure M [false] < 1 := by
  have hstep := solomonoffSemimeasure_step_le M []
  simp only [List.nil_append, solomonoffSemimeasure_nil] at hstep
  linarith

/-- **Footnote 3 counterexample convergence**: if every machine $U_j$ in the hyperprior domain
assigns positive probability to `[true]` (which holds for every universal, optimal, or surjective
monotone TM), then $P_\Eta(\mathrm{zeroDataset}\ n) \to 0$ as $n \to \infty$. -/
theorem tendsto_hsiDatasetProb_zeroDataset_zero {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (hsurj : ∀ j : ℕ, 0 < solomonoffSemimeasure (U j) [true]) :
    Filter.Tendsto (fun n : ℕ ↦ hsiDatasetProb U η (zeroDataset n)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ∑' j : ℕ, η j * tmDatasetProb (U j) (zeroDataset n))
      Filter.atTop (nhds (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hη.summable (fun j ↦ ?_)
      (Filter.Eventually.of_forall fun n j ↦ ?_)
    · simp only [tmDatasetProb_zeroDataset]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (solomonoffSemimeasure_nonneg (U j) [false])
        (solomonoffSemimeasure_false_lt_one_of_true_pos (hsurj j))).const_mul (η j)
    · rw [Real.norm_of_nonneg (mul_nonneg (hη.nonneg j) (tmDatasetProb_nonneg (U j) _))]
      exact mul_le_of_le_one_right (hη.nonneg j) (tmDatasetProb_le_one (U j) _)
  simpa [hsiDatasetProb_def] using hlim

/-- **Refutation of a dataset-size-independent Footnote 3 bound**: when every $U_j$ in the
hyperprior domain assigns positive probability to `[true]` and the true generator is `allZeroesTM`
($U_0$, which is outside the domain), no positive constant $c > 0$ can lower-bound the likelihood
ratio $P_\Eta(X) / P_{U_0}(X)$ across all datasets $X$. -/
theorem exists_not_hsi_footnote3_bound_of_all_surjective {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (hsurj : ∀ j : ℕ, 0 < solomonoffSemimeasure (U j) [true])
    {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧
      hsiDatasetProb U η (zeroDataset n) / tmDatasetProb allZeroesTM (zeroDataset n) < c := by
  have htend := tendsto_hsiDatasetProb_zeroDataset_zero hη hsurj
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hc))
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  rw [tmDatasetProb_allZeroesTM_zeroDataset, div_one]
  exact hN (N + 1) (Nat.le_succ N)

/-- Every UTM in `canonicalUTMEnum` emulates `allZeroesTM` via some finite prefix program `p`. -/
theorem exists_emulatesWithPrefix_canonicalUTMEnum_allZeroesTM (j : ℕ) :
    ∃ p : List Bool, EmulatesWithPrefix (canonicalUTMEnum j) allZeroesTM p := by
  obtain ⟨p, hp, -⟩ := two_inv_pow_mul_lt_solomonoffSemimeasure_of_isUniversalByAdjunction
    (isUniversalByAdjunction_canonicalUTMEnum j) allZeroesTM
  exact ⟨p, hp⟩

/-- **Concrete UTM-only refutation of Footnote 3 (`arXiv:2608.01005v1`, Section 3.3)**: on the
canonical UTM-only hyperprior domain `canonicalUTMEnum` (which satisfies `ContainsAllUTMs` and
consists entirely of strict Wood UTMs), for every mixture weight `η`, every UTM index `j₀ : ℕ`,
and every prefix `p : List Bool`, there exists a nonempty dataset `zeroDataset n` violating the
Footnote 3 dataset-size-independent bound $P_\Eta(X) / P_{U_\mu}(X) > 2^{-\ell(p)} \Eta(U_{j_0})$
for `allZeroesTM` (in both likelihood-ratio and log-loss forms). -/
theorem not_hsi_footnote3_bound_canonicalUTMEnum {η : ℕ → ℝ} (hη : IsMixtureWeight η) (j₀ : ℕ)
    (p : List Bool) :
    ∃ n : ℕ, 0 < n ∧
      0 < hsiDatasetProb canonicalUTMEnum η (zeroDataset n) ∧
      hsiDatasetProb canonicalUTMEnum η (zeroDataset n) /
          tmDatasetProb allZeroesTM (zeroDataset n) <
        (2 : ℝ)⁻¹ ^ p.length * η j₀ ∧
      -Real.logb 2 ((2 : ℝ)⁻¹ ^ p.length * η j₀) <
        -Real.logb 2 (hsiDatasetProb canonicalUTMEnum η (zeroDataset n) /
          tmDatasetProb allZeroesTM (zeroDataset n)) := by
  have hsurj : ∀ j : ℕ, 0 < solomonoffSemimeasure (canonicalUTMEnum j) [true] := fun j ↦
    isSurjectiveTM_iff_solomonoffSemimeasure_pos.mp
      (isUniversalByAdjunction_canonicalUTMEnum j).isOptimalTM.isSurjectiveTM [true]
  have hc : (0 : ℝ) < (2 : ℝ)⁻¹ ^ p.length * η j₀ := mul_pos (by positivity) (hη.pos j₀)
  obtain ⟨n, hn_pos, hlt⟩ :=
    exists_not_hsi_footnote3_bound_of_all_surjective hη hsurj hc
  have hprob_pos : 0 < hsiDatasetProb canonicalUTMEnum η (zeroDataset n) := by
    have h0 : 0 < tmDatasetProb (canonicalUTMEnum 0) (zeroDataset n) :=
      dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM
        (isUniversalByAdjunction_canonicalUTMEnum 0).isOptimalTM.isSurjectiveTM (zeroDataset n)
    exact (mul_pos (hη.pos 0) h0).trans_le
      (hsiDatasetProb_ge_of_mem_domain canonicalUTMEnum hη (zeroDataset n) 0)
  have hratio_pos :
      0 < hsiDatasetProb canonicalUTMEnum η (zeroDataset n) /
        tmDatasetProb allZeroesTM (zeroDataset n) := by
    rw [tmDatasetProb_allZeroesTM_zeroDataset, div_one]; exact hprob_pos
  exact ⟨n, hn_pos, hprob_pos, hlt,
    neg_lt_neg (Real.logb_lt_logb one_lt_two hratio_pos hlt)⟩

/-- Joint witness of Footnote 3 refutation on `canonicalUTMEnum`: for every mixture weight `η` and
UTM index `j₀ : ℕ`, there exists an actual prefix encoding `p` of `allZeroesTM` on
`canonicalUTMEnum j₀` together with a nonempty dataset `zeroDataset n` violating the Footnote 3
dataset-size-independent bound $P_\Eta(X) / P_{U_\mu}(X) > 2^{-\ell(p)} \Eta(U_{j_0})$. -/
theorem exists_emulatesWithPrefix_and_not_hsi_footnote3_bound_canonicalUTMEnum {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) (j₀ : ℕ) :
    ∃ p : List Bool, EmulatesWithPrefix (canonicalUTMEnum j₀) allZeroesTM p ∧
      ∃ n : ℕ, 0 < n ∧
        0 < hsiDatasetProb canonicalUTMEnum η (zeroDataset n) ∧
        hsiDatasetProb canonicalUTMEnum η (zeroDataset n) /
            tmDatasetProb allZeroesTM (zeroDataset n) <
          (2 : ℝ)⁻¹ ^ p.length * η j₀ ∧
        -Real.logb 2 ((2 : ℝ)⁻¹ ^ p.length * η j₀) <
          -Real.logb 2 (hsiDatasetProb canonicalUTMEnum η (zeroDataset n) /
            tmDatasetProb allZeroesTM (zeroDataset n)) := by
  obtain ⟨p, hp⟩ := exists_emulatesWithPrefix_canonicalUTMEnum_allZeroesTM j₀
  exact ⟨p, hp, not_hsi_footnote3_bound_canonicalUTMEnum hη j₀ p⟩

/-- **HSI average excess log-loss bound**: for any nonempty dataset `X ≠ []` generated by $U_{j_0}$
in the hyperprior domain (with some distinct $U_{j_1}$ also assigning positive probability to $X$),
the per-sample excess log-loss is strictly less than $-\log_2 \Eta(U_{j_0}) / |X|$. -/
theorem hsi_average_excess_log_loss_lt {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hη : IsMixtureWeight η)
    {X : List (List Bool)} (hX : X ≠ []) {j₀ j₁ : ℕ} (hne : j₁ ≠ j₀)
    (hpos₀ : 0 < tmDatasetProb (U j₀) X) (hpos₁ : 0 < tmDatasetProb (U j₁) X) :
    (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb (U j₀) X)) / (X.length : ℝ) <
      (-Real.logb 2 (η j₀)) / (X.length : ℝ) :=
  div_lt_div_of_pos_right (hsi_excess_log_loss_lt hη hne hpos₀ hpos₁)
    (Nat.cast_pos.mpr (List.length_pos_iff.mpr hX))

/-- **HSI average excess log-loss bound (Equation 8, UTM-containing domain form)**: for any domain
`U` containing all UTMs (`ContainsAllUTMs U`), mixture weight `η`, nonempty dataset `X ≠ []`, and
machine index `j₀ : ℕ` with $P_{U_{j_0}}(X) > 0$,
$-\log_2(P_\Eta(X) / P_{U_{j_0}}(X)) / |X| < -\log_2 \Eta(U_{j_0}) / |X|$. -/
theorem hsi_average_excess_log_loss_lt_of_containsAllUTMs {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η) {X : List (List Bool)} (hX : X ≠ [])
    {j₀ : ℕ} (hpos₀ : 0 < tmDatasetProb (U j₀) X) :
    (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb (U j₀) X)) / (X.length : ℝ) <
      (-Real.logb 2 (η j₀)) / (X.length : ℝ) :=
  div_lt_div_of_pos_right (hsi_excess_log_loss_lt_of_containsAllUTMs hU hη hpos₀)
    (Nat.cast_pos.mpr (List.length_pos_iff.mpr hX))

/-- Sharp prefix-encoded average excess log-loss bound (repaired Footnote 3 + Equation 8):
if `M` satisfies `(2 : ℝ)⁻¹ ^ p.length * P_M(x) ≤ P_{U_{j₀}}(x)` for all `x ∈ X` and `X ≠ []`,
then the per-sample excess log-loss is strictly bounded by
$-\log_2 \Eta(U_{j_0}) / |X| + \ell(p)$. -/
theorem hsi_average_excess_log_loss_lt_of_prefix_bound {U : ℕ → MonotoneTM} {η : ℕ → ℝ}
    (hη : IsMixtureWeight η) {M : MonotoneTM} {p : List Bool} {X : List (List Bool)}
    (hX : X ≠ []) {j₀ j₁ : ℕ} (hne : j₁ ≠ j₀)
    (hp : ∀ x ∈ X,
      (2 : ℝ)⁻¹ ^ p.length * solomonoffSemimeasure M x ≤ solomonoffSemimeasure (U j₀) x)
    (hposM : 0 < tmDatasetProb M X) (hpos₁ : 0 < tmDatasetProb (U j₁) X) :
    (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb M X)) / (X.length : ℝ) <
      (-Real.logb 2 (η j₀)) / (X.length : ℝ) + (p.length : ℝ) := by
  have hlen : (0 : ℝ) < (X.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hX)
  have hlt := div_lt_div_of_pos_right
    (hsi_excess_log_loss_lt_of_prefix_bound hη hne hp hposM hpos₁) hlen
  rwa [add_div, mul_div_cancel_left₀ _ hlen.ne'] at hlt

/-- Sharp prefix-encoded average excess log-loss bound (repaired Footnote 3 + Equation 8,
UTM-containing domain form): if `U` contains all UTMs, $U_{j_0}$ emulates $M$ with prefix $p$,
and `X ≠ []`, then the per-sample excess log-loss is strictly bounded by
$-\log_2 \Eta(U_{j_0}) / |X| + \ell(p)$. -/
theorem hsi_average_excess_log_loss_lt_of_prefix_bound_of_containsAllUTMs
    {U : ℕ → MonotoneTM} {η : ℕ → ℝ} (hU : ContainsAllUTMs U) (hη : IsMixtureWeight η)
    {M : MonotoneTM} {p : List Bool} {X : List (List Bool)} (hX : X ≠ []) {j₀ : ℕ}
    (hp : EmulatesWithPrefix (U j₀) M p) (hposM : 0 < tmDatasetProb M X) :
    (-Real.logb 2 (hsiDatasetProb U η X / tmDatasetProb M X)) / (X.length : ℝ) <
      (-Real.logb 2 (η j₀)) / (X.length : ℝ) + (p.length : ℝ) := by
  obtain ⟨j₁, hne, hsurj₁⟩ := exists_ne_isSurjectiveTM_of_containsAllUTMs hU j₀
  exact hsi_average_excess_log_loss_lt_of_prefix_bound hη hX hne
    (fun x _ ↦ two_inv_pow_mul_solomonoffSemimeasure_le_of_emulatesWithPrefix hp x) hposM
    (dataset_prod_solomonoffSemimeasure_pos_of_isSurjectiveTM hsurj₁ X)

/-- As the dataset size $n \to \infty$, the upper bound $-\log_2 c / n$ on HSI's average excess
log-loss converges to $0$. -/
theorem tendsto_hsi_average_error_bound_zero (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (-Real.logb 2 c) / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end Papers.arxiv_2608_01005

