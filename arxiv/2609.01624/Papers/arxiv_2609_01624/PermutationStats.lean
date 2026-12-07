module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Permutation Tests for Hyper-Rich Club Curves

This module formalizes the statistical hypothesis tests for hyper-rich club curves under standard
Lean axioms:

- The one-sample empirical upper-tail $p$-value comparing a single observed connectivity statistic
  against a finite null-model sample, together with its $[0, 1]$ range and boundary
  characterizations.
- The two-sample difference-of-means permutation test over $\binom{n_1 + n_2}{n_1}$ subset splits
  of the pooled observations, bridged directly to `ProbabilityTheory.randomizationPValue` under
  `DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))`, yielding exact finite-sample Type-I error control
  under i.i.d. and exchangeable null laws and $+1$-adjusted Monte Carlo approximations via
  `ProbabilityTheory.monteCarloPValue`.
- The exact $(1, n_2)$ collapse $(1 + \sum_{i=1}^{n_2} [x_{2, i} \ge x_1]) / (n_2 + 1)$,
  finite-sample non-equivalence with both the uncorrected one-sample fraction and Fisher's
  one-sample sign-flip randomization test, and uniform $O(1 / (n_2 + 1))$ convergence recovering
  the one-sample statistic as $n_2 \to \infty$.

## Main declarations

- `Papers.arxiv_2609_01624.oneSamplePValue`, `Papers.arxiv_2609_01624.oneSamplePValue_mem_Icc`,
  `Papers.arxiv_2609_01624.oneSamplePValue_eq_zero_iff`,
  `Papers.arxiv_2609_01624.oneSamplePValue_eq_one_iff`.
- `Papers.arxiv_2609_01624.sampleMean`, `Papers.arxiv_2609_01624.diffOfMeans`,
  `Papers.arxiv_2609_01624.poolSamples`, `Papers.arxiv_2609_01624.subsetDiffOfMeans`,
  `Papers.arxiv_2609_01624.twoSamplePermPValue`,
  `Papers.arxiv_2609_01624.negPermDiffOfMeans`,
  `Papers.arxiv_2609_01624.twoSamplePermPValue_eq_randomizationPValue`,
  `Papers.arxiv_2609_01624.measureReal_twoSamplePermPValue_pi_le`,
  `Papers.arxiv_2609_01624.measureReal_twoSamplePermPValue_prefixLaw_le`,
  `Papers.arxiv_2609_01624.twoSampleMonteCarloPValue`.
- `Papers.arxiv_2609_01624.subsetDiffOfMeans_poolSamples_singleton`,
  `Papers.arxiv_2609_01624.singletonDiffFormula_le_iff`,
  `Papers.arxiv_2609_01624.twoSamplePermPValue_one_left`,
  `Papers.arxiv_2609_01624.oneSamplePValue_zero_and_twoSamplePermPValue_pos`,
  `Papers.arxiv_2609_01624.fisherSignFlipPValue`,
  `Papers.arxiv_2609_01624.exists_fisherSignFlipPValue_ne_twoSamplePermPValue`,
  `Papers.arxiv_2609_01624.twoSamplePermPValue_sub_oneSamplePValue`,
  `Papers.arxiv_2609_01624.abs_twoSamplePermPValue_sub_oneSamplePValue_le`,
  `Papers.arxiv_2609_01624.tendsto_twoSamplePermPValue_sub_oneSamplePValue`,
  `Papers.arxiv_2609_01624.tendsto_twoSamplePermPValue_iff_oneSamplePValue`.

## Source correspondence

Source: `arXiv:2609.01624v2`, Appendix A (`stats_V2.tex`).

- One-sample empirical fraction (`stats_V2.tex:4-15`): `oneSamplePValue`,
  `oneSamplePValue_eq_sum_ite`, `oneSamplePValue_mem_Icc`, `oneSamplePValue_eq_zero_iff`,
  `oneSamplePValue_eq_one_iff`.
- Non-equivalence with Fisher one-sample sign-flip permutation test (`stats_V2.tex:14-15`):
  `fisherSignFlipPValue`, `fisherSignFlipPValue_of_forall_lt`,
  `fisherSignFlipPValue_lt_twoSamplePermPValue`,
  `exists_fisherSignFlipPValue_ne_twoSamplePermPValue`,
  `randomizationPValue_signFlip_two_ne_twoSamplePermPValue`.
- Two-sample difference-of-means permutation test and Monte Carlo sampling (`stats_V2.tex:17-35`):
  `sampleMean`, `diffOfMeans`, `poolSamples`, `subsetDiffOfMeans`, `twoSamplePermPValue`,
  `twoSamplePermPValue_eq_randomizationPValue`, `measureReal_twoSamplePermPValue_pi_le`,
  `measureReal_twoSamplePermPValue_prefixLaw_le`, `twoSampleMonteCarloPValue`,
  `measureReal_prod_twoSampleMonteCarloPValue_pi_discrete_le`.
- Exact $(1, n_2)$ collapse and $n_2 \to \infty$ limit recovery (`stats_V2.tex:36-46`):
  `subsetDiffOfMeans_poolSamples_singleton`, `singletonDiffFormula_le_iff`,
  `twoSamplePermPValue_one_left`, `twoSamplePermPValue_sub_oneSamplePValue`,
  `abs_twoSamplePermPValue_sub_oneSamplePValue_le`,
  `tendsto_twoSamplePermPValue_sub_oneSamplePValue`,
  `tendsto_twoSamplePermPValue_iff_oneSamplePValue`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_01624

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### One-sample empirical upper-tail $p$-value -/

/-- One-sample empirical upper-tail $p$-value counting the fraction of null-model draws at least
as large as the observed connectivity value `obs`. -/
noncomputable def oneSamplePValue {n : ℕ} (obs : ℝ) (nullSample : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ obs ≤ nullSample i).card : ℝ) / (n : ℝ)

/-- Definitional equation for `oneSamplePValue`. -/
theorem oneSamplePValue_def {n : ℕ} (obs : ℝ) (nullSample : Fin n → ℝ) :
    oneSamplePValue obs nullSample =
      ((Finset.univ.filter fun i : Fin n ↦ obs ≤ nullSample i).card : ℝ) / (n : ℝ) := by rfl

/-- Indicator-sum representation of `oneSamplePValue`. -/
theorem oneSamplePValue_eq_sum_ite {n : ℕ} (obs : ℝ) (nullSample : Fin n → ℝ) :
    oneSamplePValue obs nullSample =
      (∑ i : Fin n, if obs ≤ nullSample i then (1 : ℝ) else 0) / (n : ℝ) := by
  rw [oneSamplePValue_def, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The one-sample empirical $p$-value is always nonnegative. -/
theorem oneSamplePValue_nonneg {n : ℕ} (obs : ℝ) (nullSample : Fin n → ℝ) :
    0 ≤ oneSamplePValue obs nullSample := by
  rw [oneSamplePValue_def]; positivity

/-- For a nonempty null sample (`0 < n`), `oneSamplePValue` is at most `1`. -/
theorem oneSamplePValue_le_one {n : ℕ} (hn : 0 < n) (obs : ℝ) (nullSample : Fin n → ℝ) :
    oneSamplePValue obs nullSample ≤ 1 := by
  rw [oneSamplePValue_def, div_le_one (Nat.cast_pos.mpr hn)]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ obs ≤ nullSample i).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ obs ≤ nullSample i)
  exact_mod_cast hcard

/-- For a nonempty null sample (`0 < n`), `oneSamplePValue` lies in `[0, 1]`. -/
theorem oneSamplePValue_mem_Icc {n : ℕ} (hn : 0 < n) (obs : ℝ) (nullSample : Fin n → ℝ) :
    0 ≤ oneSamplePValue obs nullSample ∧ oneSamplePValue obs nullSample ≤ 1 :=
  ⟨oneSamplePValue_nonneg obs nullSample, oneSamplePValue_le_one hn obs nullSample⟩

/-- For `0 < n`, `oneSamplePValue obs nullSample = 0` holds iff every null draw is strictly
smaller than `obs`. -/
theorem oneSamplePValue_eq_zero_iff {n : ℕ} (hn : 0 < n) (obs : ℝ) (nullSample : Fin n → ℝ) :
    oneSamplePValue obs nullSample = 0 ↔ ∀ i : Fin n, nullSample i < obs := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [oneSamplePValue_def, div_eq_zero_iff, or_iff_left hn_ne, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [not_le]

/-- For `0 < n`, `oneSamplePValue obs nullSample = 1` holds iff every null draw is at least `obs`.
-/
theorem oneSamplePValue_eq_one_iff {n : ℕ} (hn : 0 < n) (obs : ℝ) (nullSample : Fin n → ℝ) :
    oneSamplePValue obs nullSample = 1 ↔ ∀ i : Fin n, obs ≤ nullSample i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [oneSamplePValue_def, div_eq_one_iff_eq hn_ne, Nat.cast_inj]
  have hcard_iff :=
    Finset.card_eq_iff_eq_univ (Finset.univ.filter fun i : Fin n ↦ obs ≤ nullSample i)
  rw [Fintype.card_fin] at hcard_iff
  rw [hcard_iff, Finset.eq_univ_iff_forall]
  simp

/-! ### Sample means, pooled vectors, and two-sample difference-of-means permutation $p$-value -/

/-- Arithmetic mean $\overline{X} = \frac{1}{n} \sum_{i=0}^{n-1} X_i$ of a finite real sample. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i : Fin n, x i) / (n : ℝ)

/-- Definitional equation for `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (∑ i : Fin n, x i) / (n : ℝ) := by rfl

/-- Sample mean of a singleton vector `x : Fin 1 → ℝ` equals its unique entry `x 0`. -/
@[simp]
theorem sampleMean_one (x : Fin 1 → ℝ) : sampleMean x = x 0 := by simp [sampleMean_def]

/-- Observed difference-of-means test statistic $t_{\mathrm{obs}} = \overline{X_2} - \overline{X_1}$
comparing null sample `x₂` against baseline sample `x₁`. -/
noncomputable def diffOfMeans {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : ℝ :=
  sampleMean x₂ - sampleMean x₁

/-- Definitional equation for `diffOfMeans`. -/
theorem diffOfMeans_def {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    diffOfMeans x₁ x₂ = sampleMean x₂ - sampleMean x₁ := by rfl

/-- Pooled sample vector of length `n₁ + n₂` concatenating `x₁` and `x₂` via `Fin.addCases`. -/
def poolSamples {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : Fin (n₁ + n₂) → ℝ :=
  Fin.addCases x₁ x₂

/-- Definitional equation for `poolSamples`. -/
theorem poolSamples_def {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    poolSamples x₁ x₂ = Fin.addCases x₁ x₂ := by rfl

/-- Evaluating `poolSamples x₁ x₂` on the first `n₁` coordinates recovers `x₁`. -/
@[simp]
theorem poolSamples_castAdd {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (i : Fin n₁) :
    poolSamples x₁ x₂ (Fin.castAdd n₂ i) = x₁ i := by simp [poolSamples_def]

/-- Evaluating `poolSamples x₁ x₂` on the last `n₂` coordinates recovers `x₂`. -/
@[simp]
theorem poolSamples_natAdd {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (j : Fin n₂) :
    poolSamples x₁ x₂ (Fin.natAdd n₁ j) = x₂ j := by simp [poolSamples_def]

/-- Pooling the left and right slices of a combined vector `z : Fin (n₁ + n₂) → ℝ` recovers `z`. -/
@[simp]
theorem poolSamples_castAdd_natAdd {n₁ n₂ : ℕ} (z : Fin (n₁ + n₂) → ℝ) :
    poolSamples (fun i ↦ z (Fin.castAdd n₂ i)) (fun j ↦ z (Fin.natAdd n₁ j)) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Total sum $S = \sum_{k=0}^{n_1 + n_2 - 1} z_k$ of the pooled sample `poolSamples x₁ x₂`. -/
def pooledSum {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : ℝ :=
  ∑ k : Fin (n₁ + n₂), poolSamples x₁ x₂ k

/-- Definitional equation for `pooledSum`. -/
theorem pooledSum_def {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    pooledSum x₁ x₂ = ∑ k : Fin (n₁ + n₂), poolSamples x₁ x₂ k := by rfl

/-- `pooledSum x₁ x₂` splits into the sum of `x₁` plus the sum of `x₂`. -/
theorem pooledSum_eq_add {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    pooledSum x₁ x₂ = (∑ i : Fin n₁, x₁ i) + ∑ j : Fin n₂, x₂ j := by
  rw [pooledSum_def, Fin.sum_univ_add]; simp

/-- For a singleton baseline sample `x₁ : Fin 1 → ℝ`, `pooledSum x₁ x₂ = x₁ 0 + ∑ j, x₂ j`. -/
theorem pooledSum_one_left {n₂ : ℕ} (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) :
    pooledSum x₁ x₂ = x₁ 0 + ∑ j : Fin n₂, x₂ j := by
  rw [pooledSum_eq_add, Fin.sum_univ_one]

/-- Difference-of-means statistic for splitting a pooled vector `z : Fin m → ℝ` into a selected
first-sample index subset `S` and its complement `Sᶜ`:
$(\sum_{k \in S^c} z_k) / |S^c| - (\sum_{k \in S} z_k) / |S|$. -/
noncomputable def subsetDiffOfMeans {m : ℕ} (z : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ k ∈ Sᶜ, z k) / (Sᶜ.card : ℝ) - (∑ k ∈ S, z k) / (S.card : ℝ)

/-- Definitional equation for `subsetDiffOfMeans`. -/
theorem subsetDiffOfMeans_def {m : ℕ} (z : Fin m → ℝ) (S : Finset (Fin m)) :
    subsetDiffOfMeans z S =
      (∑ k ∈ Sᶜ, z k) / (Sᶜ.card : ℝ) - (∑ k ∈ S, z k) / (S.card : ℝ) := by rfl

/-- On any subset `S` of cardinality `n₁` in `Fin (n₁ + n₂)`, `subsetDiffOfMeans` has denominators
`n₂` and `n₁`. -/
theorem subsetDiffOfMeans_of_mem_powersetCard {n₁ n₂ : ℕ} (z : Fin (n₁ + n₂) → ℝ)
    {S : Finset (Fin (n₁ + n₂))}
    (hS : S ∈ (Finset.univ : Finset (Fin (n₁ + n₂))).powersetCard n₁) :
    subsetDiffOfMeans z S = (∑ k ∈ Sᶜ, z k) / (n₂ : ℝ) - (∑ k ∈ S, z k) / (n₁ : ℝ) := by
  have hcard : S.card = n₁ := (Finset.mem_powersetCard.mp hS).2
  have hcompl : Sᶜ.card = n₂ := by
    rw [Finset.card_compl, Fintype.card_fin, hcard, Nat.add_sub_cancel_left]
  rw [subsetDiffOfMeans_def, hcard, hcompl]

private lemma compl_image_castAdd (n₁ n₂ : ℕ) :
    ((Finset.univ : Finset (Fin n₁)).image (Fin.castAdd n₂))ᶜ =
      (Finset.univ : Finset (Fin n₂)).image (Fin.natAdd n₁) := by
  ext k
  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine ⟨fun h ↦ False.elim (h ⟨i, rfl⟩), fun ⟨j, hj⟩ ↦ ?_⟩
    have hval := congrArg Fin.val hj; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
  · refine ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ⟨i, hi⟩ ↦ ?_⟩
    have hval := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

/-- On the initial block `{0, ..., n₁ - 1}`, `subsetDiffOfMeans` recovers `diffOfMeans x₁ x₂`. -/
theorem subsetDiffOfMeans_initial {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    subsetDiffOfMeans (poolSamples x₁ x₂)
        ((Finset.univ : Finset (Fin n₁)).image (Fin.castAdd n₂)) = diffOfMeans x₁ x₂ := by
  have hinj₁ : Function.Injective (Fin.castAdd n₂ : Fin n₁ → Fin (n₁ + n₂)) :=
    Fin.castAdd_injective n₁ n₂
  have hinj₂ : Function.Injective (Fin.natAdd n₁ : Fin n₂ → Fin (n₁ + n₂)) :=
    Fin.natAdd_injective n₂ n₁
  have hmem : (Finset.univ : Finset (Fin n₁)).image (Fin.castAdd n₂) ∈
      (Finset.univ : Finset (Fin (n₁ + n₂))).powersetCard n₁ := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj₁, Finset.card_fin]⟩
  rw [subsetDiffOfMeans_of_mem_powersetCard _ hmem, compl_image_castAdd,
    Finset.sum_image (fun a _ b _ h ↦ hinj₂ h), Finset.sum_image (fun a _ b _ h ↦ hinj₁ h)]
  simp only [poolSamples_natAdd, poolSamples_castAdd, diffOfMeans_def, sampleMean_def]

/-- Two-sample difference-of-means permutation $p$-value over all $\binom{n_1 + n_2}{n_1}$ subsets
of size $n_1$ in `Fin (n₁ + n₂)`. -/
noncomputable def twoSamplePermPValue {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : ℝ :=
  (((Finset.univ.powersetCard n₁).filter fun S ↦
      subsetDiffOfMeans (poolSamples x₁ x₂) S ≤ diffOfMeans x₁ x₂).card : ℝ) /
    ((n₁ + n₂).choose n₁ : ℝ)

/-- Definitional equation for `twoSamplePermPValue`. -/
theorem twoSamplePermPValue_def {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    twoSamplePermPValue x₁ x₂ =
      (((Finset.univ.powersetCard n₁).filter fun S ↦
          subsetDiffOfMeans (poolSamples x₁ x₂) S ≤ diffOfMeans x₁ x₂).card : ℝ) /
        ((n₁ + n₂).choose n₁ : ℝ) := by rfl

/-- Because the original split achieves equality $t = t_{\mathrm{obs}}$, `twoSamplePermPValue` is at
least $\binom{n_1 + n_2}{n_1}^{-1}$. -/
theorem inv_choose_le_twoSamplePermPValue {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    (((n₁ + n₂).choose n₁ : ℝ))⁻¹ ≤ twoSamplePermPValue x₁ x₂ := by
  rw [twoSamplePermPValue_def, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hmem : (Finset.univ : Finset (Fin n₁)).image (Fin.castAdd n₂) ∈
      (Finset.univ.powersetCard n₁).filter (fun S ↦
        subsetDiffOfMeans (poolSamples x₁ x₂) S ≤ diffOfMeans x₁ x₂) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, (subsetDiffOfMeans_initial x₁ x₂).le⟩
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n₁ n₂), Finset.card_fin]
  exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩

/-- `twoSamplePermPValue` never exceeds `1`. -/
theorem twoSamplePermPValue_le_one {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    twoSamplePermPValue x₁ x₂ ≤ 1 := by
  have hpos : (0 : ℝ) < ((n₁ + n₂).choose n₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n₁ n₂))
  rw [twoSamplePermPValue_def, div_le_one hpos]
  have hcard :
      ((Finset.univ.powersetCard n₁).filter fun S ↦
        subsetDiffOfMeans (poolSamples x₁ x₂) S ≤ diffOfMeans x₁ x₂).card ≤
      (n₁ + n₂).choose n₁ := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powersetCard, Finset.card_fin]
  exact_mod_cast hcard

/-- `twoSamplePermPValue` lies in $[0, 1]$. -/
theorem twoSamplePermPValue_mem_Icc {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    0 ≤ twoSamplePermPValue x₁ x₂ ∧ twoSamplePermPValue x₁ x₂ ≤ 1 :=
  ⟨(inv_nonneg.mpr (Nat.cast_nonneg _)).trans (inv_choose_le_twoSamplePermPValue x₁ x₂),
    twoSamplePermPValue_le_one x₁ x₂⟩

/-! ### Canonical bridge to `ProbabilityTheory.randomizationPValue` and finite-sample validity -/

/-- Negated difference-of-means statistic $\overline{X_1} - \overline{X_2} = -t$ on a combined
sample vector `z : Fin (n₁ + n₂) → ℝ`, oriented so upper-tail randomization inequalities
$T(z) \le T(g \cdot z)$ correspond to $t(g \cdot z) \le t_{\mathrm{obs}}$. -/
noncomputable def negPermDiffOfMeans (n₁ n₂ : ℕ) (z : Fin (n₁ + n₂) → ℝ) : ℝ :=
  sampleMean (fun i : Fin n₁ ↦ z (Fin.castAdd n₂ i)) -
    sampleMean (fun j : Fin n₂ ↦ z (Fin.natAdd n₁ j))

/-- Definitional equation for `negPermDiffOfMeans`. -/
theorem negPermDiffOfMeans_def (n₁ n₂ : ℕ) (z : Fin (n₁ + n₂) → ℝ) :
    negPermDiffOfMeans n₁ n₂ z =
      sampleMean (fun i : Fin n₁ ↦ z (Fin.castAdd n₂ i)) -
        sampleMean (fun j : Fin n₂ ↦ z (Fin.natAdd n₁ j)) := by rfl

/-- Evaluating `negPermDiffOfMeans` on `poolSamples x₁ x₂` gives `- diffOfMeans x₁ x₂`. -/
@[simp]
theorem negPermDiffOfMeans_poolSamples {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    negPermDiffOfMeans n₁ n₂ (poolSamples x₁ x₂) = - diffOfMeans x₁ x₂ := by
  simp [negPermDiffOfMeans_def, diffOfMeans_def]

/-- `negPermDiffOfMeans n₁ n₂` is Borel-measurable on `Fin (n₁ + n₂) → ℝ`. -/
theorem measurable_negPermDiffOfMeans (n₁ n₂ : ℕ) : Measurable (negPermDiffOfMeans n₁ n₂) := by
  have h₁ : Measurable fun z : Fin (n₁ + n₂) → ℝ ↦
      sampleMean (fun i : Fin n₁ ↦ z (Fin.castAdd n₂ i)) := by
    simp only [sampleMean_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_pi_apply (Fin.castAdd n₂ i)).div_const _
  have h₂ : Measurable fun z : Fin (n₁ + n₂) → ℝ ↦
      sampleMean (fun j : Fin n₂ ↦ z (Fin.natAdd n₁ j)) := by
    simp only [sampleMean_def]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_pi_apply (Fin.natAdd n₁ j)).div_const _
  have heq : negPermDiffOfMeans n₁ n₂ = fun z ↦
      sampleMean (fun i : Fin n₁ ↦ z (Fin.castAdd n₂ i)) -
        sampleMean (fun j : Fin n₂ ↦ z (Fin.natAdd n₁ j)) :=
    funext (negPermDiffOfMeans_def n₁ n₂)
  rw [heq]; exact h₁.sub h₂

/-- Subset of `Fin (n₁ + n₂)` of cardinality `n₁` selected by the first `n₁` positions under a
domain-permutation action element `g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))`. -/
def permFirstSubset {n₁ n₂ : ℕ} (g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    Finset (Fin (n₁ + n₂)) :=
  (Finset.univ : Finset (Fin n₁)).image fun i ↦ (DomMulAct.mk.symm g) (Fin.castAdd n₂ i)

/-- Definitional equation for `permFirstSubset`. -/
theorem permFirstSubset_def {n₁ n₂ : ℕ} (g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    permFirstSubset g =
      (Finset.univ : Finset (Fin n₁)).image fun i ↦
        (DomMulAct.mk.symm g) (Fin.castAdd n₂ i) := by rfl

private lemma compl_permFirstSubset {n₁ n₂ : ℕ}
    (g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    (permFirstSubset g)ᶜ =
      (Finset.univ : Finset (Fin n₂)).image fun j ↦ (DomMulAct.mk.symm g) (Fin.natAdd n₁ j) := by
  ext k
  simp only [permFirstSubset_def, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hk
    obtain ⟨m, rfl⟩ := (DomMulAct.mk.symm g).surjective k
    by_cases hm : m.val < n₁
    · have hm_eq : Fin.castAdd n₂ ⟨m.val, hm⟩ = m := Fin.ext rfl
      exact False.elim (hk ⟨⟨m.val, hm⟩, by rw [hm_eq]⟩)
    · have hm_eq : Fin.natAdd n₁ ⟨m.val - n₁, by omega⟩ = m :=
        Fin.ext (by dsimp [Fin.natAdd]; omega)
      exact ⟨⟨m.val - n₁, by omega⟩, by rw [hm_eq]⟩
  · rintro ⟨j, rfl⟩ ⟨i, hi⟩
    have hval := congrArg Fin.val ((DomMulAct.mk.symm g).injective hi)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

/-- `permFirstSubset g` always belongs to `Finset.univ.powersetCard n₁`. -/
theorem permFirstSubset_mem_powersetCard {n₁ n₂ : ℕ}
    (g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    permFirstSubset g ∈ (Finset.univ : Finset (Fin (n₁ + n₂))).powersetCard n₁ := by
  rw [Finset.mem_powersetCard, permFirstSubset_def]
  have hinj : Function.Injective (fun i : Fin n₁ ↦ (DomMulAct.mk.symm g) (Fin.castAdd n₂ i)) :=
    (DomMulAct.mk.symm g).injective.comp (Fin.castAdd_injective n₁ n₂)
  exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective Finset.univ hinj,
    Finset.card_fin]⟩

/-- Acting on `z` by `g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))` transforms `negPermDiffOfMeans`
into `- subsetDiffOfMeans z (permFirstSubset g)`. -/
theorem negPermDiffOfMeans_smul_eq_neg_subsetDiffOfMeans {n₁ n₂ : ℕ}
    (z : Fin (n₁ + n₂) → ℝ) (g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    negPermDiffOfMeans n₁ n₂ (g • z) = - subsetDiffOfMeans z (permFirstSubset g) := by
  let σ := DomMulAct.mk.symm g
  have hinj₁ : Function.Injective (fun i : Fin n₁ ↦ σ (Fin.castAdd n₂ i)) :=
    σ.injective.comp (Fin.castAdd_injective n₁ n₂)
  have hinj₂ : Function.Injective (fun j : Fin n₂ ↦ σ (Fin.natAdd n₁ j)) :=
    σ.injective.comp (Fin.natAdd_injective n₂ n₁)
  rw [subsetDiffOfMeans_of_mem_powersetCard z (permFirstSubset_mem_powersetCard g),
    compl_permFirstSubset, Finset.sum_image (fun a _ b _ h ↦ hinj₂ h),
    permFirstSubset_def, Finset.sum_image (fun a _ b _ h ↦ hinj₁ h),
    negPermDiffOfMeans_def, sampleMean_def, sampleMean_def]
  change (∑ i : Fin n₁, z (σ (Fin.castAdd n₂ i))) / (n₁ : ℝ) -
      (∑ j : Fin n₂, z (σ (Fin.natAdd n₁ j))) / (n₂ : ℝ) = _
  ring

/-- Upper-tail comparison for `negPermDiffOfMeans` on `poolSamples x₁ x₂` is equivalent to the
lower-tail comparison `subsetDiffOfMeans (poolSamples x₁ x₂) (permFirstSubset g) ≤ diffOfMeans`. -/
theorem negPermDiffOfMeans_le_smul_iff {n₁ n₂ : ℕ}
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    negPermDiffOfMeans n₁ n₂ (poolSamples x₁ x₂) ≤
        negPermDiffOfMeans n₁ n₂ (g • poolSamples x₁ x₂) ↔
      subsetDiffOfMeans (poolSamples x₁ x₂) (permFirstSubset g) ≤ diffOfMeans x₁ x₂ := by
  rw [negPermDiffOfMeans_poolSamples, negPermDiffOfMeans_smul_eq_neg_subsetDiffOfMeans,
    neg_le_neg_iff]

private noncomputable def permFiberEquiv {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂)))
    (hS : S ∈ (Finset.univ : Finset (Fin (n₁ + n₂))).powersetCard n₁) :
    Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) ≃
      {g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) // permFirstSubset g = S} := by
  have hcard₁ : S.card = n₁ := (Finset.mem_powersetCard.mp hS).2
  have hcard₂ : Sᶜ.card = n₂ := by
    rw [Finset.card_compl, Fintype.card_fin, hcard₁, Nat.add_sub_cancel_left]
  let e₁ : Fin n₁ ≃ {k // k ∈ S} := (S.orderIsoOfFin hcard₁).toEquiv
  let e₂ : Fin n₂ ≃ {k // k ∈ Sᶜ} := (Sᶜ.orderIsoOfFin hcard₂).toEquiv
  let sumCompl : {k // k ∈ S} ⊕ {k // k ∈ Sᶜ} ≃ Fin (n₁ + n₂) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun k ↦
        if hk : k ∈ S then Sum.inl ⟨k, hk⟩ else Sum.inr ⟨k, Finset.mem_compl.mpr hk⟩
      left_inv := by
        rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · simp [hk]
        · simp [Finset.mem_compl.mp hk]
      right_inv := fun k ↦ by by_cases hk : k ∈ S <;> simp [hk] }
  let buildPerm : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) → Equiv.Perm (Fin (n₁ + n₂)) :=
    fun p ↦ finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (p.1.trans e₁) (p.2.trans e₂)).trans sumCompl)
  have hbuild_cast : ∀ p (i : Fin n₁), buildPerm p (Fin.castAdd n₂ i) = (e₁ (p.1 i)).val :=
    fun p i ↦ by simp [buildPerm, sumCompl]
  have hbuild_nat : ∀ p (j : Fin n₂), buildPerm p (Fin.natAdd n₁ j) = (e₂ (p.2 j)).val :=
    fun p j ↦ by simp [buildPerm, sumCompl]
  have hbuild_mem : ∀ p, permFirstSubset (DomMulAct.mk (buildPerm p)) = S := fun p ↦ by
    ext k
    simp only [permFirstSubset_def, Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_univ,
      true_and, hbuild_cast]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₁ (p.1 i)).property,
      fun hk ↦ ⟨p.1.symm (e₁.symm ⟨k, hk⟩), by simp⟩⟩
  refine Equiv.ofBijective (fun p ↦ ⟨DomMulAct.mk (buildPerm p), hbuild_mem p⟩) ⟨?_, ?_⟩
  · rintro ⟨τ₁, τ₂⟩ ⟨τ₁', τ₂'⟩ heq
    have hperm : buildPerm (τ₁, τ₂) = buildPerm (τ₁', τ₂') :=
      DomMulAct.mk.injective (Subtype.mk.inj heq)
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
    · have hi := congrFun (congrArg DFunLike.coe hperm) (Fin.castAdd n₂ i)
      rw [hbuild_cast, hbuild_cast] at hi; exact e₁.injective (Subtype.ext hi)
    · have hj := congrFun (congrArg DFunLike.coe hperm) (Fin.natAdd n₁ j)
      rw [hbuild_nat, hbuild_nat] at hj; exact e₂.injective (Subtype.ext hj)
  · rintro ⟨g, hg⟩
    let σ := DomMulAct.mk.symm g
    have hmem₁ : ∀ i : Fin n₁, σ (Fin.castAdd n₂ i) ∈ S := fun i ↦ by
      rw [← hg, permFirstSubset_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hmem₂ : ∀ j : Fin n₂, σ (Fin.natAdd n₁ j) ∈ Sᶜ := fun j ↦ by
      rw [← hg, compl_permFirstSubset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let f₁ : Fin n₁ → Fin n₁ := fun i ↦ e₁.symm ⟨σ (Fin.castAdd n₂ i), hmem₁ i⟩
    let f₂ : Fin n₂ → Fin n₂ := fun j ↦ e₂.symm ⟨σ (Fin.natAdd n₁ j), hmem₂ j⟩
    have hf₁ : Function.Injective f₁ := fun i₁ i₂ h ↦
      Fin.castAdd_injective n₁ n₂ (σ.injective (congrArg Subtype.val (e₁.symm.injective h)))
    have hf₂ : Function.Injective f₂ := fun j₁ j₂ h ↦
      Fin.natAdd_injective n₂ n₁ (σ.injective (congrArg Subtype.val (e₂.symm.injective h)))
    let τ₁ : Equiv.Perm (Fin n₁) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁)
    let τ₂ : Equiv.Perm (Fin n₂) := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂)
    refine ⟨(τ₁, τ₂), Subtype.ext (DomMulAct.mk.symm.injective ?_)⟩
    rw [Equiv.symm_apply_apply]; ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [hbuild_cast]; simp [τ₁, f₁, σ]
    · rw [hbuild_nat]; simp [τ₂, f₂, σ]

private lemma card_permFiber {n₁ n₂ : ℕ} {S : Finset (Fin (n₁ + n₂))}
    (hS : S ∈ (Finset.univ : Finset (Fin (n₁ + n₂))).powersetCard n₁) :
    (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) ↦
      permFirstSubset g = S).card = n₁.factorial * n₂.factorial := by
  have hcard :
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) ↦
        permFirstSubset g = S).card =
      Fintype.card {g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) // permFirstSubset g = S} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun g ↦ ⟨g.1, (Finset.mem_filter.mp g.2).2⟩
        invFun := fun g ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_congr (permFiberEquiv S hS).symm, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Exact equality bridging the subset-assignment two-sample permutation $p$-value
`twoSamplePermPValue x₁ x₂` to the canonical group-invariant randomization $p$-value
`ProbabilityTheory.randomizationPValue` under `DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))`. -/
theorem twoSamplePermPValue_eq_randomizationPValue {n₁ n₂ : ℕ}
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    twoSamplePermPValue x₁ x₂ =
      ProbabilityTheory.randomizationPValue
        (DomMulAct (Equiv.Perm (Fin (n₁ + n₂))))
        (negPermDiffOfMeans n₁ n₂) (poolSamples x₁ x₂) := by
  classical
  set P : Finset (Fin (n₁ + n₂)) → Prop := fun S ↦
    subsetDiffOfMeans (poolSamples x₁ x₂) S ≤ diffOfMeans x₁ x₂
  set validSubsets := (Finset.univ.powersetCard n₁).filter P
  have horbit :
      orbitGeCount (DomMulAct (Equiv.Perm (Fin (n₁ + n₂))))
        (negPermDiffOfMeans n₁ n₂) (poolSamples x₁ x₂) =
      validSubsets.card * (n₁.factorial * n₂.factorial) := by
    rw [orbitGeCount_def]
    have hbiUnion :
        (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) ↦
          negPermDiffOfMeans n₁ n₂ (poolSamples x₁ x₂) ≤
            negPermDiffOfMeans n₁ n₂ (g • poolSamples x₁ x₂)) =
        validSubsets.biUnion (fun S ↦
          Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) ↦
            permFirstSubset g = S) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        validSubsets, P, negPermDiffOfMeans_le_smul_iff]
      exact ⟨fun h ↦ ⟨permFirstSubset g, ⟨permFirstSubset_mem_powersetCard g, h⟩, rfl⟩,
        fun ⟨S, hS, hgS⟩ ↦ hgS ▸ hS.2⟩
    have hdisj : (validSubsets : Set (Finset (Fin (n₁ + n₂)))).PairwiseDisjoint
        (fun S ↦ Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) ↦
          permFirstSubset g = S) := fun S₁ _ S₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      exact fun g hg₁ hg₂ ↦
        hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hsum : ∀ S ∈ validSubsets,
        (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) ↦
          permFirstSubset g = S).card = n₁.factorial * n₂.factorial :=
      fun S hS ↦ card_permFiber (Finset.mem_filter.mp hS).1
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
  have hcardG :
      Fintype.card (DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) =
        (n₁ + n₂).choose n₁ * (n₁.factorial * n₂.factorial) := by
    rw [Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm, Fintype.card_fin]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₁ n₂)
    rw [Nat.add_sub_cancel_left] at hchoose; linarith
  have hfac_pos : (0 : ℝ) < (n₁.factorial : ℝ) * (n₂.factorial : ℝ) := by positivity
  rw [randomizationPValue_def, horbit, hcardG, twoSamplePermPValue_def]
  change (validSubsets.card : ℝ) / (((n₁ + n₂).choose n₁ : ℕ) : ℝ) =
    (((validSubsets.card * (n₁.factorial * n₂.factorial) : ℕ) : ℝ)) /
      ((((n₁ + n₂).choose n₁ * (n₁.factorial * n₂.factorial) : ℕ) : ℝ))
  push_cast; field_simp [hfac_pos.ne']

/-- Rewriting `twoSamplePermPValue` on the left and right slices of any combined vector `z`
directly as `ProbabilityTheory.randomizationPValue`. -/
theorem twoSamplePermPValue_split_eq_randomizationPValue {n₁ n₂ : ℕ}
    (z : Fin (n₁ + n₂) → ℝ) :
    twoSamplePermPValue (fun i ↦ z (Fin.castAdd n₂ i)) (fun j ↦ z (Fin.natAdd n₁ j)) =
      ProbabilityTheory.randomizationPValue
        (DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) (negPermDiffOfMeans n₁ n₂) z := by
  rw [twoSamplePermPValue_eq_randomizationPValue, poolSamples_castAdd_natAdd]

/-- Exact finite-sample Type-I error control of `twoSamplePermPValue` under any i.i.d. product
null law $\mu^{\otimes (n_1 + n_2)}$. -/
theorem measureReal_twoSamplePermPValue_pi_le {n₁ n₂ : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin (n₁ + n₂) ↦ μ).real
      {z : Fin (n₁ + n₂) → ℝ |
        twoSamplePermPValue
          (fun i ↦ z (Fin.castAdd n₂ i)) (fun j ↦ z (Fin.natAdd n₁ j)) ≤ α} ≤ α := by
  simp_rw [twoSamplePermPValue_split_eq_randomizationPValue]
  exact ProbabilityTheory.measureReal_permutation_pi_le μ
    (measurable_negPermDiffOfMeans n₁ n₂) hα

/-- Exact finite-sample Type-I error control of `twoSamplePermPValue` under any
$(n_1 + n_2)$-exchangeable sequence law. -/
theorem measureReal_twoSamplePermPValue_prefixLaw_le {n₁ n₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hexch : TauCeti.Probability.ExchangeableAt μ X (n₁ + n₂))
    (hX : ∀ k : Fin (n₁ + n₂), AEMeasurable (X k.val) μ) {α : ℝ} (hα : 0 ≤ α) :
    (TauCeti.Probability.prefixLaw μ X (n₁ + n₂)).real
      {z : Fin (n₁ + n₂) → ℝ |
        twoSamplePermPValue
          (fun i ↦ z (Fin.castAdd n₂ i)) (fun j ↦ z (Fin.natAdd n₁ j)) ≤ α} ≤ α := by
  simp_rw [twoSamplePermPValue_split_eq_randomizationPValue]
  exact ProbabilityTheory.measureReal_permutation_prefixLaw_le hexch hX
    (measurable_negPermDiffOfMeans n₁ n₂) hα

/-- Exact finite-sample Type-I error control of `twoSamplePermPValue` under any
permutation-invariant joint law `P` on `Fin (n₁ + n₂) → ℝ`. -/
theorem measureReal_twoSamplePermPValue_invariant_le {n₁ n₂ : ℕ}
    {P : Measure (Fin (n₁ + n₂) → ℝ)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) P)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real
      {z : Fin (n₁ + n₂) → ℝ |
        twoSamplePermPValue
          (fun i ↦ z (Fin.castAdd n₂ i)) (fun j ↦ z (Fin.natAdd n₁ j)) ≤ α} ≤ α := by
  simp_rw [twoSamplePermPValue_split_eq_randomizationPValue]
  exact ProbabilityTheory.measureReal_randomizationPValue_le _ hP
    (measurable_negPermDiffOfMeans n₁ n₂) hα

/-- $+1$-adjusted Monte Carlo approximation of the two-sample difference-of-means permutation
$p$-value from `B` sampled permutations, defined via `ProbabilityTheory.monteCarloPValue`. -/
noncomputable def twoSampleMonteCarloPValue {n₁ n₂ B : ℕ}
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ)
    (draws : Fin B → DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) : ℝ :=
  ProbabilityTheory.monteCarloPValue (negPermDiffOfMeans n₁ n₂) (poolSamples x₁ x₂) draws

/-- Definitional equation for `twoSampleMonteCarloPValue`. -/
theorem twoSampleMonteCarloPValue_def {n₁ n₂ B : ℕ}
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ)
    (draws : Fin B → DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    twoSampleMonteCarloPValue x₁ x₂ draws =
      ProbabilityTheory.monteCarloPValue
        (negPermDiffOfMeans n₁ n₂) (poolSamples x₁ x₂) draws := by rfl

/-- Expresses `twoSampleMonteCarloPValue` directly via the sampled subset-assignment statistics
`subsetDiffOfMeans (poolSamples x₁ x₂) (permFirstSubset (draws b)) ≤ diffOfMeans x₁ x₂`. -/
theorem twoSampleMonteCarloPValue_eq_subset_filter {n₁ n₂ B : ℕ}
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ)
    (draws : Fin B → DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) :
    twoSampleMonteCarloPValue x₁ x₂ draws =
      ((1 + (Finset.univ.filter fun b : Fin B ↦
          subsetDiffOfMeans (poolSamples x₁ x₂) (permFirstSubset (draws b)) ≤
            diffOfMeans x₁ x₂).card : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := by
  rw [twoSampleMonteCarloPValue_def, monteCarloPValue_def]
  simp_rw [negPermDiffOfMeans_le_smul_iff]

/-- Finite-sample Type-I error validity of the Monte Carlo two-sample permutation $p$-value under
an i.i.d. null law $\mu^{\otimes (n_1 + n_2)}$ and `B` uniform random permutations. -/
theorem measureReal_prod_twoSampleMonteCarloPValue_pi_le {n₁ n₂ B : ℕ}
    [MeasurableSpace (DomMulAct (Equiv.Perm (Fin (n₁ + n₂))))]
    [MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin (n₁ + n₂))))]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Fin (n₁ + n₂) ↦ μ).prod
      (Measure.pi fun _ : Fin B ↦
        uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin (n₁ + n₂))))))).real
      {p : (Fin (n₁ + n₂) → ℝ) × (Fin B → DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) |
        twoSampleMonteCarloPValue
          (fun i ↦ p.1 (Fin.castAdd n₂ i)) (fun j ↦ p.1 (Fin.natAdd n₁ j)) p.2 ≤ α} ≤ α := by
  simp_rw [twoSampleMonteCarloPValue_def, poolSamples_castAdd_natAdd]
  exact ProbabilityTheory.measureReal_prod_monteCarloPValue_le
    (isGroupInvariantLaw_domMulAct_pi μ) (measurable_negPermDiffOfMeans n₁ n₂) hα

/-- Concrete discrete-$\sigma$-algebra instantiation of Monte Carlo two-sample permutation
validity under $\mu^{\otimes (n_1 + n_2)}$ requiring no external measurability typeclasses on the
permutation group. -/
theorem measureReal_prod_twoSampleMonteCarloPValue_pi_discrete_le {n₁ n₂ B : ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α) :
    let mG : MeasurableSpace (DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) := ⊤
    ((Measure.pi fun _ : Fin (n₁ + n₂) ↦ μ).prod
      (@Measure.pi (Fin B) (fun _ ↦ DomMulAct (Equiv.Perm (Fin (n₁ + n₂))))
        inferInstance (fun _ ↦ mG) (fun _ ↦ @uniformOn _ mG Set.univ))).real
      {p : (Fin (n₁ + n₂) → ℝ) × (Fin B → DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) |
        twoSampleMonteCarloPValue
          (fun i ↦ p.1 (Fin.castAdd n₂ i)) (fun j ↦ p.1 (Fin.natAdd n₁ j)) p.2 ≤ α} ≤ α := by
  intro mG
  have hmG : @MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))) mG :=
    ⟨fun _ ↦ trivial⟩
  exact @measureReal_prod_twoSampleMonteCarloPValue_pi_le n₁ n₂ B mG hmG μ _ α hα

/-! ### Exact $(1, n_2)$ collapse, finite-sample non-equivalence, and asymptotic recovery -/

/-- For any singleton subset `{k}` of `Fin (1 + n₂)`, the split difference-of-means statistic
equals `(∑ m, z m - z k) / n₂ - z k`. -/
theorem subsetDiffOfMeans_singleton {n₂ : ℕ} (z : Fin (1 + n₂) → ℝ) (k : Fin (1 + n₂)) :
    subsetDiffOfMeans z {k} = ((∑ m : Fin (1 + n₂), z m) - z k) / (n₂ : ℝ) - z k := by
  have hmem : ({k} : Finset (Fin (1 + n₂))) ∈
      (Finset.univ : Finset (Fin (1 + n₂))).powersetCard 1 := by
    rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, Finset.card_singleton k⟩
  rw [subsetDiffOfMeans_of_mem_powersetCard z hmem, Finset.sum_singleton, Nat.cast_one, div_one]
  congr 2
  have hcompl := Finset.sum_compl_add_sum ({k} : Finset (Fin (1 + n₂))) z
  rw [Finset.sum_singleton] at hcompl; linarith

/-- Singleton split formula on `poolSamples x₁ x₂`: assigning index `k : Fin (1 + n₂)` to the
singleton baseline group gives `(pooledSum x₁ x₂ - poolSamples x₁ x₂ k) / n₂ - poolSamples x₁ x₂ k`.
-/
theorem subsetDiffOfMeans_poolSamples_singleton {n₂ : ℕ}
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) (k : Fin (1 + n₂)) :
    subsetDiffOfMeans (poolSamples x₁ x₂) {k} =
      (pooledSum x₁ x₂ - poolSamples x₁ x₂ k) / (n₂ : ℝ) - poolSamples x₁ x₂ k := by
  rw [subsetDiffOfMeans_singleton, pooledSum_def]

/-- For `n₁ = 1`, `diffOfMeans x₁ x₂` equals `(pooledSum x₁ x₂ - x₁ 0) / n₂ - x₁ 0`. -/
theorem diffOfMeans_one_left {n₂ : ℕ} (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) :
    diffOfMeans x₁ x₂ = (pooledSum x₁ x₂ - x₁ 0) / (n₂ : ℝ) - x₁ 0 := by
  rw [diffOfMeans_def, sampleMean_one, sampleMean_def, pooledSum_one_left, add_sub_cancel_left]

/-- Antitonicity equivalence for the $(1, n_2)$ singleton difference-of-means formula (`0 < n₂`):
`(S - y) / n₂ - y ≤ (S - v₁) / n₂ - v₁` holds iff `v₁ ≤ y`. -/
theorem singletonDiffFormula_le_iff {n₂ : ℕ} (hn₂ : 0 < n₂) (S y v₁ : ℝ) :
    (S - y) / (n₂ : ℝ) - y ≤ (S - v₁) / (n₂ : ℝ) - v₁ ↔ v₁ ≤ y := by
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hfactor : (0 : ℝ) < 1 / (n₂ : ℝ) + 1 := by positivity
  have hdiff : ((S - v₁) / (n₂ : ℝ) - v₁) - ((S - y) / (n₂ : ℝ) - y) =
      (y - v₁) * (1 / (n₂ : ℝ) + 1) := by field_simp [hn₂_pos.ne']; ring
  rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_right hfactor, sub_nonneg]

/-- Strict antitonicity of `y ↦ (S - y) / n₂ - y` for `0 < n₂`. -/
theorem strictAnti_singletonDiffFormula {n₂ : ℕ} (hn₂ : 0 < n₂) (S : ℝ) :
    StrictAnti fun y : ℝ ↦ (S - y) / (n₂ : ℝ) - y := by
  intro v₁ y hvy
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hfactor : (0 : ℝ) < 1 / (n₂ : ℝ) + 1 := by positivity
  have hdiff : ((S - v₁) / (n₂ : ℝ) - v₁) - ((S - y) / (n₂ : ℝ) - y) =
      (y - v₁) * (1 / (n₂ : ℝ) + 1) := by field_simp [hn₂_pos.ne']; ring
  rw [← sub_pos, hdiff]; exact mul_pos (sub_pos.mpr hvy) hfactor

/-- Exact $(1, n_2)$ collapse identity: when the baseline sample has size `1` and `0 < n₂`, the
two-sample difference-of-means permutation $p$-value equals
`(1 + #{i : x₁ 0 ≤ x₂ i}) / (n₂ + 1)`. -/
theorem twoSamplePermPValue_one_left {n₂ : ℕ} (hn₂ : 0 < n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) :
    twoSamplePermPValue x₁ x₂ =
      (1 + ((Finset.univ.filter fun i : Fin n₂ ↦ x₁ 0 ≤ x₂ i).card : ℝ)) /
        ((n₂ + 1 : ℕ) : ℝ) := by
  rw [twoSamplePermPValue_def]
  have hcard :
      (((Finset.univ : Finset (Fin (1 + n₂))).powersetCard 1).filter fun S ↦
        subsetDiffOfMeans (poolSamples x₁ x₂) S ≤ diffOfMeans x₁ x₂).card =
      1 + (Finset.univ.filter fun i : Fin n₂ ↦ x₁ 0 ≤ x₂ i).card := by
    rw [Finset.powersetCard_one, Finset.filter_map, Finset.card_map]
    trans (Finset.univ.filter fun k : Fin (1 + n₂) ↦ x₁ 0 ≤ poolSamples x₁ x₂ k).card
    · congr 1; ext k
      simp [subsetDiffOfMeans_poolSamples_singleton, diffOfMeans_one_left,
        singletonDiffFormula_le_iff hn₂]
    · rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_one]; simp
  have hchoose : (1 + n₂).choose 1 = n₂ + 1 := by rw [Nat.choose_one_right, add_comm]
  rw [hcard, hchoose]; push_cast; rfl

/-- Finite-sample boundary separation between the uncorrected one-sample fraction and the
$(1, n_2)$ two-sample permutation test: when `x₁ 0` strictly exceeds every null draw (`0 < n₂`),
`oneSamplePValue (x₁ 0) x₂ = 0` whereas `twoSamplePermPValue x₁ x₂ = 1 / (n₂ + 1) > 0`. -/
theorem oneSamplePValue_zero_and_twoSamplePermPValue_pos {n₂ : ℕ} (hn₂ : 0 < n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) (hlt : ∀ i : Fin n₂, x₂ i < x₁ 0) :
    oneSamplePValue (x₁ 0) x₂ = 0 ∧
      twoSamplePermPValue x₁ x₂ = 1 / ((n₂ + 1 : ℕ) : ℝ) ∧
      0 < twoSamplePermPValue x₁ x₂ := by
  have hone : oneSamplePValue (x₁ 0) x₂ = 0 :=
    (oneSamplePValue_eq_zero_iff hn₂ (x₁ 0) x₂).mpr hlt
  have hempty : (Finset.univ.filter fun i : Fin n₂ ↦ x₁ 0 ≤ x₂ i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact fun i _ ↦ not_le.mpr (hlt i)
  have htwo : twoSamplePermPValue x₁ x₂ = 1 / ((n₂ + 1 : ℕ) : ℝ) := by
    rw [twoSamplePermPValue_one_left hn₂ x₁ x₂, hempty, Finset.card_empty, Nat.cast_zero, add_zero]
  refine ⟨hone, htwo, ?_⟩
  rw [htwo]; positivity

/-- Fisher's one-sample sign-flip randomization $p$-value on the paired differences
`i ↦ nullSample i - obs` under the group `Fin n₂ → ℤˣ` of $2^{n_2}$ coordinate sign flips,
oriented toward the upper-tail alternative $X_1 \succ X_2$. -/
noncomputable def fisherSignFlipPValue {n₂ : ℕ} (obs : ℝ) (nullSample : Fin n₂ → ℝ) : ℝ :=
  ProbabilityTheory.randomizationPValue (Fin n₂ → ℤˣ)
    (fun d : Fin n₂ → ℝ ↦ - sampleMean d) (fun i : Fin n₂ ↦ nullSample i - obs)

/-- Definitional equation for `fisherSignFlipPValue`. -/
theorem fisherSignFlipPValue_def {n₂ : ℕ} (obs : ℝ) (nullSample : Fin n₂ → ℝ) :
    fisherSignFlipPValue obs nullSample =
      ProbabilityTheory.randomizationPValue (Fin n₂ → ℤˣ)
        (fun d : Fin n₂ → ℝ ↦ - sampleMean d) (fun i : Fin n₂ ↦ nullSample i - obs) := by rfl

/-- Exact finite-sample Type-I error control for `fisherSignFlipPValue` when the centered null
differences `d i = nullSample i - obs` follow independent negation-invariant laws. -/
theorem measureReal_fisherSignFlipPValue_pi_le {n₂ : ℕ}
    (P : Fin n₂ → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] [∀ i, (P i).IsNegInvariant]
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi P).real {d : Fin n₂ → ℝ | fisherSignFlipPValue 0 d ≤ α} ≤ α := by
  have hmeas : Measurable (fun d : Fin n₂ → ℝ ↦ - sampleMean d) := by
    simp only [sampleMean_def]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _).neg
  have heq : ∀ d : Fin n₂ → ℝ, fisherSignFlipPValue 0 d =
      ProbabilityTheory.randomizationPValue (Fin n₂ → ℤˣ) (fun y ↦ - sampleMean y) d :=
    fun d ↦ by simp [fisherSignFlipPValue_def]
  simp_rw [heq]; exact ProbabilityTheory.measureReal_signFlip_pi_le P hmeas hα

private lemma card_intUnits : Fintype.card ℤˣ = 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [Fintype.card, huniv, Finset.card_pair (by decide : (1 : ℤˣ) ≠ -1)]

/-- When `x₁ 0` strictly exceeds every null draw (`0 < n₂`), only the identity sign vector in
`Fin n₂ → ℤˣ` achieves `- sampleMean d ≤ - sampleMean (ε • d)`, so `fisherSignFlipPValue` equals
`1 / 2 ^ n₂`. -/
theorem fisherSignFlipPValue_of_forall_lt {n₂ : ℕ} (hn₂ : 0 < n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) (hlt : ∀ i : Fin n₂, x₂ i < x₁ 0) :
    fisherSignFlipPValue (x₁ 0) x₂ = 1 / ((2 : ℝ) ^ n₂) := by
  set d : Fin n₂ → ℝ := fun i ↦ x₂ i - x₁ 0
  have hd_neg : ∀ i : Fin n₂, d i < 0 := fun i ↦ sub_neg.mpr (hlt i)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hterm_le : ∀ (ε : Fin n₂ → ℤˣ) (i : Fin n₂), d i ≤ (ε i • d i) := fun ε i ↦ by
    rcases Int.units_eq_one_or (ε i) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul]; linarith [hd_neg i]
  have hterm_eq_iff : ∀ (ε : Fin n₂ → ℤˣ) (i : Fin n₂), (ε i • d i) = d i ↔ ε i = 1 :=
    fun ε i ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h
      · rw [h, one_smul]; simp
      · rw [h, Units.neg_smul, one_smul]
        exact ⟨fun _ ↦ False.elim (by linarith [hd_neg i]),
          fun heq ↦ False.elim ((by decide : (-1 : ℤˣ) ≠ 1) heq)⟩
  have hfilter :
      (Finset.univ.filter fun ε : Fin n₂ → ℤˣ ↦
        - sampleMean d ≤ - sampleMean (ε • d)) = {(1 : Fin n₂ → ℤˣ)} := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, neg_le_neg_iff,
      sampleMean_def, div_le_div_iff_of_pos_right hn₂_pos]
    refine ⟨fun hsum ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
    have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hterm_le ε j)).mp
      (le_antisymm (Finset.sum_le_sum fun j _ ↦ hterm_le ε j) hsum) i (Finset.mem_univ i)
    exact (hterm_eq_iff ε i).mp hall.symm
  rw [fisherSignFlipPValue_def, randomizationPValue_def, orbitGeCount_def]
  change (((Finset.univ.filter fun ε : Fin n₂ → ℤˣ ↦
      - sampleMean d ≤ - sampleMean (ε • d)).card : ℕ) : ℝ) /
    (Fintype.card (Fin n₂ → ℤˣ) : ℝ) = _
  rw [hfilter, Finset.card_singleton, Fintype.card_fun, card_intUnits, Fintype.card_fin]
  simp

private lemma add_one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc
      k + 1 + 1 ≤ (k + 1) + 2 ^ k := Nat.add_le_add_left hk1 (k + 1)
      _ < 2 ^ k + 2 ^ k := Nat.add_lt_add_right ih (2 ^ k)
      _ = 2 ^ (k + 1) := by ring

/-- For every null sample size `2 ≤ n₂`, whenever `x₁ 0` strictly exceeds all `x₂ i`, Fisher's
one-sample sign-flip $p$-value `1 / 2 ^ n₂` is strictly smaller than the $(1, n_2)$ two-sample
permutation $p$-value `1 / (n₂ + 1)`. -/
theorem fisherSignFlipPValue_lt_twoSamplePermPValue {n₂ : ℕ} (hn₂ : 2 ≤ n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) (hlt : ∀ i : Fin n₂, x₂ i < x₁ 0) :
    fisherSignFlipPValue (x₁ 0) x₂ < twoSamplePermPValue x₁ x₂ := by
  have hn₂_pos : 0 < n₂ := by omega
  rw [fisherSignFlipPValue_of_forall_lt hn₂_pos x₁ x₂ hlt,
    (oneSamplePValue_zero_and_twoSamplePermPValue_pos hn₂_pos x₁ x₂ hlt).2.1]
  have hcast : ((n₂ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ n₂ := by exact_mod_cast add_one_lt_two_pow hn₂
  exact one_div_lt_one_div_of_lt (by positivity) hcast

/-- Concrete `n₂ = 2` sample witnessing pairwise non-equivalence among the uncorrected one-sample
empirical fraction (`0`), Fisher's one-sample sign-flip randomization test (`1 / 4`), and the
$(1, 2)$ two-sample difference-of-means permutation test (`1 / 3`). -/
theorem exists_fisherSignFlipPValue_ne_twoSamplePermPValue :
    ∃ (x₁ : Fin 1 → ℝ) (x₂ : Fin 2 → ℝ),
      oneSamplePValue (x₁ 0) x₂ = 0 ∧
      fisherSignFlipPValue (x₁ 0) x₂ = 1 / 4 ∧
      twoSamplePermPValue x₁ x₂ = 1 / 3 ∧
      fisherSignFlipPValue (x₁ 0) x₂ ≠ twoSamplePermPValue x₁ x₂ := by
  let x₁ : Fin 1 → ℝ := fun _ ↦ 3
  let x₂ : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have hlt : ∀ i : Fin 2, x₂ i < x₁ 0 := fun i ↦ by
    have hi : (i.val : ℝ) < 2 := by exact_mod_cast i.isLt
    linarith [show x₁ 0 = 3 from rfl, show x₂ i = (i.val : ℝ) from rfl]
  have hsep := oneSamplePValue_zero_and_twoSamplePermPValue_pos (by decide : 0 < 2) x₁ x₂ hlt
  have hfish := fisherSignFlipPValue_of_forall_lt (by decide : 0 < 2) x₁ x₂ hlt
  refine ⟨x₁, x₂, hsep.1, ?_, ?_, ?_⟩
  · rw [hfish]; norm_num
  · rw [hsep.2.1]; norm_num
  · exact (fisherSignFlipPValue_lt_twoSamplePermPValue (by decide : 2 ≤ 2) x₁ x₂ hlt).ne

/-- On the `n₂ = 2` sample `(x₁, x₂) = ((3), (0, 1))`, *no* sign-flip randomization $p$-value
`ProbabilityTheory.randomizationPValue (Fin 2 → ℤˣ) T d` (regardless of the test statistic `T` or
paired-difference vector `d`) can equal `twoSamplePermPValue x₁ x₂ = 1 / 3`, because the sign-flip
null orbit has size `4` whereas the $(1, 2)$ subset-split null orbit has size `3`. -/
theorem randomizationPValue_signFlip_two_ne_twoSamplePermPValue
    (T : (Fin 2 → ℝ) → ℝ) (d : Fin 2 → ℝ) :
    ProbabilityTheory.randomizationPValue (Fin 2 → ℤˣ) T d ≠
      twoSamplePermPValue (fun _ : Fin 1 ↦ 3) (fun i : Fin 2 ↦ (i.val : ℝ)) := by
  let x₁ : Fin 1 → ℝ := fun _ ↦ 3
  let x₂ : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have hlt : ∀ i : Fin 2, x₂ i < x₁ 0 := fun i ↦ by
    have hi : (i.val : ℝ) < 2 := by exact_mod_cast i.isLt
    linarith [show x₁ 0 = 3 from rfl, show x₂ i = (i.val : ℝ) from rfl]
  have htwo := (oneSamplePValue_zero_and_twoSamplePermPValue_pos (by decide : 0 < 2) x₁ x₂ hlt).2.1
  rw [show twoSamplePermPValue (fun _ : Fin 1 ↦ 3) (fun i : Fin 2 ↦ (i.val : ℝ)) =
      twoSamplePermPValue x₁ x₂ from rfl, htwo, randomizationPValue_def,
    Fintype.card_fun, card_intUnits, Fintype.card_fin]
  intro heq
  set m : ℕ := orbitGeCount (Fin 2 → ℤˣ) T d
  have hmul : (3 : ℝ) * (m : ℝ) = 4 := by
    have h4 : (((2 ^ 2 : ℕ) : ℝ)) = 4 := by norm_num
    have h3 : (((2 + 1 : ℕ) : ℝ)) = 3 := by norm_num
    rw [h4, h3] at heq
    linarith
  have hnat : 3 * m = 4 := by exact_mod_cast hmul
  omega

/-- Exact finite-sample discrepancy between the $(1, n_2)$ two-sample permutation $p$-value and
the uncorrected one-sample $p$-value (`0 < n₂`):
`twoSamplePermPValue x₁ x₂ - oneSamplePValue (x₁ 0) x₂` equals
`(1 - oneSamplePValue (x₁ 0) x₂) / (n₂ + 1)`. -/
theorem twoSamplePermPValue_sub_oneSamplePValue {n₂ : ℕ} (hn₂ : 0 < n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) :
    twoSamplePermPValue x₁ x₂ - oneSamplePValue (x₁ 0) x₂ =
      (1 - oneSamplePValue (x₁ 0) x₂) / ((n₂ + 1 : ℕ) : ℝ) := by
  set c : ℝ := ((Finset.univ.filter fun i : Fin n₂ ↦ x₁ 0 ≤ x₂ i).card : ℝ)
  have hn₂_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  have hn₂1_ne : ((n₂ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [twoSamplePermPValue_one_left hn₂ x₁ x₂, oneSamplePValue_def]
  change (1 + c) / ((n₂ + 1 : ℕ) : ℝ) - c / (n₂ : ℝ) = (1 - c / (n₂ : ℝ)) / ((n₂ + 1 : ℕ) : ℝ)
  push_cast; field_simp [hn₂_ne, hn₂1_ne]; ring

/-- For `0 < n₂`, the $(1, n_2)$ two-sample permutation $p$-value is always at least as large as
the uncorrected one-sample empirical $p$-value. -/
theorem twoSamplePermPValue_sub_oneSamplePValue_nonneg {n₂ : ℕ} (hn₂ : 0 < n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) :
    0 ≤ twoSamplePermPValue x₁ x₂ - oneSamplePValue (x₁ 0) x₂ := by
  rw [twoSamplePermPValue_sub_oneSamplePValue hn₂ x₁ x₂]
  exact div_nonneg (sub_nonneg.mpr (oneSamplePValue_le_one hn₂ (x₁ 0) x₂)) (by positivity)

/-- Uniform $1 / (n_2 + 1)$ upper bound on the discrepancy between the $(1, n_2)$ two-sample
permutation $p$-value and `oneSamplePValue (x₁ 0) x₂` (`0 < n₂`). -/
theorem abs_twoSamplePermPValue_sub_oneSamplePValue_le {n₂ : ℕ} (hn₂ : 0 < n₂)
    (x₁ : Fin 1 → ℝ) (x₂ : Fin n₂ → ℝ) :
    |twoSamplePermPValue x₁ x₂ - oneSamplePValue (x₁ 0) x₂| ≤ 1 / ((n₂ + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (twoSamplePermPValue_sub_oneSamplePValue_nonneg hn₂ x₁ x₂),
    twoSamplePermPValue_sub_oneSamplePValue hn₂ x₁ x₂]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [oneSamplePValue_nonneg (x₁ 0) x₂]

/-- Uniform $n_2 \to \infty$ convergence of `twoSamplePermPValue x₁ (x₂ n₂) - oneSamplePValue` to
`0` along any sequence of null-model samples `x₂ : (n₂ : ℕ) → Fin n₂ → ℝ`. -/
theorem tendsto_twoSamplePermPValue_sub_oneSamplePValue
    (x₁ : Fin 1 → ℝ) (x₂ : (n₂ : ℕ) → Fin n₂ → ℝ) :
    Filter.Tendsto
      (fun n₂ : ℕ ↦ twoSamplePermPValue x₁ (x₂ n₂) - oneSamplePValue (x₁ 0) (x₂ n₂))
      Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto (fun n₂ : ℕ ↦ 1 / ((n₂ + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [Filter.eventually_gt_atTop 0] with n₂ hn₂
    exact twoSamplePermPValue_sub_oneSamplePValue_nonneg hn₂ x₁ (x₂ n₂)
  · filter_upwards [Filter.eventually_gt_atTop 0] with n₂ hn₂
    exact (le_abs_self _).trans (abs_twoSamplePermPValue_sub_oneSamplePValue_le hn₂ x₁ (x₂ n₂))

/-- Asymptotic equivalence as $n_2 \to \infty$: for any limit value `p : ℝ` and any sequence of
null samples `x₂ : (n₂ : ℕ) → Fin n₂ → ℝ`, the $(1, n_2)$ two-sample permutation $p$-values
converge to `p` iff the one-sample empirical $p$-values converge to `p`. -/
theorem tendsto_twoSamplePermPValue_iff_oneSamplePValue
    (x₁ : Fin 1 → ℝ) (x₂ : (n₂ : ℕ) → Fin n₂ → ℝ) (p : ℝ) :
    Filter.Tendsto (fun n₂ : ℕ ↦ twoSamplePermPValue x₁ (x₂ n₂)) Filter.atTop (nhds p) ↔
      Filter.Tendsto (fun n₂ : ℕ ↦ oneSamplePValue (x₁ 0) (x₂ n₂)) Filter.atTop (nhds p) := by
  have hdiff := tendsto_twoSamplePermPValue_sub_oneSamplePValue x₁ x₂
  exact ⟨fun htwo ↦ by simpa [sub_sub_cancel, sub_zero] using htwo.sub hdiff,
    fun hone ↦ by simpa [add_sub_cancel, add_zero] using hone.add hdiff⟩

end Papers.arxiv_2609_01624
