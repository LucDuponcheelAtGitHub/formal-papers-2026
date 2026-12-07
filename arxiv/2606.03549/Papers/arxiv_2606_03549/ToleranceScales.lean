module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plateau Tolerance Selection and Classification Metric Quantization Scales

This module formalizes Section 3.4 (Tolerance Parameter Selection) of Porvatov, Dukhovny, and Lange,
*How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna
Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».empiricalAccuracy`, `Papers.«arxiv-2606.03549».epsAcc`: empirical
  accuracy via `ProbabilityTheory.classificationAccuracy` and its single-sample relative
  quantization scale `1 / (n * acc_min)`.
- `Papers.«arxiv-2606.03549».empiricalAccuracy_flip_one_abs_sub`,
  `Papers.«arxiv-2606.03549».exists_int_empiricalAccuracy_sub_eq`,
  `Papers.«arxiv-2606.03549».relDiff_empiricalAccuracy_flip_one_le`: accuracy quantization step
  `± 1 / n` and relative change bound.
- `Papers.«arxiv-2606.03549».epsAuc`: binary ROC-AUC relative quantization scale
  `1 / (n_+ * n_- * auc_min)`.
- `Papers.«arxiv-2606.03549».empiricalAuc_swap_one_abs_sub`,
  `Papers.«arxiv-2606.03549».exists_int_empiricalAuc_sub_eq_of_no_ties`,
  `Papers.«arxiv-2606.03549».exists_int_two_mul_empiricalAuc_sub_eq`,
  `Papers.«arxiv-2606.03549».exists_distinct_rocIndicator_empiricalAuc_eq`,
  `Papers.«arxiv-2606.03549».relDiff_empiricalAuc_swap_one_le`: pairwise-swap ROC-AUC quantization
  step `± 1 / (n_+ * n_-)` on `ProbabilityTheory.empiricalAuc`, integer-multiple discretization,
  and explicit finite witness of zero net ROC-AUC change under compensating pairwise swaps.
- `Papers.«arxiv-2606.03549».offDiagPairs`, `Papers.«arxiv-2606.03549».macroOvrAuc`,
  `Papers.«arxiv-2606.03549».macroOvoAuc`, `Papers.«arxiv-2606.03549».handTillOvoAuc`,
  `Papers.«arxiv-2606.03549».epsAucOvr`, `Papers.«arxiv-2606.03549».epsAucOvrMax`,
  `Papers.«arxiv-2606.03549».epsAucOvo`, `Papers.«arxiv-2606.03549».epsAucOvoMax`: multiclass
  One-vs-Rest (OvR) and One-vs-One (OvO) macro-AUC metrics (over per-subproblem binary classifiers
  and Hand–Till multi-class probabilities) and min/max tolerance scales, together with `min ≤ max`,
  single-swap bounds, and explicit 3-class witnesses.
- `Papers.«arxiv-2606.03549».epsAucOvr_balanced`,
  `Papers.«arxiv-2606.03549».epsAucOvo_balanced`,
  `Papers.«arxiv-2606.03549».exists_balanced_classSize_witness`,
  `Papers.«arxiv-2606.03549».epsAucOvo_balanced_two_eq`,
  `Papers.«arxiv-2606.03549».epsAucOvo_two_const_eq_epsAuc`,
  `Papers.«arxiv-2606.03549».epsAucOvo_balanced_lt_epsAuc`: balanced-class formulas
  `K / ((K - 1) * n² * auc_min)` and `2K / ((K - 1) * n² * auc_min)`, joint satisfiability witness,
  coincidence with binary `eps_auc` at `K = 2`, and strict reduction for `K > 2`.
- `Papers.«arxiv-2606.03549».isTheta_epsAcc_inv`,
  `Papers.«arxiv-2606.03549».isTheta_epsAucOvr_balanced_inv_sq`,
  `Papers.«arxiv-2606.03549».isTheta_epsAucOvo_balanced_inv_sq`,
  `Papers.«arxiv-2606.03549».tendsto_epsAucOvo_balanced_div_epsAcc`: asymptotic `Θ(1 / n)` vs.
  `Θ(1 / n²)` scaling laws as sample count `n → ∞`.

## Source correspondence

- `main.tex`:
  - Section 3.4 (`\eqref{eq:eps_acc}`–`\eqref{eq:eps_auc_ovo_balanced}`, lines 1148–1212).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2606_03549

/-! ### Accuracy quantization and relative tolerance scale -/

/-- Empirical classification accuracy of predictions `yPred` against ground-truth labels `yTrue`
over a finite sample type `ι`, defined via `ProbabilityTheory.classificationAccuracy`. -/
def empiricalAccuracy {ι α : Type*} [Fintype ι] [DecidableEq α] (yTrue yPred : ι → α) : ℝ :=
  classificationAccuracy Finset.univ yPred yTrue

/-- Unfolding formula for `empiricalAccuracy`. -/
theorem empiricalAccuracy_def {ι α : Type*} [Fintype ι] [DecidableEq α] (yTrue yPred : ι → α) :
    empiricalAccuracy yTrue yPred = classificationAccuracy Finset.univ yPred yTrue :=
  rfl

/-- Filter-cardinality formula for `empiricalAccuracy`. -/
theorem empiricalAccuracy_eq_div {ι α : Type*} [Fintype ι] [DecidableEq α] (yTrue yPred : ι → α) :
    empiricalAccuracy yTrue yPred =
      ((Finset.univ.filter fun i ↦ yPred i = yTrue i).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [empiricalAccuracy_def, classificationAccuracy_def, Finset.card_univ]

/-- Natural relative tolerance scale `eps_acc = 1 / (n * acc_min)` for classification accuracy. -/
def epsAcc (n : ℕ) (accMin : ℝ) : ℝ :=
  1 / ((n : ℝ) * accMin)

/-- Unfolding formula for `epsAcc`. -/
theorem epsAcc_def (n : ℕ) (accMin : ℝ) : epsAcc n accMin = 1 / ((n : ℝ) * accMin) :=
  rfl

/-- Flipping the correctness of a single sample `i₀` changes `empiricalAccuracy` by
`1 / Fintype.card ι`. -/
theorem empiricalAccuracy_flip_one_abs_sub {ι α : Type*} [Fintype ι]
    [DecidableEq α] (yTrue yPred₁ yPred₂ : ι → α) (i₀ : ι)
    (h_agree : ∀ i, i ≠ i₀ → yPred₁ i = yPred₂ i)
    (h_flip : (yPred₁ i₀ = yTrue i₀ ∧ yPred₂ i₀ ≠ yTrue i₀) ∨
      (yPred₁ i₀ ≠ yTrue i₀ ∧ yPred₂ i₀ = yTrue i₀)) :
    |empiricalAccuracy yTrue yPred₁ - empiricalAccuracy yTrue yPred₂| =
      1 / (Fintype.card ι : ℝ) := by
  classical
  rw [empiricalAccuracy_eq_div, empiricalAccuracy_eq_div, ← sub_div, abs_div, Nat.abs_cast]
  have h_sdiff : Finset.univ.filter (fun i ↦ yPred₁ i = yTrue i) \ {i₀} =
      Finset.univ.filter (fun i ↦ yPred₂ i = yTrue i) \ {i₀} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    constructor <;> rintro ⟨hi, hne⟩
    · exact ⟨(h_agree i hne).symm.trans hi, hne⟩
    · exact ⟨(h_agree i hne).trans hi, hne⟩
  have hcard_split : ∀ (f : ι → α),
      ((Finset.univ.filter fun i ↦ f i = yTrue i).card : ℝ) =
        ((Finset.univ.filter (fun i ↦ f i = yTrue i) \ {i₀}).card : ℝ) +
          if f i₀ = yTrue i₀ then 1 else 0 := by
    intro f
    by_cases hf : f i₀ = yTrue i₀
    · have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ f i = yTrue i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hf⟩
      have hs : ({i₀} : Finset ι) ⊆ Finset.univ.filter (fun i ↦ f i = yTrue i) :=
        Finset.singleton_subset_iff.mpr hmem
      have h1 : 1 ≤ (Finset.univ.filter fun i ↦ f i = yTrue i).card :=
        Finset.card_pos.mpr ⟨i₀, hmem⟩
      rw [ite_eq_left hf, Finset.card_sdiff_of_subset hs, Finset.card_singleton, Nat.cast_sub h1]
      ring
    · have hnot : i₀ ∉ Finset.univ.filter (fun i ↦ f i = yTrue i) := by
        simpa [Finset.mem_filter] using hf
      have hs : Finset.univ.filter (fun i ↦ f i = yTrue i) \ {i₀} =
          Finset.univ.filter (fun i ↦ f i = yTrue i) :=
        Finset.sdiff_singleton_eq_erase _ _ |>.trans (Finset.erase_eq_self.mpr hnot)
      rw [ite_eq_right hf, hs, add_zero]
  rw [hcard_split yPred₁, hcard_split yPred₂, h_sdiff]
  rcases h_flip with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right h2]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2]
    norm_num

/-- Any difference between two empirical accuracies on `ι` is an integer multiple of
`1 / Fintype.card ι`. -/
theorem exists_int_empiricalAccuracy_sub_eq {ι α : Type*} [Fintype ι] [DecidableEq α]
    (yTrue yPred₁ yPred₂ : ι → α) :
    ∃ k : ℤ, empiricalAccuracy yTrue yPred₁ - empiricalAccuracy yTrue yPred₂ =
      (k : ℝ) / (Fintype.card ι : ℝ) := by
  refine ⟨((Finset.univ.filter fun i ↦ yPred₁ i = yTrue i).card : ℤ) -
      ((Finset.univ.filter fun i ↦ yPred₂ i = yTrue i).card : ℤ), ?_⟩
  rw [empiricalAccuracy_eq_div, empiricalAccuracy_eq_div, ← sub_div]
  push_cast
  rfl

/-- Relative accuracy change under a single-sample prediction flip is bounded above by `epsAcc`. -/
theorem relDiff_empiricalAccuracy_flip_one_le {ι α : Type*} [Fintype ι]
    [DecidableEq α] (yTrue yPred₁ yPred₂ : ι → α) (i₀ : ι) {accMin : ℝ}
    (h_accMin : 0 < accMin) (h_base : accMin ≤ empiricalAccuracy yTrue yPred₁)
    (h_agree : ∀ i, i ≠ i₀ → yPred₁ i = yPred₂ i)
    (h_flip : (yPred₁ i₀ = yTrue i₀ ∧ yPred₂ i₀ ≠ yTrue i₀) ∨
      (yPred₁ i₀ ≠ yTrue i₀ ∧ yPred₂ i₀ = yTrue i₀)) :
    |empiricalAccuracy yTrue yPred₂ - empiricalAccuracy yTrue yPred₁| /
        |empiricalAccuracy yTrue yPred₁| ≤
      epsAcc (Fintype.card ι) accMin := by
  have h_pos : 0 < empiricalAccuracy yTrue yPred₁ := lt_of_lt_of_le h_accMin h_base
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    by_contra! hle
    have h0 : (Fintype.card ι : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [empiricalAccuracy_eq_div, h0, div_zero] at h_pos
    exact lt_irrefl 0 h_pos
  rw [abs_sub_comm, empiricalAccuracy_flip_one_abs_sub yTrue yPred₁ yPred₂ i₀ h_agree h_flip,
    abs_of_pos h_pos, epsAcc_def, div_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left h_base (Nat.cast_nonneg _))

/-! ### Binary ROC-AUC quantization and compensating pairwise swaps -/

/-- Natural relative tolerance scale `eps_auc = 1 / (n_+ * n_- * auc_min)` for binary ROC-AUC. -/
def epsAuc (nPos nNeg : ℕ) (aucMin : ℝ) : ℝ :=
  1 / ((nPos : ℝ) * (nNeg : ℝ) * aucMin)

/-- Unfolding formula for `epsAuc`. -/
theorem epsAuc_def (nPos nNeg : ℕ) (aucMin : ℝ) :
    epsAuc nPos nNeg aucMin = 1 / ((nPos : ℝ) * (nNeg : ℝ) * aucMin) :=
  rfl

/-- Reversing the strict comparison of a single positive-negative pair `(i₀, j₀)` while keeping
all other pairwise comparisons unchanged alters `ProbabilityTheory.empiricalAuc` by
`1 / (n_+ * n_-)`. -/
theorem empiricalAuc_swap_one_abs_sub {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos₁ pos₂ : ι₁ → ℝ) (neg₁ neg₂ : ι₂ → ℝ) (i₀ : ι₁) (j₀ : ι₂)
    (h_agree : ∀ i j, (i, j) ≠ (i₀, j₀) →
      rocIndicator (pos₁ i) (neg₁ j) = rocIndicator (pos₂ i) (neg₂ j))
    (h_swap : (neg₁ j₀ < pos₁ i₀ ∧ pos₂ i₀ < neg₂ j₀) ∨
      (pos₁ i₀ < neg₁ j₀ ∧ neg₂ j₀ < pos₂ i₀)) :
    |empiricalAuc pos₁ neg₁ - empiricalAuc pos₂ neg₂| =
      1 / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  classical
  rw [empiricalAuc_def, empiricalAuc_def, ← sub_div, abs_div]
  have hden_nn : 0 ≤ (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by positivity
  rw [abs_of_nonneg hden_nn]
  have hsum_split : ∀ (p : ι₁ → ℝ) (q : ι₂ → ℝ),
      (∑ i : ι₁, ∑ j : ι₂, rocIndicator (p i) (q j)) =
        rocIndicator (p i₀) (q j₀) +
          ∑ x ∈ (Finset.univ : Finset (ι₁ × ι₂)).erase (i₀, j₀),
            rocIndicator (p x.1) (q x.2) := by
    intro p q
    rw [← Fintype.sum_prod_type']
    exact (Finset.add_sum_erase Finset.univ
      (fun x : ι₁ × ι₂ ↦ rocIndicator (p x.1) (q x.2)) (Finset.mem_univ (i₀, j₀))).symm
  rw [hsum_split pos₁ neg₁, hsum_split pos₂ neg₂]
  have hrest : (∑ x ∈ (Finset.univ : Finset (ι₁ × ι₂)).erase (i₀, j₀),
        rocIndicator (pos₁ x.1) (neg₁ x.2)) =
      ∑ x ∈ (Finset.univ : Finset (ι₁ × ι₂)).erase (i₀, j₀),
        rocIndicator (pos₂ x.1) (neg₂ x.2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact h_agree x.1 x.2 (Finset.ne_of_mem_erase hx)
  rw [hrest]
  rcases h_swap with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [rocIndicator_of_lt h1, rocIndicator_of_gt h2]
    norm_num
  · rw [rocIndicator_of_gt h1, rocIndicator_of_lt h2]
    norm_num

/-- Helper: integer representation of a tie-free `rocIndicator` value. -/
private def rocInt (x y : ℝ) : ℤ :=
  if y < x then 1 else 0

private theorem cast_rocInt_eq_rocIndicator {x y : ℝ} (hne : x ≠ y) :
    (rocInt x y : ℝ) = rocIndicator x y := by
  rcases lt_trichotomy y x with h | rfl | h
  · simp [rocInt, h]
  · exact absurd rfl hne
  · simp [rocInt, not_lt.mpr h.le, rocIndicator_of_gt h]

/-- For tie-free score assignments, any change in `ProbabilityTheory.empiricalAuc` is an exact
integer multiple of `1 / (n_+ * n_-)`. -/
theorem exists_int_empiricalAuc_sub_eq_of_no_ties {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos₁ pos₂ : ι₁ → ℝ) (neg₁ neg₂ : ι₂ → ℝ)
    (h1 : ∀ i j, pos₁ i ≠ neg₁ j) (h2 : ∀ i j, pos₂ i ≠ neg₂ j) :
    ∃ k : ℤ, empiricalAuc pos₁ neg₁ - empiricalAuc pos₂ neg₂ =
      (k : ℝ) / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  refine ⟨(∑ i : ι₁, ∑ j : ι₂, rocInt (pos₁ i) (neg₁ j)) -
      (∑ i : ι₁, ∑ j : ι₂, rocInt (pos₂ i) (neg₂ j)), ?_⟩
  rw [empiricalAuc_def, empiricalAuc_def, ← sub_div]
  push_cast
  congr 1
  have hs1 : (∑ i : ι₁, ∑ j : ι₂, rocIndicator (pos₁ i) (neg₁ j)) =
      ∑ i : ι₁, ∑ j : ι₂, (rocInt (pos₁ i) (neg₁ j) : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (cast_rocInt_eq_rocIndicator (h1 i j)).symm
  have hs2 : (∑ i : ι₁, ∑ j : ι₂, rocIndicator (pos₂ i) (neg₂ j)) =
      ∑ i : ι₁, ∑ j : ι₂, (rocInt (pos₂ i) (neg₂ j) : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (cast_rocInt_eq_rocIndicator (h2 i j)).symm
  rw [hs1, hs2]

/-- Even when arbitrary score ties are present,
`2 * (empiricalAuc pos₁ neg₁ - empiricalAuc pos₂ neg₂)` is an integer multiple of
`1 / (n_+ * n_-)`. -/
theorem exists_int_two_mul_empiricalAuc_sub_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos₁ pos₂ : ι₁ → ℝ) (neg₁ neg₂ : ι₂ → ℝ) :
    ∃ k : ℤ, 2 * (empiricalAuc pos₁ neg₁ - empiricalAuc pos₂ neg₂) =
      (k : ℝ) / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) := by
  let twoRoc : ℝ → ℝ → ℤ := fun x y ↦ if y < x then 2 else if y = x then 1 else 0
  have htwo : ∀ x y : ℝ, (twoRoc x y : ℝ) = 2 * rocIndicator x y := by
    intro x y
    rcases lt_trichotomy y x with h | rfl | h
    · simp [twoRoc, h]
    · simp [twoRoc]
    · simp [twoRoc, not_lt.mpr h.le, ne_of_gt h, rocIndicator_of_gt h]
  refine ⟨(∑ i : ι₁, ∑ j : ι₂, twoRoc (pos₁ i) (neg₁ j)) -
      (∑ i : ι₁, ∑ j : ι₂, twoRoc (pos₂ i) (neg₂ j)), ?_⟩
  rw [empiricalAuc_def, empiricalAuc_def, ← sub_div, mul_div_assoc']
  push_cast
  congr 1
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> rw [Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun j _ ↦ (htwo _ _).symm

/-- Explicit finite witness on `Fin 2` positive and `Fin 2` negative samples showing that
distinct pairwise rankings
(`∃ i j, rocIndicator (pos₁ i) (neg₁ j) ≠ rocIndicator (pos₂ i) (neg₂ j)`) can produce zero net
change in `ProbabilityTheory.empiricalAuc` due to compensating swaps. -/
theorem exists_distinct_rocIndicator_empiricalAuc_eq :
    ∃ (pos₁ pos₂ neg₁ neg₂ : Fin 2 → ℝ),
      (∀ i j, pos₁ i ≠ neg₁ j) ∧
      (∀ i j, pos₂ i ≠ neg₂ j) ∧
      (∃ i j, rocIndicator (pos₁ i) (neg₁ j) ≠ rocIndicator (pos₂ i) (neg₂ j)) ∧
      empiricalAuc pos₁ neg₁ = empiricalAuc pos₂ neg₂ := by
  refine ⟨![2, 2], ![4, 0], ![1, 3], ![1, 3], ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · refine ⟨0, 1, ?_⟩
    have h1 : rocIndicator (![2, 2] (0 : Fin 2)) (![1, 3] (1 : Fin 2)) = 0 :=
      rocIndicator_of_gt (by norm_num)
    have h2 : rocIndicator (![4, 0] (0 : Fin 2)) (![1, 3] (1 : Fin 2)) = 1 :=
      rocIndicator_of_lt (by norm_num)
    rw [h1, h2]
    norm_num
  · rw [empiricalAuc_def, empiricalAuc_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
    rw [rocIndicator_of_lt (by norm_num), rocIndicator_of_gt (by norm_num),
      rocIndicator_of_lt (by norm_num), rocIndicator_of_lt (by norm_num),
      rocIndicator_of_gt (by norm_num), rocIndicator_of_gt (by norm_num)]
    norm_num

/-- Relative binary ROC-AUC change under a single pairwise swap is bounded above by `epsAuc`. -/
theorem relDiff_empiricalAuc_swap_one_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos₁ pos₂ : ι₁ → ℝ) (neg₁ neg₂ : ι₂ → ℝ) (i₀ : ι₁) (j₀ : ι₂) {aucMin : ℝ}
    (h_aucMin : 0 < aucMin) (h_base : aucMin ≤ empiricalAuc pos₁ neg₁)
    (h_agree : ∀ i j, (i, j) ≠ (i₀, j₀) →
      rocIndicator (pos₁ i) (neg₁ j) = rocIndicator (pos₂ i) (neg₂ j))
    (h_swap : (neg₁ j₀ < pos₁ i₀ ∧ pos₂ i₀ < neg₂ j₀) ∨
      (pos₁ i₀ < neg₁ j₀ ∧ neg₂ j₀ < pos₂ i₀)) :
    |empiricalAuc pos₂ neg₂ - empiricalAuc pos₁ neg₁| / |empiricalAuc pos₁ neg₁| ≤
      epsAuc (Fintype.card ι₁) (Fintype.card ι₂) aucMin := by
  have h_pos : 0 < empiricalAuc pos₁ neg₁ := lt_of_lt_of_le h_aucMin h_base
  have hden_pos : 0 < (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
    by_contra! hle
    have h0 : (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) = 0 :=
      le_antisymm hle (by positivity)
    rw [empiricalAuc_def, h0, div_zero] at h_pos
    exact lt_irrefl 0 h_pos
  rw [abs_sub_comm, empiricalAuc_swap_one_abs_sub pos₁ pos₂ neg₁ neg₂ i₀ j₀ h_agree h_swap,
    abs_of_pos h_pos, epsAuc_def, div_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left h_base (by positivity))

/-! ### Multiclass OvR and OvO macro-AUC tolerance scales -/

/-- Ordered pairs `(i, j) : Fin K × Fin K` with `i < j` indexing the `K(K - 1)/2` One-vs-One
binary subproblems. -/
def offDiagPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  (Finset.univ.product Finset.univ).filter fun p ↦ p.1 < p.2

/-- Unfolding formula for `offDiagPairs`. -/
theorem offDiagPairs_def (K : ℕ) :
    offDiagPairs K = (Finset.univ.product Finset.univ).filter fun p ↦ p.1 < p.2 :=
  rfl

/-- Membership characterization for `offDiagPairs`. -/
@[simp, grind =]
theorem mem_offDiagPairs {K : ℕ} {p : Fin K × Fin K} :
    p ∈ offDiagPairs K ↔ p.1 < p.2 := by
  simp [offDiagPairs_def]

/-- For `K ≥ 2`, `offDiagPairs K` is nonempty (containing `(0, 1)`). -/
theorem nonempty_offDiagPairs {K : ℕ} (hK : 2 ≤ K) : (offDiagPairs K).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_offDiagPairs.mpr (by simp [Fin.lt_def])⟩

private theorem empiricalAuc_swap_one_sub {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (pos₁ pos₂ : ι₁ → ℝ) (neg₁ neg₂ : ι₂ → ℝ) (i₀ : ι₁) (j₀ : ι₂)
    (h_agree : ∀ i j, (i, j) ≠ (i₀, j₀) →
      rocIndicator (pos₁ i) (neg₁ j) = rocIndicator (pos₂ i) (neg₂ j)) :
    (neg₁ j₀ < pos₁ i₀ ∧ pos₂ i₀ < neg₂ j₀ →
      empiricalAuc pos₁ neg₁ - empiricalAuc pos₂ neg₂ =
        1 / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) ∧
    (pos₁ i₀ < neg₁ j₀ ∧ neg₂ j₀ < pos₂ i₀ →
      empiricalAuc pos₁ neg₁ - empiricalAuc pos₂ neg₂ =
        -(1 / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)))) := by
  classical
  have hsum_split : ∀ (p : ι₁ → ℝ) (q : ι₂ → ℝ),
      (∑ i : ι₁, ∑ j : ι₂, rocIndicator (p i) (q j)) =
        rocIndicator (p i₀) (q j₀) +
          ∑ x ∈ (Finset.univ : Finset (ι₁ × ι₂)).erase (i₀, j₀),
            rocIndicator (p x.1) (q x.2) := by
    intro p q
    rw [← Fintype.sum_prod_type']
    exact (Finset.add_sum_erase Finset.univ
      (fun x : ι₁ × ι₂ ↦ rocIndicator (p x.1) (q x.2)) (Finset.mem_univ (i₀, j₀))).symm
  have hrest : (∑ x ∈ (Finset.univ : Finset (ι₁ × ι₂)).erase (i₀, j₀),
        rocIndicator (pos₁ x.1) (neg₁ x.2)) =
      ∑ x ∈ (Finset.univ : Finset (ι₁ × ι₂)).erase (i₀, j₀),
        rocIndicator (pos₂ x.1) (neg₂ x.2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact h_agree x.1 x.2 (Finset.ne_of_mem_erase hx)
  constructor
  · rintro ⟨h1, h2⟩
    rw [empiricalAuc_def, empiricalAuc_def, ← sub_div, hsum_split pos₁ neg₁,
      hsum_split pos₂ neg₂, hrest, rocIndicator_of_lt h1, rocIndicator_of_gt h2]
    ring
  · rintro ⟨h1, h2⟩
    rw [empiricalAuc_def, empiricalAuc_def, ← sub_div, hsum_split pos₁ neg₁,
      hsum_split pos₂ neg₂, hrest, rocIndicator_of_gt h1, rocIndicator_of_lt h2]
    ring

/-- Macro-averaged One-vs-Rest (OvR) ROC-AUC across `K` binary OvR classifiers, where
classifier `k` assigns positive scores `pos k` to class `k` and negative scores `neg k` to all
remaining classes `j ≠ k`. -/
def macroOvrAuc {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (pos : (k : Fin K) → ι k → ℝ)
    (neg : (k : Fin K) → ((j : {j : Fin K // j ≠ k}) × ι j.1) → ℝ) : ℝ :=
  (∑ k : Fin K, empiricalAuc (pos k) (neg k)) / (K : ℝ)

/-- Unfolding formula for `macroOvrAuc`. -/
theorem macroOvrAuc_def {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (pos : (k : Fin K) → ι k → ℝ)
    (neg : (k : Fin K) → ((j : {j : Fin K // j ≠ k}) × ι j.1) → ℝ) :
    macroOvrAuc pos neg =
      (∑ k : Fin K, empiricalAuc (pos k) (neg k)) / (K : ℝ) :=
  rfl

/-- Macro-averaged One-vs-One (OvO) ROC-AUC across all `K(K - 1)/2` unordered class pairs, where
for each ordered pair `p ∈ offDiagPairs K` (`p.1 < p.2`), the pairwise binary classifier assigns
positive scores `pos p` to class `p.1` and negative scores `neg p` to class `p.2`. -/
def macroOvoAuc {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (pos : (p : Fin K × Fin K) → ι p.1 → ℝ)
    (neg : (p : Fin K × Fin K) → ι p.2 → ℝ) : ℝ :=
  (∑ p ∈ offDiagPairs K, empiricalAuc (pos p) (neg p)) /
    ((offDiagPairs K).card : ℝ)

/-- Unfolding formula for `macroOvoAuc`. -/
theorem macroOvoAuc_def {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (pos : (p : Fin K × Fin K) → ι p.1 → ℝ)
    (neg : (p : Fin K × Fin K) → ι p.2 → ℝ) :
    macroOvoAuc pos neg =
      (∑ p ∈ offDiagPairs K, empiricalAuc (pos p) (neg p)) /
        ((offDiagPairs K).card : ℝ) :=
  rfl

/-- Hand–Till (2001) multi-class One-vs-One ROC-AUC on predicted class-probability vectors
`prob : (k : Fin K) → ι k → Fin K → ℝ`, averaging both directed pairwise AUCs `A(i | j)` and
`A(j | i)` over all `K(K - 1)/2` unordered class pairs. -/
def handTillOvoAuc {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (prob : (k : Fin K) → ι k → Fin K → ℝ) : ℝ :=
  (∑ p ∈ offDiagPairs K,
      (empiricalAuc (fun i ↦ prob p.1 i p.1) (fun j ↦ prob p.2 j p.1) +
        empiricalAuc (fun j ↦ prob p.2 j p.2) (fun i ↦ prob p.1 i p.2)) / 2) /
    ((offDiagPairs K).card : ℝ)

/-- Unfolding formula for `handTillOvoAuc`. -/
theorem handTillOvoAuc_def {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (prob : (k : Fin K) → ι k → Fin K → ℝ) :
    handTillOvoAuc prob =
      (∑ p ∈ offDiagPairs K,
          (empiricalAuc (fun i ↦ prob p.1 i p.1) (fun j ↦ prob p.2 j p.1) +
            empiricalAuc (fun j ↦ prob p.2 j p.2) (fun i ↦ prob p.1 i p.2)) / 2) /
        ((offDiagPairs K).card : ℝ) :=
  rfl

/-- When pairwise class probabilities sum to `1` on each unordered pair `p ∈ offDiagPairs K`
(e.g., pairwise-normalized Random Forest class probabilities), `handTillOvoAuc` reduces to
`macroOvoAuc`. -/
theorem handTillOvoAuc_eq_macroOvoAuc {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (prob : (k : Fin K) → ι k → Fin K → ℝ)
    (h_sum : ∀ p ∈ offDiagPairs K,
      (∀ i : ι p.1, prob p.1 i p.1 + prob p.1 i p.2 = 1) ∧
        (∀ j : ι p.2, prob p.2 j p.1 + prob p.2 j p.2 = 1)) :
    handTillOvoAuc prob =
      macroOvoAuc (fun p i ↦ prob p.1 i p.1) (fun p j ↦ prob p.2 j p.1) := by
  rw [handTillOvoAuc_def, macroOvoAuc_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hi_sum, hj_sum⟩ := h_sum p hp
  have hswap_eq : empiricalAuc (fun j ↦ prob p.2 j p.2) (fun i ↦ prob p.1 i p.2) =
      empiricalAuc (fun i ↦ prob p.1 i p.1) (fun j ↦ prob p.2 j p.1) := by
    rw [empiricalAuc_def, empiricalAuc_def, Finset.sum_comm]
    have hroc : ∀ (i : ι p.1) (j : ι p.2),
        rocIndicator (prob p.2 j p.2) (prob p.1 i p.2) =
          rocIndicator (prob p.1 i p.1) (prob p.2 j p.1) := fun i j ↦ by
      have hi : prob p.1 i p.2 = 1 - prob p.1 i p.1 := by linarith [hi_sum i]
      have hj : prob p.2 j p.2 = 1 - prob p.2 j p.1 := by linarith [hj_sum j]
      rw [hi, hj]
      rcases lt_trichotomy (prob p.1 i p.1) (prob p.2 j p.1) with hlt | heq | hgt
      · rw [rocIndicator_of_gt (by linarith : 1 - prob p.2 j p.1 < 1 - prob p.1 i p.1),
          rocIndicator_of_gt hlt]
      · rw [heq, rocIndicator_self, rocIndicator_self]
      · rw [rocIndicator_of_lt (by linarith : 1 - prob p.1 i p.1 < 1 - prob p.2 j p.1),
          rocIndicator_of_lt hgt]
    simp_rw [hroc]
    rw [mul_comm (Fintype.card (ι p.2) : ℝ) (Fintype.card (ι p.1) : ℝ)]
  rw [hswap_eq]
  ring

/-- Minimal quantization tolerance scale for macro-averaged OvR ROC-AUC. -/
def epsAucOvr (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) : ℝ :=
  (1 / ((K : ℝ) * aucMin)) *
    Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun k ↦ 1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ)))

/-- Unfolding formula for `epsAucOvr`. -/
theorem epsAucOvr_def (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) :
    epsAucOvr K hK classSize aucMin =
      (1 / ((K : ℝ) * aucMin)) *
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k ↦
            1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ))) :=
  rfl

/-- Conservative (`max`-based) quantization tolerance scale for macro-averaged OvR ROC-AUC. -/
def epsAucOvrMax (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) : ℝ :=
  (1 / ((K : ℝ) * aucMin)) *
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun k ↦ 1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ)))

/-- Unfolding formula for `epsAucOvrMax`. -/
theorem epsAucOvrMax_def (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) :
    epsAucOvrMax K hK classSize aucMin =
      (1 / ((K : ℝ) * aucMin)) *
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k ↦
            1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ))) :=
  rfl

/-- Minimal quantization tolerance scale for macro-averaged OvO ROC-AUC. -/
def epsAucOvo (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) : ℝ :=
  (2 / ((K : ℝ) * ((K - 1 : ℕ) : ℝ) * aucMin)) *
    (offDiagPairs K).inf' (nonempty_offDiagPairs hK)
      (fun p ↦ 1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ)))

/-- Unfolding formula for `epsAucOvo`. -/
theorem epsAucOvo_def (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) :
    epsAucOvo K hK classSize aucMin =
      (2 / ((K : ℝ) * ((K - 1 : ℕ) : ℝ) * aucMin)) *
        (offDiagPairs K).inf' (nonempty_offDiagPairs hK)
          (fun p ↦ 1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ))) :=
  rfl

/-- Conservative (`max`-based) quantization tolerance scale for macro-averaged OvO ROC-AUC. -/
def epsAucOvoMax (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) : ℝ :=
  (2 / ((K : ℝ) * ((K - 1 : ℕ) : ℝ) * aucMin)) *
    (offDiagPairs K).sup' (nonempty_offDiagPairs hK)
      (fun p ↦ 1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ)))

/-- Unfolding formula for `epsAucOvoMax`. -/
theorem epsAucOvoMax_def (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ) (aucMin : ℝ) :
    epsAucOvoMax K hK classSize aucMin =
      (2 / ((K : ℝ) * ((K - 1 : ℕ) : ℝ) * aucMin)) *
        (offDiagPairs K).sup' (nonempty_offDiagPairs hK)
          (fun p ↦ 1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ))) :=
  rfl

/-- Replacing `min` by `max` yields a larger OvR tolerance scale (`epsAucOvr ≤ epsAucOvrMax`). -/
theorem epsAucOvr_le_epsAucOvrMax (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ)
    {aucMin : ℝ} (h_aucMin : 0 < aucMin) :
    epsAucOvr K hK classSize aucMin ≤ epsAucOvrMax K hK classSize aucMin := by
  rw [epsAucOvr_def, epsAucOvrMax_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let z : Fin K := ⟨0, by omega⟩
  exact (Finset.inf'_le _ (Finset.mem_univ z)).trans
    (Finset.le_sup' (fun k : Fin K ↦
      1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ)))
      (Finset.mem_univ z))

/-- Replacing `min` by `max` yields a larger OvO tolerance scale (`epsAucOvo ≤ epsAucOvoMax`). -/
theorem epsAucOvo_le_epsAucOvoMax (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ)
    {aucMin : ℝ} (h_aucMin : 0 < aucMin) :
    epsAucOvo K hK classSize aucMin ≤ epsAucOvoMax K hK classSize aucMin := by
  rw [epsAucOvo_def, epsAucOvoMax_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨p₀, hp₀⟩ := nonempty_offDiagPairs hK
  exact ((offDiagPairs K).inf'_le _ hp₀).trans
    ((offDiagPairs K).le_sup'
      (fun p : Fin K × Fin K ↦ 1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ))) hp₀)

private theorem card_sigma_ne {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)] (k₀ : Fin K) :
    Fintype.card ((j : {j : Fin K // j ≠ k₀}) × ι j.1) =
      (∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι k₀) := by
  rw [Fintype.card_sigma]
  have hsub : (∑ j : {j : Fin K // j ≠ k₀}, Fintype.card (ι j.1)) =
      ∑ j ∈ Finset.univ.erase k₀, Fintype.card (ι j) := by
    refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase k₀)
      (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun a b _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hadd := Finset.sum_erase_add Finset.univ (fun j : Fin K ↦ Fintype.card (ι j))
    (Finset.mem_univ k₀)
  omega

/-- Single-class-vs-rest swap step in macro-averaged OvR ROC-AUC across `K` binary OvR
classifiers lies between `epsAucOvr` and `epsAucOvrMax` (normalized by `aucMin`). -/
theorem macroOvrAuc_swap_one_bounds {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)]
    (pos₁ pos₂ : (k : Fin K) → ι k → ℝ)
    (neg₁ neg₂ : (k : Fin K) → ((j : {j : Fin K // j ≠ k}) × ι j.1) → ℝ)
    (k₀ : Fin K) {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_other : ∀ k, k ≠ k₀ → empiricalAuc (pos₁ k) (neg₁ k) = empiricalAuc (pos₂ k) (neg₂ k))
    (h_swap : |empiricalAuc (pos₁ k₀) (neg₁ k₀) - empiricalAuc (pos₂ k₀) (neg₂ k₀)| =
      1 / ((Fintype.card (ι k₀) : ℝ) *
        (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι k₀) : ℕ) : ℝ))) :
    epsAucOvr K hK (fun k ↦ Fintype.card (ι k)) aucMin ≤
        |macroOvrAuc pos₁ neg₁ - macroOvrAuc pos₂ neg₂| / aucMin ∧
      |macroOvrAuc pos₁ neg₁ - macroOvrAuc pos₂ neg₂| / aucMin ≤
        epsAucOvrMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (∑ k : Fin K, empiricalAuc (pos₁ k) (neg₁ k)) -
        ∑ k : Fin K, empiricalAuc (pos₂ k) (neg₂ k) =
      empiricalAuc (pos₁ k₀) (neg₁ k₀) - empiricalAuc (pos₂ k₀) (neg₂ k₀) := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ empiricalAuc (pos₁ k) (neg₁ k))
        (Finset.mem_univ k₀),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ empiricalAuc (pos₂ k) (neg₂ k))
        (Finset.mem_univ k₀)]
    have hrest : (∑ k ∈ Finset.univ.erase k₀, empiricalAuc (pos₁ k) (neg₁ k)) =
        ∑ k ∈ Finset.univ.erase k₀, empiricalAuc (pos₂ k) (neg₂ k) :=
      Finset.sum_congr rfl fun k hk ↦ h_other k (Finset.ne_of_mem_erase hk)
    rw [hrest]
    ring
  have habs : |macroOvrAuc pos₁ neg₁ - macroOvrAuc pos₂ neg₂| / aucMin =
      (1 / ((K : ℝ) * aucMin)) *
        (1 / ((Fintype.card (ι k₀) : ℝ) *
          (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι k₀) : ℕ) : ℝ))) := by
    rw [macroOvrAuc_def, macroOvrAuc_def, ← sub_div, abs_div, Nat.abs_cast, hsum, h_swap]
    ring
  rw [habs, epsAucOvr_def, epsAucOvrMax_def]
  refine ⟨mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k₀)) (by positivity),
    mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun k : Fin K ↦
        1 / ((Fintype.card (ι k) : ℝ) *
          (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι k) : ℕ) : ℝ)))
        (Finset.mem_univ k₀))
      (by positivity)⟩

/-- Swapping the strict ranking of a single positive-negative pair `(i₀, p₀)` in OvR classifier
`k₀` while preserving all other OvR classifiers' AUCs yields a normalized macro-OvR AUC change
bounded between `epsAucOvr` and `epsAucOvrMax`. -/
theorem macroOvrAuc_swap_one_pair_bounds {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)]
    (pos₁ pos₂ : (k : Fin K) → ι k → ℝ)
    (neg₁ neg₂ : (k : Fin K) → ((j : {j : Fin K // j ≠ k}) × ι j.1) → ℝ)
    (k₀ : Fin K) (i₀ : ι k₀) (p₀ : (j : {j : Fin K // j ≠ k₀}) × ι j.1)
    {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_other : ∀ k, k ≠ k₀ → empiricalAuc (pos₁ k) (neg₁ k) = empiricalAuc (pos₂ k) (neg₂ k))
    (h_agree : ∀ i p, (i, p) ≠ (i₀, p₀) →
      rocIndicator (pos₁ k₀ i) (neg₁ k₀ p) = rocIndicator (pos₂ k₀ i) (neg₂ k₀ p))
    (h_swap : (neg₁ k₀ p₀ < pos₁ k₀ i₀ ∧ pos₂ k₀ i₀ < neg₂ k₀ p₀) ∨
      (pos₁ k₀ i₀ < neg₁ k₀ p₀ ∧ neg₂ k₀ p₀ < pos₂ k₀ i₀)) :
    epsAucOvr K hK (fun k ↦ Fintype.card (ι k)) aucMin ≤
        |macroOvrAuc pos₁ neg₁ - macroOvrAuc pos₂ neg₂| / aucMin ∧
      |macroOvrAuc pos₁ neg₁ - macroOvrAuc pos₂ neg₂| / aucMin ≤
        epsAucOvrMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
  have h_auc_swap := empiricalAuc_swap_one_abs_sub (pos₁ k₀) (pos₂ k₀) (neg₁ k₀) (neg₂ k₀)
    i₀ p₀ h_agree h_swap
  rw [card_sigma_ne k₀] at h_auc_swap
  exact macroOvrAuc_swap_one_bounds hK pos₁ pos₂ neg₁ neg₂ k₀ h_aucMin h_other h_auc_swap

/-- Under a shared multi-class score assignment across all `K` OvR classifiers, flipping the
strict ranking of a single cross-class pair `(i₀ : ι a, j₀ : ι b)` (`a ≠ b`) shifts the
macro-averaged OvR ROC-AUC by `(1 / K) * |1 / (n_a * (n - n_a)) - 1 / (n_b * (n - n_b))|`. -/
theorem macroOvrAuc_shared_swap_one_sub {K : ℕ} {ι : Fin K → Type*} [∀ k, Fintype (ι k)]
    (scores₁ scores₂ : (k : Fin K) → ι k → ℝ) (a b : Fin K) (hab : a ≠ b)
    (i₀ : ι a) (j₀ : ι b)
    (h_agree : ∀ c (i : ι c) d (j : ι d), c ≠ d →
      ((⟨c, i⟩ : (k : Fin K) × ι k) ≠ ⟨a, i₀⟩ ∨ (⟨d, j⟩ : (k : Fin K) × ι k) ≠ ⟨b, j₀⟩) →
      ((⟨c, i⟩ : (k : Fin K) × ι k) ≠ ⟨b, j₀⟩ ∨ (⟨d, j⟩ : (k : Fin K) × ι k) ≠ ⟨a, i₀⟩) →
      rocIndicator (scores₁ c i) (scores₁ d j) = rocIndicator (scores₂ c i) (scores₂ d j))
    (h_swap : (scores₁ b j₀ < scores₁ a i₀ ∧ scores₂ a i₀ < scores₂ b j₀) ∨
      (scores₁ a i₀ < scores₁ b j₀ ∧ scores₂ b j₀ < scores₂ a i₀)) :
    |macroOvrAuc scores₁ (fun _ p ↦ scores₁ p.1.1 p.2) -
        macroOvrAuc scores₂ (fun _ p ↦ scores₂ p.1.1 p.2)| =
      (1 / (K : ℝ)) *
        |1 / ((Fintype.card (ι a) : ℝ) *
            (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι a) : ℕ) : ℝ)) -
          1 / ((Fintype.card (ι b) : ℝ) *
            (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι b) : ℕ) : ℝ))| := by
  let ovrNeg : ((k : Fin K) → ι k → ℝ) → (k : Fin K) →
      ((j : {j : Fin K // j ≠ k}) × ι j.1) → ℝ := fun s _ p ↦ s p.1.1 p.2
  let p₀ : (j : {j : Fin K // j ≠ a}) × ι j.1 := ⟨⟨b, hab.symm⟩, j₀⟩
  let q₀ : (j : {j : Fin K // j ≠ b}) × ι j.1 := ⟨⟨a, hab⟩, i₀⟩
  have h_agree_a : ∀ i p, (i, p) ≠ (i₀, p₀) →
      rocIndicator (scores₁ a i) (ovrNeg scores₁ a p) =
        rocIndicator (scores₂ a i) (ovrNeg scores₂ a p) := by
    rintro i ⟨⟨d, hd⟩, j⟩ hne
    refine h_agree a i d j hd.symm ?_ ?_
    · by_contra! hboth
      obtain ⟨h1, h2⟩ := hboth
      obtain ⟨rfl, hj⟩ := Sigma.ext_iff.mp h2
      have hi : i = i₀ := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hj' : j = j₀ := eq_of_heq hj
      subst hi hj'
      exact hne rfl
    · refine Or.inl fun h1 ↦ hab (Sigma.ext_iff.mp h1).1
  have h_agree_b : ∀ j q, (j, q) ≠ (j₀, q₀) →
      rocIndicator (scores₁ b j) (ovrNeg scores₁ b q) =
        rocIndicator (scores₂ b j) (ovrNeg scores₂ b q) := by
    rintro j ⟨⟨c, hc⟩, i⟩ hne
    refine h_agree b j c i hc.symm ?_ ?_
    · refine Or.inl fun h1 ↦ hab.symm (Sigma.ext_iff.mp h1).1
    · by_contra! hboth
      obtain ⟨h1, h2⟩ := hboth
      obtain ⟨rfl, hi⟩ := Sigma.ext_iff.mp h2
      have hj : j = j₀ := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hi' : i = i₀ := eq_of_heq hi
      subst hj hi'
      exact hne rfl
  have h_other : ∀ k, k ≠ a → k ≠ b →
      empiricalAuc (scores₁ k) (ovrNeg scores₁ k) =
        empiricalAuc (scores₂ k) (ovrNeg scores₂ k) := by
    intro k hka hkb
    rw [empiricalAuc_def, empiricalAuc_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact h_agree k i p.1.1 p.2 p.1.2.symm
      (Or.inl fun h1 ↦ hka (Sigma.ext_iff.mp h1).1)
      (Or.inl fun h1 ↦ hkb (Sigma.ext_iff.mp h1).1)
  have h_sum_split :
      (∑ k : Fin K, empiricalAuc (scores₁ k) (ovrNeg scores₁ k)) -
        ∑ k : Fin K, empiricalAuc (scores₂ k) (ovrNeg scores₂ k) =
      (empiricalAuc (scores₁ a) (ovrNeg scores₁ a) -
          empiricalAuc (scores₂ a) (ovrNeg scores₂ a)) +
        (empiricalAuc (scores₁ b) (ovrNeg scores₁ b) -
          empiricalAuc (scores₂ b) (ovrNeg scores₂ b)) := by
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase Finset.univ
        (fun k ↦ empiricalAuc (scores₁ k) (ovrNeg scores₁ k)) (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ
        (fun k ↦ empiricalAuc (scores₂ k) (ovrNeg scores₂ k)) (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a)
        (fun k ↦ empiricalAuc (scores₁ k) (ovrNeg scores₁ k)) hb_mem,
      ← Finset.add_sum_erase (Finset.univ.erase a)
        (fun k ↦ empiricalAuc (scores₂ k) (ovrNeg scores₂ k)) hb_mem]
    have hrest :
        (∑ k ∈ (Finset.univ.erase a).erase b, empiricalAuc (scores₁ k) (ovrNeg scores₁ k)) =
          ∑ k ∈ (Finset.univ.erase a).erase b, empiricalAuc (scores₂ k) (ovrNeg scores₂ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact h_other k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk)
    rw [hrest]
    ring
  have hsub_a := empiricalAuc_swap_one_sub (scores₁ a) (scores₂ a) (ovrNeg scores₁ a)
    (ovrNeg scores₂ a) i₀ p₀ h_agree_a
  have hsub_b := empiricalAuc_swap_one_sub (scores₁ b) (scores₂ b) (ovrNeg scores₁ b)
    (ovrNeg scores₂ b) j₀ q₀ h_agree_b
  have habs_sum :
      |(∑ k : Fin K, empiricalAuc (scores₁ k) (ovrNeg scores₁ k)) -
          ∑ k : Fin K, empiricalAuc (scores₂ k) (ovrNeg scores₂ k)| =
        |1 / ((Fintype.card (ι a) : ℝ) *
            (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι a) : ℕ) : ℝ)) -
          1 / ((Fintype.card (ι b) : ℝ) *
            (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι b) : ℕ) : ℝ))| := by
    rw [h_sum_split]
    rcases h_swap with h1 | h2
    · have ha1 := hsub_a.1 h1
      have hb1 := hsub_b.2 h1
      rw [card_sigma_ne a] at ha1
      rw [card_sigma_ne b] at hb1
      rw [ha1, hb1, ← sub_eq_add_neg]
    · have ha2 := hsub_a.2 h2
      have hb2 := hsub_b.1 h2
      rw [card_sigma_ne a] at ha2
      rw [card_sigma_ne b] at hb2
      rw [ha2, hb2, neg_add_eq_sub, ← neg_sub, abs_neg]
  rw [macroOvrAuc_def, macroOvrAuc_def, ← sub_div, abs_div, Nat.abs_cast]
  change |(∑ k : Fin K, empiricalAuc (scores₁ k) (ovrNeg scores₁ k)) -
      ∑ k : Fin K, empiricalAuc (scores₂ k) (ovrNeg scores₂ k)| / (K : ℝ) = _
  rw [habs_sum]
  ring

private def fCast (K : ℕ) : Fin K × Fin K ↪ Fin (K + 1) × Fin (K + 1) where
  toFun p := (p.1.castSucc, p.2.castSucc)
  inj' p q h := by
    ext <;> simp only [Prod.mk.injEq, Fin.castSucc_inj] at h ⊢ <;> tauto

@[simp]
private theorem fCast_apply (K : ℕ) (p : Fin K × Fin K) :
    fCast K p = (p.1.castSucc, p.2.castSucc) := rfl

private def fLast (K : ℕ) : Fin K ↪ Fin (K + 1) × Fin (K + 1) where
  toFun i := (i.castSucc, Fin.last K)
  inj' i j h := by
    simpa [Fin.castSucc_inj] using (Prod.ext_iff.mp h).1

@[simp]
private theorem fLast_apply (K : ℕ) (i : Fin K) :
    fLast K i = (i.castSucc, Fin.last K) := rfl

/-- Cardinality of `offDiagPairs K` is `K * (K - 1) / 2`. -/
theorem card_offDiagPairs (K : ℕ) : (offDiagPairs K).card = K * (K - 1) / 2 := by
  induction K with
  | zero => simp [offDiagPairs_def]
  | succ K ih =>
    have hsplit : offDiagPairs (K + 1) =
        (offDiagPairs K).map (fCast K) ∪ (Finset.univ : Finset (Fin K)).map (fLast K) := by
      ext ⟨i, j⟩
      rw [mem_offDiagPairs, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      cases j using Fin.lastCases with
      | cast j' =>
        cases i using Fin.lastCases with
        | cast i' =>
          simp only [fCast_apply, fLast_apply, mem_offDiagPairs, Finset.mem_univ, true_and,
            Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          constructor
          · intro hij
            exact Or.inl ⟨(i', j'), hij, rfl, rfl⟩
          · rintro (⟨⟨a, b⟩, hab, ha, hb⟩ | ⟨a, _, hb⟩) <;> omega
        | last =>
          simp only [fCast_apply, fLast_apply, mem_offDiagPairs, Finset.mem_univ, true_and,
            Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          constructor
          · intro hij
            omega
          · rintro (⟨⟨a, b⟩, _, ha, _⟩ | ⟨a, ha, _⟩) <;> omega
      | last =>
        cases i using Fin.lastCases with
        | cast i' =>
          simp only [fCast_apply, fLast_apply, mem_offDiagPairs, Finset.mem_univ, true_and,
            Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          constructor
          · intro _
            exact Or.inr ⟨i', rfl, trivial⟩
          · rintro (⟨⟨a, b⟩, _, _, hb⟩ | ⟨a, _⟩) <;> omega
        | last =>
          simp only [fCast_apply, fLast_apply, mem_offDiagPairs, Finset.mem_univ, true_and,
            Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          constructor
          · intro hij
            omega
          · rintro (⟨⟨a, b⟩, _, ha, _⟩ | ⟨a, ha, _⟩) <;> omega
    have hdisj : Disjoint ((offDiagPairs K).map (fCast K))
        ((Finset.univ : Finset (Fin K)).map (fLast K)) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      rcases Finset.mem_map.mp h1 with ⟨⟨a, b⟩, _, hab⟩
      rcases Finset.mem_map.mp h2 with ⟨c, _, hc⟩
      have hj1 : b.castSucc = j := (Prod.ext_iff.mp hab).2
      have hj2 : Fin.last K = j := (Prod.ext_iff.mp hc).2
      exact Fin.castSucc_ne_last b (hj1.trans hj2.symm)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_fin, ih]
    cases K with
    | zero => simp
    | succ m =>
      have heven : Even ((m + 1) * m) := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
        · exact ⟨(r + 1) * m, by rw [hr]; ring⟩
      obtain ⟨q, hq⟩ := heven
      have hmul : (m + 1 + 1) * (m + 1) = 2 * (q + (m + 1)) := by
        calc
          (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          _ = (q + q) + 2 * (m + 1) := by rw [hq]
          _ = 2 * (q + (m + 1)) := by ring
      have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hsub2 : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
      rw [hsub1, hq, ← two_mul, Nat.mul_div_cancel_left _ two_pos, hsub2, hmul,
        Nat.mul_div_cancel_left _ two_pos, add_comm]

/-- Single-pair swap step in macro-averaged OvO ROC-AUC across `K(K - 1)/2` binary OvO classifiers
lies between `epsAucOvo` and `epsAucOvoMax` (normalized by `aucMin`). -/
theorem macroOvoAuc_swap_one_bounds {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)]
    (pos₁ pos₂ : (p : Fin K × Fin K) → ι p.1 → ℝ)
    (neg₁ neg₂ : (p : Fin K × Fin K) → ι p.2 → ℝ)
    (p₀ : Fin K × Fin K) (hp₀ : p₀ ∈ offDiagPairs K) {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_other : ∀ p ∈ offDiagPairs K, p ≠ p₀ →
      empiricalAuc (pos₁ p) (neg₁ p) = empiricalAuc (pos₂ p) (neg₂ p))
    (h_swap : |empiricalAuc (pos₁ p₀) (neg₁ p₀) - empiricalAuc (pos₂ p₀) (neg₂ p₀)| =
      1 / ((Fintype.card (ι p₀.1) : ℝ) * (Fintype.card (ι p₀.2) : ℝ))) :
    epsAucOvo K hK (fun k ↦ Fintype.card (ι k)) aucMin ≤
        |macroOvoAuc pos₁ neg₁ - macroOvoAuc pos₂ neg₂| / aucMin ∧
      |macroOvoAuc pos₁ neg₁ - macroOvoAuc pos₂ neg₂| / aucMin ≤
        epsAucOvoMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
  have hcard : ((offDiagPairs K).card : ℝ) = (K : ℝ) * ((K - 1 : ℕ) : ℝ) / 2 := by
    rw [card_offDiagPairs]
    have heven : Even (K * (K - 1)) := by
      rcases Nat.even_or_odd K with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (K - 1), by rw [hr]; ring⟩
      · have hK1 : K - 1 = 2 * r := by omega
        exact ⟨K * r, by rw [hK1]; ring⟩
    obtain ⟨q, hq⟩ := heven
    rw [hq, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
    have hq_real : (K : ℝ) * ((K - 1 : ℕ) : ℝ) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hq
    rw [hq_real]
    ring
  have hsum : (∑ p ∈ offDiagPairs K, empiricalAuc (pos₁ p) (neg₁ p)) -
        ∑ p ∈ offDiagPairs K, empiricalAuc (pos₂ p) (neg₂ p) =
      empiricalAuc (pos₁ p₀) (neg₁ p₀) - empiricalAuc (pos₂ p₀) (neg₂ p₀) := by
    rw [← Finset.add_sum_erase (offDiagPairs K)
        (fun p ↦ empiricalAuc (pos₁ p) (neg₁ p)) hp₀,
      ← Finset.add_sum_erase (offDiagPairs K)
        (fun p ↦ empiricalAuc (pos₂ p) (neg₂ p)) hp₀]
    have hrest : (∑ p ∈ (offDiagPairs K).erase p₀, empiricalAuc (pos₁ p) (neg₁ p)) =
        ∑ p ∈ (offDiagPairs K).erase p₀, empiricalAuc (pos₂ p) (neg₂ p) :=
      Finset.sum_congr rfl fun p hp ↦
        h_other p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    rw [hrest]
    ring
  have habs : |macroOvoAuc pos₁ neg₁ - macroOvoAuc pos₂ neg₂| / aucMin =
      (2 / ((K : ℝ) * ((K - 1 : ℕ) : ℝ) * aucMin)) *
        (1 / ((Fintype.card (ι p₀.1) : ℝ) * (Fintype.card (ι p₀.2) : ℝ))) := by
    rw [macroOvoAuc_def, macroOvoAuc_def, ← sub_div, abs_div, Nat.abs_cast, hsum, h_swap, hcard]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKm_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hK_pos.ne', hKm_pos.ne', h_aucMin.ne']
  rw [habs, epsAucOvo_def, epsAucOvoMax_def]
  refine ⟨mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp₀) (by positivity),
    mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun p : Fin K × Fin K ↦
        1 / ((Fintype.card (ι p.1) : ℝ) * (Fintype.card (ι p.2) : ℝ))) hp₀)
      (by positivity)⟩

/-- Swapping the strict ranking of a single cross-class pair `(i₀ : ι p₀.1, j₀ : ι p₀.2)` in
binary OvO classifier `p₀ ∈ offDiagPairs K` while preserving all other OvO classifiers' AUCs yields
a normalized macro-OvO AUC change bounded between `epsAucOvo` and `epsAucOvoMax`. -/
theorem macroOvoAuc_swap_one_pair_bounds {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)]
    (pos₁ pos₂ : (p : Fin K × Fin K) → ι p.1 → ℝ)
    (neg₁ neg₂ : (p : Fin K × Fin K) → ι p.2 → ℝ)
    (p₀ : Fin K × Fin K) (hp₀ : p₀ ∈ offDiagPairs K) (i₀ : ι p₀.1) (j₀ : ι p₀.2)
    {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_other : ∀ p ∈ offDiagPairs K, p ≠ p₀ →
      empiricalAuc (pos₁ p) (neg₁ p) = empiricalAuc (pos₂ p) (neg₂ p))
    (h_agree : ∀ i j, (i, j) ≠ (i₀, j₀) →
      rocIndicator (pos₁ p₀ i) (neg₁ p₀ j) = rocIndicator (pos₂ p₀ i) (neg₂ p₀ j))
    (h_swap : (neg₁ p₀ j₀ < pos₁ p₀ i₀ ∧ pos₂ p₀ i₀ < neg₂ p₀ j₀) ∨
      (pos₁ p₀ i₀ < neg₁ p₀ j₀ ∧ neg₂ p₀ j₀ < pos₂ p₀ i₀)) :
    epsAucOvo K hK (fun k ↦ Fintype.card (ι k)) aucMin ≤
        |macroOvoAuc pos₁ neg₁ - macroOvoAuc pos₂ neg₂| / aucMin ∧
      |macroOvoAuc pos₁ neg₁ - macroOvoAuc pos₂ neg₂| / aucMin ≤
        epsAucOvoMax K hK (fun k ↦ Fintype.card (ι k)) aucMin :=
  macroOvoAuc_swap_one_bounds hK pos₁ pos₂ neg₁ neg₂ p₀ hp₀ h_aucMin h_other
    (empiricalAuc_swap_one_abs_sub (pos₁ p₀) (pos₂ p₀) (neg₁ p₀) (neg₂ p₀)
      i₀ j₀ h_agree h_swap)

/-- Relative change in macro-averaged OvR ROC-AUC across `K` binary OvR classifiers under a
single-class swap is bounded above by `epsAucOvrMax` whenever the baseline macro-AUC is at least
`aucMin > 0`. -/
theorem relDiff_macroOvrAuc_swap_one_le {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)]
    (pos₁ pos₂ : (k : Fin K) → ι k → ℝ)
    (neg₁ neg₂ : (k : Fin K) → ((j : {j : Fin K // j ≠ k}) × ι j.1) → ℝ)
    (k₀ : Fin K) {aucMin : ℝ} (h_aucMin : 0 < aucMin) (h_base : aucMin ≤ macroOvrAuc pos₁ neg₁)
    (h_other : ∀ k, k ≠ k₀ → empiricalAuc (pos₁ k) (neg₁ k) = empiricalAuc (pos₂ k) (neg₂ k))
    (h_swap : |empiricalAuc (pos₁ k₀) (neg₁ k₀) - empiricalAuc (pos₂ k₀) (neg₂ k₀)| =
      1 / ((Fintype.card (ι k₀) : ℝ) *
        (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι k₀) : ℕ) : ℝ))) :
    |macroOvrAuc pos₂ neg₂ - macroOvrAuc pos₁ neg₁| / |macroOvrAuc pos₁ neg₁| ≤
      epsAucOvrMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
  have h_pos : 0 < macroOvrAuc pos₁ neg₁ := lt_of_lt_of_le h_aucMin h_base
  have h_ub := (macroOvrAuc_swap_one_bounds hK pos₁ pos₂ neg₁ neg₂ k₀ h_aucMin h_other h_swap).2
  rw [abs_sub_comm, abs_of_pos h_pos]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h_aucMin h_base).trans h_ub

/-- Relative change in macro-averaged OvR ROC-AUC under a shared multi-class score assignment when
a single cross-class pair `(i₀ : ι a, j₀ : ι b)` (`a ≠ b`) flips its strict ranking is bounded
above by `epsAucOvrMax` whenever the baseline macro-AUC is at least `aucMin > 0`. -/
theorem relDiff_macroOvrAuc_shared_swap_one_le {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)] (scores₁ scores₂ : (k : Fin K) → ι k → ℝ) (a b : Fin K) (hab : a ≠ b)
    (i₀ : ι a) (j₀ : ι b) {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_base : aucMin ≤ macroOvrAuc scores₁ (fun _ p ↦ scores₁ p.1.1 p.2))
    (h_agree : ∀ c (i : ι c) d (j : ι d), c ≠ d →
      ((⟨c, i⟩ : (k : Fin K) × ι k) ≠ ⟨a, i₀⟩ ∨ (⟨d, j⟩ : (k : Fin K) × ι k) ≠ ⟨b, j₀⟩) →
      ((⟨c, i⟩ : (k : Fin K) × ι k) ≠ ⟨b, j₀⟩ ∨ (⟨d, j⟩ : (k : Fin K) × ι k) ≠ ⟨a, i₀⟩) →
      rocIndicator (scores₁ c i) (scores₁ d j) = rocIndicator (scores₂ c i) (scores₂ d j))
    (h_swap : (scores₁ b j₀ < scores₁ a i₀ ∧ scores₂ a i₀ < scores₂ b j₀) ∨
      (scores₁ a i₀ < scores₁ b j₀ ∧ scores₂ b j₀ < scores₂ a i₀)) :
    |macroOvrAuc scores₂ (fun _ p ↦ scores₂ p.1.1 p.2) -
        macroOvrAuc scores₁ (fun _ p ↦ scores₁ p.1.1 p.2)| /
        |macroOvrAuc scores₁ (fun _ p ↦ scores₁ p.1.1 p.2)| ≤
      epsAucOvrMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
  have h_pos : 0 < macroOvrAuc scores₁ (fun _ p ↦ scores₁ p.1.1 p.2) :=
    lt_of_lt_of_le h_aucMin h_base
  have hsub := macroOvrAuc_shared_swap_one_sub scores₁ scores₂ a b hab i₀ j₀ h_agree h_swap
  let term : Fin K → ℝ := fun k ↦
    1 / ((Fintype.card (ι k) : ℝ) *
      (((∑ j : Fin K, Fintype.card (ι j)) - Fintype.card (ι k) : ℕ) : ℝ))
  have h_abs_le_max : |term a - term b| ≤ max (term a) (term b) := by
    have ha_nn : 0 ≤ term a := by positivity
    have hb_nn : 0 ≤ term b := by positivity
    rcases le_total (term a) (term b) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]
      linarith
  have h_max_le_sup : max (term a) (term b) ≤
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ term :=
    max_le (Finset.le_sup' term (Finset.mem_univ a)) (Finset.le_sup' term (Finset.mem_univ b))
  have h_ub : |macroOvrAuc scores₁ (fun _ p ↦ scores₁ p.1.1 p.2) -
        macroOvrAuc scores₂ (fun _ p ↦ scores₂ p.1.1 p.2)| / aucMin ≤
      epsAucOvrMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
    rw [hsub, epsAucOvrMax_def]
    have hmul : ((1 / (K : ℝ)) * |term a - term b|) / aucMin =
        (1 / ((K : ℝ) * aucMin)) * |term a - term b| := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (h_abs_le_max.trans h_max_le_sup) (by positivity)
  rw [abs_sub_comm, abs_of_pos h_pos]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h_aucMin h_base).trans h_ub

/-- Explicit non-degenerate 3-class witness (`Fin 3`, 2 samples per class) demonstrating joint
satisfiability of `macroOvrAuc_swap_one_bounds`, `macroOvrAuc_swap_one_pair_bounds`, and
`relDiff_macroOvrAuc_swap_one_le` on nonempty classes. -/
theorem exists_macroOvrAuc_swap_one_witness :
    ∃ (pos₁ pos₂ : (k : Fin 3) → Fin 2 → ℝ)
      (neg₁ neg₂ : (k : Fin 3) → ((_ : {j : Fin 3 // j ≠ k}) × Fin 2) → ℝ)
      (k₀ : Fin 3) (i₀ : Fin 2) (p₀ : (_ : {j : Fin 3 // j ≠ k₀}) × Fin 2),
      0 < macroOvrAuc pos₁ neg₁ ∧
      (∀ k, k ≠ k₀ → empiricalAuc (pos₁ k) (neg₁ k) = empiricalAuc (pos₂ k) (neg₂ k)) ∧
      (∀ i p, (i, p) ≠ (i₀, p₀) →
        rocIndicator (pos₁ k₀ i) (neg₁ k₀ p) = rocIndicator (pos₂ k₀ i) (neg₂ k₀ p)) ∧
      (neg₁ k₀ p₀ < pos₁ k₀ i₀ ∧ pos₂ k₀ i₀ < neg₂ k₀ p₀) ∧
      |empiricalAuc (pos₁ k₀) (neg₁ k₀) - empiricalAuc (pos₂ k₀) (neg₂ k₀)| =
        1 / ((Fintype.card (Fin 2) : ℝ) *
          (((∑ _ : Fin 3, Fintype.card (Fin 2)) - Fintype.card (Fin 2) : ℕ) : ℝ)) := by
  let pos₁ : (k : Fin 3) → Fin 2 → ℝ := fun _ ↦ ![3, 4]
  let neg₁ : (k : Fin 3) → ((_ : {j : Fin 3 // j ≠ k}) × Fin 2) → ℝ := fun _ _ ↦ 1
  let p₀ : (_ : {j : Fin 3 // j ≠ (0 : Fin 3)}) × Fin 2 := ⟨⟨1, by decide⟩, 0⟩
  let pos₂ : (k : Fin 3) → Fin 2 → ℝ := Fin.cases ![2, 4] (fun _ ↦ ![3, 4])
  let neg₂ : (k : Fin 3) → ((_ : {j : Fin 3 // j ≠ k}) × Fin 2) → ℝ :=
    Fin.cases (fun p ↦ if p = p₀ then 3 else 1) (fun _ _ ↦ 1)
  have h_agree : ∀ i p, (i, p) ≠ ((0 : Fin 2), p₀) →
      rocIndicator (pos₁ 0 i) (neg₁ 0 p) = rocIndicator (pos₂ 0 i) (neg₂ 0 p) := by
    intro i p hne
    have h1 : rocIndicator (pos₁ 0 i) (neg₁ 0 p) = 1 := by
      apply rocIndicator_of_lt
      fin_cases i <;> norm_num [pos₁, neg₁]
    have h2 : rocIndicator (pos₂ 0 i) (neg₂ 0 p) = 1 := by
      apply rocIndicator_of_lt
      fin_cases i
      · have hp : p ≠ p₀ := fun h ↦ hne (Prod.ext rfl h)
        change (if p = p₀ then (3 : ℝ) else 1) < (![2, 4] (0 : Fin 2))
        rw [ite_eq_right hp]
        norm_num
      · change (if p = p₀ then (3 : ℝ) else 1) < (![2, 4] (1 : Fin 2))
        split_ifs <;> norm_num
    rw [h1, h2]
  have h_swap1 : neg₁ 0 p₀ < pos₁ 0 0 ∧ pos₂ 0 0 < neg₂ 0 p₀ :=
    ⟨by norm_num [pos₁, neg₁], by
      change (![2, 4] (0 : Fin 2)) < (if p₀ = p₀ then (3 : ℝ) else 1)
      norm_num⟩
  refine ⟨pos₁, pos₂, neg₁, neg₂, 0, 0, p₀, ?_, ?_, h_agree, h_swap1, ?_⟩
  · have h_auc_one : ∀ k : Fin 3, empiricalAuc (pos₁ k) (neg₁ k) = 1 := by
      intro k
      rw [empiricalAuc_def]
      have hroc : ∀ (i : Fin 2) (p : (j : {j : Fin 3 // j ≠ k}) × Fin 2),
          rocIndicator (pos₁ k i) (neg₁ k p) = 1 := by
        intro i p
        apply rocIndicator_of_lt
        fin_cases i <;> norm_num [pos₁, neg₁]
      simp_rw [hroc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard_pos : (0 : ℝ) <
          (Fintype.card (Fin 2) : ℝ) *
            (Fintype.card ((j : {j : Fin 3 // j ≠ k}) × Fin 2) : ℝ) := by
        rw [card_sigma_ne (ι := fun _ : Fin 3 ↦ Fin 2) k]
        norm_num
      exact div_self hcard_pos.ne'
    rw [macroOvrAuc_def]
    simp_rw [h_auc_one]
    norm_num
  · intro k hk
    cases k using Fin.cases with
    | zero => exact absurd rfl hk
    | succ k' => rfl
  · have h_sub := empiricalAuc_swap_one_abs_sub (pos₁ 0) (pos₂ 0) (neg₁ 0) (neg₂ 0) 0 p₀
      h_agree (Or.inl h_swap1)
    rwa [card_sigma_ne (ι := fun _ : Fin 3 ↦ Fin 2) 0] at h_sub

/-- Explicit non-degenerate 3-class witness (`Fin 3`, 2 samples per class) demonstrating joint
satisfiability of `macroOvoAuc_swap_one_bounds`, `macroOvoAuc_swap_one_pair_bounds`, and
`relDiff_macroOvoAuc_swap_one_le` across `K(K - 1)/2 = 3` binary OvO classifiers on nonempty
classes. -/
theorem exists_macroOvoAuc_swap_one_witness :
    ∃ (pos₁ pos₂ : (p : Fin 3 × Fin 3) → Fin 2 → ℝ)
      (neg₁ neg₂ : (p : Fin 3 × Fin 3) → Fin 2 → ℝ)
      (p₀ : Fin 3 × Fin 3) (i₀ : Fin 2) (j₀ : Fin 2),
      p₀ ∈ offDiagPairs 3 ∧
      0 < macroOvoAuc (ι := fun _ ↦ Fin 2) pos₁ neg₁ ∧
      (∀ p ∈ offDiagPairs 3, p ≠ p₀ →
        empiricalAuc (pos₁ p) (neg₁ p) = empiricalAuc (pos₂ p) (neg₂ p)) ∧
      (∀ i j, (i, j) ≠ (i₀, j₀) →
        rocIndicator (pos₁ p₀ i) (neg₁ p₀ j) = rocIndicator (pos₂ p₀ i) (neg₂ p₀ j)) ∧
      (neg₁ p₀ j₀ < pos₁ p₀ i₀ ∧ pos₂ p₀ i₀ < neg₂ p₀ j₀) ∧
      |empiricalAuc (pos₁ p₀) (neg₁ p₀) - empiricalAuc (pos₂ p₀) (neg₂ p₀)| =
        1 / ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) := by
  let p₀ : Fin 3 × Fin 3 := (0, 1)
  have hp₀ : p₀ ∈ offDiagPairs 3 := mem_offDiagPairs.mpr (by decide)
  let pos₁ : (p : Fin 3 × Fin 3) → Fin 2 → ℝ := fun _ ↦ ![3, 4]
  let neg₁ : (p : Fin 3 × Fin 3) → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let pos₂ : (p : Fin 3 × Fin 3) → Fin 2 → ℝ := fun p ↦ if p = p₀ then ![2, 4] else ![3, 4]
  let neg₂ : (p : Fin 3 × Fin 3) → Fin 2 → ℝ := fun p ↦ if p = p₀ then ![3, 1] else ![1, 1]
  have h_agree : ∀ i j, (i, j) ≠ ((0 : Fin 2), (0 : Fin 2)) →
      rocIndicator (pos₁ p₀ i) (neg₁ p₀ j) = rocIndicator (pos₂ p₀ i) (neg₂ p₀ j) := by
    intro i j hne
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · change rocIndicator 3 1 = rocIndicator 2 1
      rw [rocIndicator_of_lt (by norm_num), rocIndicator_of_lt (by norm_num)]
    · change rocIndicator 4 1 = rocIndicator 4 3
      rw [rocIndicator_of_lt (by norm_num), rocIndicator_of_lt (by norm_num)]
    · rfl
  have h_swap1 : neg₁ p₀ 0 < pos₁ p₀ 0 ∧ pos₂ p₀ 0 < neg₂ p₀ 0 := by
    change (1 : ℝ) < 3 ∧ (2 : ℝ) < 3
    norm_num
  refine ⟨pos₁, pos₂, neg₁, neg₂, p₀, 0, 0, hp₀, ?_, ?_, h_agree, h_swap1,
    empiricalAuc_swap_one_abs_sub (pos₁ p₀) (pos₂ p₀) (neg₁ p₀) (neg₂ p₀) 0 0
      h_agree (Or.inl h_swap1)⟩
  · have h_auc_01 : 0 < empiricalAuc (pos₁ p₀) (neg₁ p₀) := by
      rw [empiricalAuc_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      change (0 : ℝ) < ((rocIndicator 3 1 + rocIndicator 3 1) +
        (rocIndicator 4 1 + rocIndicator 4 1)) /
        ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ))
      rw [rocIndicator_of_lt (by norm_num : (1 : ℝ) < 3),
        rocIndicator_of_lt (by norm_num : (1 : ℝ) < 4)]
      norm_num
    rw [macroOvoAuc_def (ι := fun _ ↦ Fin 2), card_offDiagPairs]
    have hsum_pos : 0 < ∑ p ∈ offDiagPairs 3, empiricalAuc (pos₁ p) (neg₁ p) :=
      Finset.sum_pos' (fun p _ ↦ empiricalAuc_nonneg _ _) ⟨p₀, hp₀, h_auc_01⟩
    positivity
  · intro p _ hne
    simp only [pos₁, neg₁, pos₂, neg₂, ite_eq_right hne]

/-- Relative change in macro-averaged OvO ROC-AUC across `K(K - 1)/2` binary OvO classifiers under
a single-pair swap is bounded above by `epsAucOvoMax` whenever the baseline macro-AUC is at least
`aucMin > 0`. -/
theorem relDiff_macroOvoAuc_swap_one_le {K : ℕ} (hK : 2 ≤ K) {ι : Fin K → Type*}
    [∀ k, Fintype (ι k)]
    (pos₁ pos₂ : (p : Fin K × Fin K) → ι p.1 → ℝ)
    (neg₁ neg₂ : (p : Fin K × Fin K) → ι p.2 → ℝ)
    (p₀ : Fin K × Fin K) (hp₀ : p₀ ∈ offDiagPairs K) {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_base : aucMin ≤ macroOvoAuc pos₁ neg₁)
    (h_other : ∀ p ∈ offDiagPairs K, p ≠ p₀ →
      empiricalAuc (pos₁ p) (neg₁ p) = empiricalAuc (pos₂ p) (neg₂ p))
    (h_swap : |empiricalAuc (pos₁ p₀) (neg₁ p₀) - empiricalAuc (pos₂ p₀) (neg₂ p₀)| =
      1 / ((Fintype.card (ι p₀.1) : ℝ) * (Fintype.card (ι p₀.2) : ℝ))) :
    |macroOvoAuc pos₂ neg₂ - macroOvoAuc pos₁ neg₁| / |macroOvoAuc pos₁ neg₁| ≤
      epsAucOvoMax K hK (fun k ↦ Fintype.card (ι k)) aucMin := by
  have h_pos : 0 < macroOvoAuc pos₁ neg₁ := lt_of_lt_of_le h_aucMin h_base
  have h_ub :=
    (macroOvoAuc_swap_one_bounds hK pos₁ pos₂ neg₁ neg₂ p₀ hp₀ h_aucMin h_other h_swap).2
  rw [abs_sub_comm, abs_of_pos h_pos]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h_aucMin h_base).trans h_ub

/-! ### Balanced-class simplifications and asymptotic comparisons -/

/-- Under balanced class counts `n_i = n / K` (`K ≥ 2`, `n > 0`), the OvR scale simplifies to
`K / ((K - 1) * n² * auc_min)`. -/
theorem epsAucOvr_balanced (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ)
    {n : ℕ} (hn : 0 < n) {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_bal : ∀ k : Fin K, (classSize k : ℝ) = (n : ℝ) / (K : ℝ)) :
    epsAucOvr K hK classSize aucMin =
      (K : ℝ) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : (∑ j : Fin K, classSize j : ℕ) = n := by
    have hreal : ((∑ j : Fin K, classSize j : ℕ) : ℝ) = (n : ℝ) := by
      push_cast
      simp_rw [h_bal, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hK_pos.ne']
    exact Nat.cast_injective hreal
  have hterm : ∀ k : Fin K,
      1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ)) =
        (K : ℝ) ^ 2 / (((K : ℝ) - 1) * (n : ℝ) ^ 2) := by
    intro k
    have hle : classSize k ≤ ∑ j : Fin K, classSize j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    rw [Nat.cast_sub hle, hsum, h_bal k]
    field_simp [hK_pos.ne', hKm_pos.ne', hn_pos.ne']
  rw [epsAucOvr_def]
  have hinf : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun k ↦ 1 / ((classSize k : ℝ) * (((∑ j : Fin K, classSize j) - classSize k : ℕ) : ℝ))) =
      (K : ℝ) ^ 2 / (((K : ℝ) - 1) * (n : ℝ) ^ 2) := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq (hterm ⟨0, by omega⟩)
    · exact Finset.le_inf' _ _ fun k _ ↦ (hterm k).ge
  rw [hinf]
  field_simp [hK_pos.ne', hKm_pos.ne', hn_pos.ne', h_aucMin.ne']

/-- Under balanced class counts `n_i = n / K` (`K ≥ 2`, `n > 0`), the OvO scale simplifies to
`2K / ((K - 1) * n² * auc_min)`. -/
theorem epsAucOvo_balanced (K : ℕ) (hK : 2 ≤ K) (classSize : Fin K → ℕ)
    {n : ℕ} (hn : 0 < n) {aucMin : ℝ} (h_aucMin : 0 < aucMin)
    (h_bal : ∀ k : Fin K, (classSize k : ℝ) = (n : ℝ) / (K : ℝ)) :
    epsAucOvo K hK classSize aucMin =
      (2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKm_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hterm : ∀ p : Fin K × Fin K,
      1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ)) = (K : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    intro p
    rw [h_bal p.1, h_bal p.2]
    field_simp [hK_pos.ne', hn_pos.ne']
  rw [epsAucOvo_def]
  have hinf : (offDiagPairs K).inf' (nonempty_offDiagPairs hK)
      (fun p ↦ 1 / ((classSize p.1 : ℝ) * (classSize p.2 : ℝ))) =
      (K : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    obtain ⟨p₀, hp₀⟩ := nonempty_offDiagPairs hK
    refine le_antisymm ?_ ?_
    · exact ((offDiagPairs K).inf'_le _ hp₀).trans_eq (hterm p₀)
    · exact Finset.le_inf' (nonempty_offDiagPairs hK) _ fun p _ ↦ (hterm p).ge
  rw [hinf, hKm_cast]
  field_simp [hK_pos.ne', hKm_pos.ne', hn_pos.ne', h_aucMin.ne']

/-- Explicit balanced `K`-class configuration (`n_k = m` for all `k : Fin K`, `n = K * m`)
demonstrating joint satisfiability of `epsAucOvr_balanced` and `epsAucOvo_balanced` for every
`K ≥ 2` and `m ≥ 1`. -/
theorem exists_balanced_classSize_witness (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (classSize : Fin K → ℕ) (n : ℕ),
      0 < n ∧
      (∀ k : Fin K, (classSize k : ℝ) = (n : ℝ) / (K : ℝ)) ∧
      (∀ aucMin : ℝ, 0 < aucMin →
        epsAucOvr K hK classSize aucMin =
          (K : ℝ) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin) ∧
        epsAucOvo K hK classSize aucMin =
          (2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) := by
  have hn_pos : 0 < K * m := Nat.mul_pos (by omega) hm
  have hbal : ∀ k : Fin K, ((fun _ : Fin K ↦ m) k : ℝ) = ((K * m : ℕ) : ℝ) / (K : ℝ) := by
    intro _
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hK_ne]
  exact ⟨fun _ ↦ m, K * m, hn_pos, hbal, fun aucMin h_aucMin ↦
    ⟨epsAucOvr_balanced K hK (fun _ ↦ m) hn_pos h_aucMin hbal,
     epsAucOvo_balanced K hK (fun _ ↦ m) hn_pos h_aucMin hbal⟩⟩

/-- At `K = 2`, the balanced OvO tolerance scale coincides with the binary balanced ROC-AUC scale
`4 / (n² * auc_min)`. -/
theorem epsAucOvo_balanced_two_eq (m : ℕ) (hm : 0 < m) {aucMin : ℝ} (h_aucMin : 0 < aucMin) :
    (2 * ((2 : ℕ) : ℝ)) / ((((2 : ℕ) : ℝ) - 1) * ((2 * m : ℕ) : ℝ) ^ 2 * aucMin) =
      epsAuc m m aucMin := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [epsAuc_def]
  push_cast
  field_simp [hm_pos.ne', h_aucMin.ne']
  ring

/-- Direct equality at `K = 2` under balanced class sizes `n_0 = n_1 = m` (`m > 0`):
`epsAucOvo 2 _ (fun _ ↦ m) aucMin = epsAuc m m aucMin`. -/
theorem epsAucOvo_two_const_eq_epsAuc (m : ℕ) (hm : 0 < m) {aucMin : ℝ} (h_aucMin : 0 < aucMin) :
    epsAucOvo 2 (by decide) (fun _ ↦ m) aucMin = epsAuc m m aucMin := by
  have hn : 0 < 2 * m := Nat.mul_pos two_pos hm
  have hbal : ∀ k : Fin 2, ((fun _ : Fin 2 ↦ m) k : ℝ) = ((2 * m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    intro _
    push_cast
    ring
  exact (epsAucOvo_balanced 2 (by decide) (fun _ ↦ m) hn h_aucMin hbal).trans
    (epsAucOvo_balanced_two_eq m hm h_aucMin)

/-- For `K > 2`, the balanced OvO tolerance scale `2K / ((K - 1) * n² * auc_min)` is strictly
smaller than the binary balanced scale `4 / (n² * auc_min)`. -/
theorem epsAucOvo_balanced_lt_epsAuc {K : ℕ} (hK : 2 < K) {n : ℕ} (hn : 0 < n)
    {aucMin : ℝ} (h_aucMin : 0 < aucMin) :
    (2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin) <
      4 / ((n : ℝ) ^ 2 * aucMin) := by
  have hK_gt : (2 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 * aucMin := by positivity
  rw [div_lt_div_iff₀ (by positivity) hden_pos]
  nlinarith

/-- For `K ≥ 2`, the balanced OvR tolerance scale `K / ((K - 1) * n² * auc_min)` is strictly
smaller than the binary balanced scale `4 / (n² * auc_min)`. -/
theorem epsAucOvr_balanced_lt_epsAuc {K : ℕ} (hK : 2 ≤ K) {n : ℕ} (hn : 0 < n)
    {aucMin : ℝ} (h_aucMin : 0 < aucMin) :
    (K : ℝ) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin) <
      4 / ((n : ℝ) ^ 2 * aucMin) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 * aucMin := by positivity
  rw [div_lt_div_iff₀ (by positivity) hden_pos]
  nlinarith

/-- The accuracy tolerance scale `epsAcc n accMin` decays at exact order `Θ(1 / n)` as
`n → ∞`. -/
theorem isTheta_epsAcc_inv {accMin : ℝ} (h_accMin : 0 < accMin) :
    (fun n : ℕ ↦ epsAcc n accMin) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have heq : (fun n : ℕ ↦ epsAcc n accMin) = fun n : ℕ ↦ accMin⁻¹ * (n : ℝ)⁻¹ := by
    ext n
    rw [epsAcc_def]
    ring
  rw [heq]
  exact (isTheta_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).const_mul_left (inv_ne_zero h_accMin.ne')

/-- Under class balance, the OvR ROC-AUC tolerance scale decays at exact order `Θ(1 / n²)` as
`n → ∞`. -/
theorem isTheta_epsAucOvr_balanced_inv_sq {K : ℕ} (hK : 2 ≤ K) {aucMin : ℝ}
    (h_aucMin : 0 < aucMin) :
    (fun n : ℕ ↦ (K : ℝ) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) =Θ[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hc_ne : (K : ℝ) / (((K : ℝ) - 1) * aucMin) ≠ 0 := by positivity
  have heq : (fun n : ℕ ↦ (K : ℝ) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) =
      fun n : ℕ ↦ ((K : ℝ) / (((K : ℝ) - 1) * aucMin)) * ((n : ℝ) ^ 2)⁻¹ := by
    ext n
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [heq]
  exact (isTheta_refl (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop).const_mul_left hc_ne

/-- Under class balance, the OvO ROC-AUC tolerance scale decays at exact order `Θ(1 / n²)` as
`n → ∞`. -/
theorem isTheta_epsAucOvo_balanced_inv_sq {K : ℕ} (hK : 2 ≤ K) {aucMin : ℝ}
    (h_aucMin : 0 < aucMin) :
    (fun n : ℕ ↦ (2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) =Θ[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hc_ne : (2 * (K : ℝ)) / (((K : ℝ) - 1) * aucMin) ≠ 0 := by positivity
  have heq : (fun n : ℕ ↦ (2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) =
      fun n : ℕ ↦ ((2 * (K : ℝ)) / (((K : ℝ) - 1) * aucMin)) * ((n : ℝ) ^ 2)⁻¹ := by
    ext n
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [heq]
  exact (isTheta_refl (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop).const_mul_left hc_ne

/-- Ratio of the balanced ROC-AUC scale (`Θ(1 / n²)`) to the accuracy scale (`Θ(1 / n)`) tends
to `0` as `n → ∞`. -/
theorem tendsto_epsAucOvo_balanced_div_epsAcc {K : ℕ} (hK : 2 ≤ K) {accMin aucMin : ℝ}
    (h_accMin : 0 < accMin) (h_aucMin : 0 < aucMin) :
    Tendsto (fun n : ℕ ↦
        ((2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) / epsAcc n accMin)
      atTop (nhds 0) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hev : (fun n : ℕ ↦
        ((2 * (K : ℝ)) / (((K : ℝ) - 1) * (n : ℝ) ^ 2 * aucMin)) / epsAcc n accMin) =ᶠ[atTop]
      fun n : ℕ ↦ ((2 * (K : ℝ) * accMin) / (((K : ℝ) - 1) * aucMin)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [epsAcc_def]
    field_simp [hn_pos.ne', hKm_pos.ne', h_accMin.ne', h_aucMin.ne']
  rw [tendsto_congr' hev]
  exact tendsto_const_div_atTop_nhds_zero_nat _

end Papers.arxiv_2606_03549
