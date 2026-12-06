module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Kittler, Sara Atito, Muhammad Awais,
   "Information theoretic underpinning of self-supervised learning by clustering",
   arXiv:2605.11870 (v1), https://arxiv.org/abs/2605.11870. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11870.Preliminaries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Regularised KL Divergence and Closed-Form Inverse-Prior Teacher Update

Formalizes Section 4 (`\label{rem}`) of Kittler, Atito, and Awais (`arXiv:2605.11870v1`),
establishing the cluster prior distribution and its Shannon entropy upper bound (`\label{it11}`),
the entropy-regularised and simplex-penalised Kullback-Leibler objectives (`\label{rem1}`,
`\label{rem11}`), equivalence of student optimization to cross-entropy minimization
(`\label{rem21}`), exact partial derivatives and stationarity conditions (`\label{it6}`,
`\label{it70}`), and the closed-form inverse-prior teacher assignment update (`\label{it73}`,
`\label{it9a}`, `\label{it9b}`).

## Main declarations

- `Papers.«arxiv-2605.11870».clusterPrior`: empirical cluster prior
  $Q(y) = \frac{1}{N} \sum_{j=1}^N Q(y \mid z_j)$ (`\label{it11}`).
- `Papers.«arxiv-2605.11870».clusterPriorEntropy`: Shannon entropy of `clusterPrior`, bounded by
  $\log K$ with equality if and only if $Q(y) = 1/K$ for all $y$.
- `Papers.«arxiv-2605.11870».regularisedKLUnconstrained` and
  `Papers.«arxiv-2605.11870».regularisedKL`: entropy-regularised KL objectives (`\label{rem1}`,
  `\label{rem11}`).
- `Papers.«arxiv-2605.11870».studentCrossEntropy`: student cross-entropy objective
  (`\label{rem21}`).
- `Papers.«arxiv-2605.11870».hasDerivAt_regularisedKL_entry` and
  `Papers.«arxiv-2605.11870».normalized_inversePrior_of_proportional`: exact coordinate derivative
  of `\label{rem11}` and normalized inverse-prior stationarity solution (`\label{it70}`,
  `\label{it73}`).
- `Papers.«arxiv-2605.11870».teacherRawPosterior` and
  `Papers.«arxiv-2605.11870».teacherNormPosterior`: raw and simplex-normalized inverse-prior
  teacher updates (`\label{it9a}`, `\label{it9b}`).

## Source correspondence

- `sec/regularisedEM.tex:10-16` (`\label{it11}`): `clusterPrior`, `clusterPriorEntropy`,
  `clusterPriorEntropy_le_log_card`, `clusterPriorEntropy_eq_log_card_iff`
- `sec/regularisedEM.tex:19-26` (`\label{rem1}`): `regularisedKLUnconstrained`,
  `regularisedKLUnconstrained_eq_datasetKLDiv_sub_entropy`
- `sec/regularisedEM.tex:29-36` (`\label{rem11}`): `regularisedKL`
- `sec/regularisedEM.tex:40-43` (`\label{rem21}`): `studentCrossEntropy`,
  `regularisedKL_sub_studentCrossEntropy_eq`
- `sec/regularisedEM.tex:54-80` (`\label{it6}`, `\label{it70}`, `\label{it73}`):
  `hasDerivAt_regularisedKL_entry`, `stationary_regularisedKL_iff`,
  `normalized_inversePrior_of_proportional`
- `sec/regularisedEM.tex:94-105` (`\label{it9a}`, `\label{it9b}`): `teacherRawPosterior`,
  `teacherNormPosterior`, `mean_teacherRawPosterior_eq_one`,
  `teacherNormPosterior_eq_self_of_uniform_prior`

## Formalization notes

Equation (12) (`sec/regularisedEM.tex:56-58`) omits the additive constant $\log N$ from
$\frac{\partial}{\partial Q(y \mid z_m)}\sum_{y'} S_{y'}\log S_{y'}$ and writes the dataset-averaged
sum $\sum_{y'=1}^K \frac{1}{N}\sum_{j=1}^N Q(y' \mid z_j)$ in place of the point simplex sum
$\sum_{y'=1}^K Q(y' \mid z_m) - 1$. Both expressions depend only on $m$ and $N$ (not on $y$) and
therefore yield the exact same normalized inverse-prior assignment in Eq. (14). See
`README.md#formalization-notes` and `Papers/arxiv_2605_11870/Errata.lean`.
-/

namespace Papers.arxiv_2605_11870

open Finset Real

public section

section ClusterPrior

variable {ι κ : Type*} [Fintype ι]

/-- Empirical cluster prior `Q(y) = (1 / N) * ∑ j, Q(y | z_j)` over a finite dataset indexed by
`ι`. -/
noncomputable def clusterPrior (Q : ι → κ → ℝ) (y : κ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Q j y

lemma clusterPrior_def (Q : ι → κ → ℝ) (y : κ) :
    clusterPrior Q y = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Q j y := by
  exact rfl

@[simp]
lemma clusterPrior_apply (Q : ι → κ → ℝ) (y : κ) :
    clusterPrior Q y = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Q j y := by
  exact rfl

lemma clusterPrior_nonneg {Q : ι → κ → ℝ} (hQ : ∀ j y, 0 ≤ Q j y) (y : κ) :
    0 ≤ clusterPrior Q y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ hQ j y)

lemma clusterPrior_pos [Nonempty ι] {Q : ι → κ → ℝ} (hQ : ∀ j y, 0 < Q j y) (y : κ) :
    0 < clusterPrior Q y :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun j _ ↦ hQ j y) Finset.univ_nonempty)

theorem sum_clusterPrior [Nonempty ι] [Fintype κ] {Q : ι → κ → ℝ}
    (hQsum : ∀ j : ι, ∑ y : κ, Q j y = 1) :
    ∑ y : κ, clusterPrior Q y = 1 := by
  simp only [clusterPrior_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hQsum]

theorem isSimplexWeightOn_clusterPrior [Nonempty ι] [Fintype κ] {Q : ι → κ → ℝ}
    (hQ : ∀ j : ι, (Finset.univ : Finset κ).IsSimplexWeightOn (Q j)) :
    (Finset.univ : Finset κ).IsSimplexWeightOn (clusterPrior Q) := by
  simp only [Finset.isSimplexWeightOn_iff] at hQ ⊢
  exact ⟨fun y _ ↦ clusterPrior_nonneg (fun j c ↦ (hQ j).1 c (Finset.mem_univ c)) y,
    sum_clusterPrior (fun j ↦ (hQ j).2)⟩

/-- Shannon entropy `-∑ y, Q(y) * log Q(y)` of the empirical cluster prior `clusterPrior Q`. -/
noncomputable def clusterPriorEntropy [Fintype κ] (Q : ι → κ → ℝ) : ℝ :=
  ∑ y : κ, Real.negMulLog (clusterPrior Q y)

lemma clusterPriorEntropy_def [Fintype κ] (Q : ι → κ → ℝ) :
    clusterPriorEntropy Q = ∑ y : κ, Real.negMulLog (clusterPrior Q y) := by
  exact rfl

@[simp]
lemma clusterPriorEntropy_apply [Fintype κ] (Q : ι → κ → ℝ) :
    clusterPriorEntropy Q = ∑ y : κ, Real.negMulLog (clusterPrior Q y) := by
  exact rfl

/-- Shannon entropy of the empirical cluster prior is bounded above by `log K`
(`K = Fintype.card κ`). -/
theorem clusterPriorEntropy_le_log_card [Fintype κ] [Nonempty κ] {Q : ι → κ → ℝ}
    (hprior : (Finset.univ : Finset κ).IsSimplexWeightOn (clusterPrior Q)) :
    clusterPriorEntropy Q ≤ Real.log (Fintype.card κ) := by
  rw [Finset.isSimplexWeightOn_iff] at hprior
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : ∀ y : κ, 0 ≤ (Fintype.card κ : ℝ)⁻¹ *
      InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) := by
    intro y
    exact mul_nonneg (inv_nonneg.mpr hK.le)
      (InformationTheory.klFun_nonneg
        (div_nonneg (hprior.1 y (Finset.mem_univ y)) (inv_nonneg.mpr hK.le)))
  have hsum_nonneg : 0 ≤ ∑ y : κ, (Fintype.card κ : ℝ)⁻¹ *
      InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) :=
    Finset.sum_nonneg fun y _ ↦ hnonneg y
  have hid : ∑ y : κ, (Fintype.card κ : ℝ)⁻¹ *
      InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) =
      Real.log (Fintype.card κ) - clusterPriorEntropy Q := by
    have hterm : ∑ y : κ, (Fintype.card κ : ℝ)⁻¹ *
        InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) =
        ∑ y : κ, (clusterPrior Q y * Real.log (clusterPrior Q y) +
          clusterPrior Q y * Real.log (Fintype.card κ) + (Fintype.card κ : ℝ)⁻¹ -
          clusterPrior Q y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [InformationTheory.klFun_apply]
      by_cases hy : clusterPrior Q y = 0
      · simp [hy, -clusterPrior_apply]
      · have hy_pos : 0 < clusterPrior Q y :=
          lt_of_le_of_ne (hprior.1 y (Finset.mem_univ y)) (Ne.symm hy)
        rw [div_inv_eq_mul, Real.log_mul hy_pos.ne' hK.ne']
        field_simp [hK.ne']
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hprior.2, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hK.ne', clusterPriorEntropy_apply]
    simp only [Real.negMulLog, neg_mul]
    rw [Finset.sum_neg_distrib]
    ring
  linarith

/-- Shannon entropy of the empirical cluster prior attains its maximum `log K` if and only if
the cluster prior is uniform (`clusterPrior Q y = 1 / K` for every `y`). -/
theorem clusterPriorEntropy_eq_log_card_iff [Fintype κ] [Nonempty κ] {Q : ι → κ → ℝ}
    (hprior : (Finset.univ : Finset κ).IsSimplexWeightOn (clusterPrior Q)) :
    clusterPriorEntropy Q = Real.log (Fintype.card κ) ↔
      ∀ y : κ, clusterPrior Q y = (Fintype.card κ : ℝ)⁻¹ := by
  rw [Finset.isSimplexWeightOn_iff] at hprior
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : ∀ y ∈ (Finset.univ : Finset κ), 0 ≤ (Fintype.card κ : ℝ)⁻¹ *
      InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) := by
    intro y _
    exact mul_nonneg (inv_nonneg.mpr hK.le)
      (InformationTheory.klFun_nonneg
        (div_nonneg (hprior.1 y (Finset.mem_univ y)) (inv_nonneg.mpr hK.le)))
  have hid : ∑ y : κ, (Fintype.card κ : ℝ)⁻¹ *
      InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) =
      Real.log (Fintype.card κ) - clusterPriorEntropy Q := by
    have hterm : ∑ y : κ, (Fintype.card κ : ℝ)⁻¹ *
        InformationTheory.klFun (clusterPrior Q y / (Fintype.card κ : ℝ)⁻¹) =
        ∑ y : κ, (clusterPrior Q y * Real.log (clusterPrior Q y) +
          clusterPrior Q y * Real.log (Fintype.card κ) + (Fintype.card κ : ℝ)⁻¹ -
          clusterPrior Q y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [InformationTheory.klFun_apply]
      by_cases hy : clusterPrior Q y = 0
      · simp [hy, -clusterPrior_apply]
      · have hy_pos : 0 < clusterPrior Q y :=
          lt_of_le_of_ne (hprior.1 y (Finset.mem_univ y)) (Ne.symm hy)
        rw [div_inv_eq_mul, Real.log_mul hy_pos.ne' hK.ne']
        field_simp [hK.ne']
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hprior.2, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hK.ne', clusterPriorEntropy_apply]
    simp only [Real.negMulLog, neg_mul]
    rw [Finset.sum_neg_distrib]
    ring
  rw [eq_comm, ← sub_eq_zero, ← hid, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ ?_⟩
  · have hy := (mul_eq_zero.mp (h y (Finset.mem_univ y))).resolve_left (inv_ne_zero hK.ne')
    have hdiv := (InformationTheory.klFun_eq_zero_iff
      (div_nonneg (hprior.1 y (Finset.mem_univ y)) (inv_nonneg.mpr hK.le))).mp hy
    exact (div_eq_one_iff_eq (inv_ne_zero hK.ne')).mp hdiv
  · rw [h y, div_self (inv_ne_zero hK.ne'), InformationTheory.klFun_one, mul_zero]

end ClusterPrior

section RegularisedObjectives

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entropy-regularised KL divergence objective without quadratic simplex penalty:
`∑ j, ∑ y, Q j y * log (Q j y) - ∑ j, ∑ y, Q j y * log (P j y) +
  ∑ y, (∑ j, Q j y) * log (∑ j, Q j y)`. -/
noncomputable def regularisedKLUnconstrained (Q P : ι → κ → ℝ) : ℝ :=
  (∑ j : ι, ∑ y : κ, Q j y * Real.log (Q j y)) -
    (∑ j : ι, ∑ y : κ, Q j y * Real.log (P j y)) +
    ∑ y : κ, (∑ j : ι, Q j y) * Real.log (∑ j : ι, Q j y)

@[simp]
lemma regularisedKLUnconstrained_apply (Q P : ι → κ → ℝ) :
    regularisedKLUnconstrained Q P =
      (∑ j : ι, ∑ y : κ, Q j y * Real.log (Q j y)) -
        (∑ j : ι, ∑ y : κ, Q j y * Real.log (P j y)) +
        ∑ y : κ, (∑ j : ι, Q j y) * Real.log (∑ j : ι, Q j y) := by
  exact rfl

/-- Exact decomposition of `regularisedKLUnconstrained` into `datasetKLDiv` minus `N` times
`clusterPriorEntropy` plus `N * log N` when `∑ y, clusterPrior Q y = 1`. -/
theorem regularisedKLUnconstrained_eq_datasetKLDiv_sub_entropy [Nonempty ι] {Q P : ι → κ → ℝ}
    (hprior_sum : ∑ y : κ, clusterPrior Q y = 1)
    (hsupp : ∀ j y, P j y = 0 → Q j y = 0) :
    regularisedKLUnconstrained Q P =
      datasetKLDiv Q P - (Fintype.card ι : ℝ) * clusterPriorEntropy Q +
        (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [regularisedKLUnconstrained_apply, datasetKLDiv_eq_sum_log_sub_sum_log hsupp,
    clusterPriorEntropy_apply]
  simp only [Real.negMulLog, neg_mul]
  rw [Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
  have hterm : ∑ y : κ, (∑ j : ι, Q j y) * Real.log (∑ j : ι, Q j y) =
      (Fintype.card ι : ℝ) * (∑ y : κ, clusterPrior Q y * Real.log (clusterPrior Q y)) +
        (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) := by
    have hsplit : ∑ y : κ, (∑ j : ι, Q j y) * Real.log (∑ j : ι, Q j y) =
        ∑ y : κ, ((Fintype.card ι : ℝ) * (clusterPrior Q y * Real.log (clusterPrior Q y)) +
          (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) * clusterPrior Q y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hS : ∑ j : ι, Q j y = (Fintype.card ι : ℝ) * clusterPrior Q y := by
        rw [clusterPrior_apply, mul_inv_cancel_left₀ hN]
      rw [hS]
      by_cases hqy : clusterPrior Q y = 0
      · simp [hqy, -clusterPrior_apply]
      · rw [Real.log_mul hN hqy]
        ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hprior_sum, mul_one]
  rw [hterm]
  ring

/-- Full regularised KL objective with quadratic probability-simplex penalty:
`regularisedKLUnconstrained Q P + (1 / 2) * ∑ j, (∑ y, Q j y - 1) ^ 2`. -/
noncomputable def regularisedKL (Q P : ι → κ → ℝ) : ℝ :=
  regularisedKLUnconstrained Q P + (2 : ℝ)⁻¹ * ∑ j : ι, (∑ y : κ, Q j y - 1) ^ 2

@[simp]
lemma regularisedKL_apply (Q P : ι → κ → ℝ) :
    regularisedKL Q P =
      regularisedKLUnconstrained Q P + (2 : ℝ)⁻¹ * ∑ j : ι, (∑ y : κ, Q j y - 1) ^ 2 := by
  exact rfl

/-- Student cross-entropy loss `L(θ, W) = -∑ j, ∑ y, Q j y * log (P j y)`. -/
noncomputable def studentCrossEntropy (Q P : ι → κ → ℝ) : ℝ :=
  -(∑ j : ι, ∑ y : κ, Q j y * Real.log (P j y))

@[simp]
lemma studentCrossEntropy_apply (Q P : ι → κ → ℝ) :
    studentCrossEntropy Q P = -(∑ j : ι, ∑ y : κ, Q j y * Real.log (P j y)) := by
  exact rfl

/-- For fixed teacher assignments `Q`, the difference `regularisedKL Q P - studentCrossEntropy Q P`
is independent of the student posterior `P`. -/
theorem regularisedKL_sub_studentCrossEntropy_eq (Q P₁ P₂ : ι → κ → ℝ) :
    regularisedKL Q P₁ - studentCrossEntropy Q P₁ =
      regularisedKL Q P₂ - studentCrossEntropy Q P₂ := by
  simp only [regularisedKL_apply, regularisedKLUnconstrained_apply, studentCrossEntropy_apply]
  ring

end RegularisedObjectives

section Stationarity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] in
private lemma sum_entry_update (Q : ι → κ → ℝ) (m : ι) (c : κ) (x : ℝ) :
    ∑ j : ι, Function.update Q m (Function.update (Q m) c x) j c =
      x + ∑ j ∈ Finset.univ.erase m, Q j c := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype ι] [DecidableEq ι] in
private lemma sum_row_update (Q : ι → κ → ℝ) (m : ι) (c : κ) (x : ℝ) :
    ∑ y : κ, Function.update (Q m) c x y =
      x + ∑ y ∈ Finset.univ.erase c, Q m y := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]

/-- Exact coordinate derivative of `regularisedKL Q P` with respect to `Q m c` (`0 < Q m c`,
`0 < P m c`, `0 < ∑ j, Q j c`):
`∂L/∂Q(c | z_m) = log Q(c | z_m) - log P(c | z_m) + log (∑ j, Q(c | z_j)) + (∑ y, Q(y | z_m)) + 1`.
-/
theorem hasDerivAt_regularisedKL_entry {Q P : ι → κ → ℝ} (m : ι) (c : κ)
    (hQmc : 0 < Q m c) (hPmc : 0 < P m c) (hSc : 0 < ∑ j : ι, Q j c) :
    HasDerivAt (fun x : ℝ ↦ regularisedKL (Function.update Q m (Function.update (Q m) c x)) P)
      (Real.log (Q m c) - Real.log (P m c) + Real.log (∑ j : ι, Q j c) +
        (∑ y : κ, Q m y) + 1) (Q m c) := by
  let R_col : ℝ := ∑ j ∈ Finset.univ.erase m, Q j c
  let R_row : ℝ := ∑ y ∈ Finset.univ.erase c, Q m y
  let C_const : ℝ :=
    (∑ j ∈ Finset.univ.erase m, ∑ y : κ, Q j y * Real.log (Q j y)) +
      (∑ y ∈ Finset.univ.erase c, Q m y * Real.log (Q m y)) -
      (∑ j ∈ Finset.univ.erase m, ∑ y : κ, Q j y * Real.log (P j y)) -
      (∑ y ∈ Finset.univ.erase c, Q m y * Real.log (P m y)) +
      (∑ y ∈ Finset.univ.erase c, (∑ j : ι, Q j y) * Real.log (∑ j : ι, Q j y)) +
      (2 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase m, (∑ y : κ, Q j y - 1) ^ 2
  let f : ℝ → ℝ := fun x ↦
    x * Real.log x - x * Real.log (P m c) +
      (x + R_col) * Real.log (x + R_col) + (2 : ℝ)⁻¹ * (x + R_row - 1) ^ 2 + C_const
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log (Q m c) + 1) (Q m c) := by
    have hm1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x)
        (1 * Real.log (Q m c) + Q m c * (Q m c)⁻¹) (Q m c) :=
      (hasDerivAt_id (Q m c)).mul (Real.hasDerivAt_log hQmc.ne')
    convert hm1 using 1
    field_simp [hQmc.ne']
  have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.log (P m c)) (Real.log (P m c)) (Q m c) := by
    have hm2 : HasDerivAt (fun x : ℝ ↦ x * Real.log (P m c))
        (1 * Real.log (P m c)) (Q m c) :=
      (hasDerivAt_id (Q m c)).mul_const (Real.log (P m c))
    simpa using hm2
  have hSc_eq : Q m c + R_col = ∑ j : ι, Q j c := by
    have h0 := sum_entry_update Q m c (Q m c)
    rw [Function.update_eq_self, Function.update_eq_self] at h0
    exact h0.symm
  have h3_lin : HasDerivAt (fun x : ℝ ↦ x + R_col) 1 (Q m c) :=
    (hasDerivAt_id (Q m c)).add_const R_col
  have h3 : HasDerivAt (fun x : ℝ ↦ (x + R_col) * Real.log (x + R_col))
      (Real.log (Q m c + R_col) + 1) (Q m c) := by
    have hlog3 : HasDerivAt (fun x : ℝ ↦ Real.log (x + R_col)) (Q m c + R_col)⁻¹ (Q m c) := by
      have hc3 : HasDerivAt (fun x : ℝ ↦ Real.log (x + R_col))
          ((Q m c + R_col)⁻¹ * 1) (Q m c) :=
        (Real.hasDerivAt_log (hSc_eq ▸ hSc.ne')).comp (Q m c) h3_lin
      simpa using hc3
    have hm3 := h3_lin.mul hlog3
    convert hm3 using 1
    field_simp [(hSc_eq ▸ hSc.ne')]
  have hSr_eq : Q m c + R_row = ∑ y : κ, Q m y := by
    have h0 := sum_row_update Q m c (Q m c)
    rw [Function.update_eq_self] at h0
    exact h0.symm
  have h4_lin : HasDerivAt (fun x : ℝ ↦ x + R_row - 1) 1 (Q m c) :=
    ((hasDerivAt_id (Q m c)).add_const R_row).sub_const 1
  have h4 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ)⁻¹ * (x + R_row - 1) ^ 2)
      (Q m c + R_row - 1) (Q m c) := by
    have hpow := h4_lin.pow 2
    have hmul := hpow.const_mul (2 : ℝ)⁻¹
    convert hmul using 1
    ring
  have hf : HasDerivAt f
      (Real.log (Q m c) + 1 - Real.log (P m c) + (Real.log (Q m c + R_col) + 1) +
        (Q m c + R_row - 1)) (Q m c) :=
    (((h1.sub h2).add h3).add h4).add_const C_const
  have hfun_eq : f = fun x : ℝ ↦
      regularisedKL (Function.update Q m (Function.update (Q m) c x)) P := by
    ext x
    simp only [f, regularisedKL_apply, regularisedKLUnconstrained_apply]
    have hcol_erase : ∀ y ∈ Finset.univ.erase c,
        (∑ j : ι, Function.update Q m (Function.update (Q m) c x) j y) = ∑ j : ι, Q j y := by
      intro y hy
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjm : j = m
      · subst hjm
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      · simp [Function.update_of_ne hjm]
    have hsum_c : ∑ j : ι, Function.update Q m (Function.update (Q m) c x) j c = x + R_col :=
      sum_entry_update Q m c x
    have hrow_m : ∑ y : κ, Function.update (Q m) c x y = x + R_row :=
      sum_row_update Q m c x
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ y : κ,
        Function.update Q m (Function.update (Q m) c x) j y *
          Real.log (Function.update Q m (Function.update (Q m) c x) j y)) (Finset.mem_univ m),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ y : κ,
        Function.update Q m (Function.update (Q m) c x) j y * Real.log (P j y)) (Finset.mem_univ m),
      ← Finset.add_sum_erase Finset.univ (fun y ↦
        (∑ j : ι, Function.update Q m (Function.update (Q m) c x) j y) *
          Real.log (∑ j : ι, Function.update Q m (Function.update (Q m) c x) j y))
        (Finset.mem_univ c),
      ← Finset.add_sum_erase Finset.univ (fun j ↦
        (∑ y : κ, Function.update Q m (Function.update (Q m) c x) j y - 1) ^ 2)
        (Finset.mem_univ m)]
    simp only [Function.update_self, hsum_c, hrow_m]
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦
        Function.update (Q m) c x y * Real.log (Function.update (Q m) c x y)) (Finset.mem_univ c),
      ← Finset.add_sum_erase Finset.univ (fun y ↦
        Function.update (Q m) c x y * Real.log (P m y)) (Finset.mem_univ c)]
    simp only [Function.update_self]
    have h1_e : ∑ j ∈ Finset.univ.erase m, ∑ y : κ,
        Function.update Q m (Function.update (Q m) c x) j y *
          Real.log (Function.update Q m (Function.update (Q m) c x) j y) =
        ∑ j ∈ Finset.univ.erase m, ∑ y : κ, Q j y * Real.log (Q j y) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2_e : ∑ j ∈ Finset.univ.erase m, ∑ y : κ,
        Function.update Q m (Function.update (Q m) c x) j y * Real.log (P j y) =
        ∑ j ∈ Finset.univ.erase m, ∑ y : κ, Q j y * Real.log (P j y) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h3_e : ∑ y ∈ Finset.univ.erase c,
        Function.update (Q m) c x y * Real.log (Function.update (Q m) c x y) =
        ∑ y ∈ Finset.univ.erase c, Q m y * Real.log (Q m y) :=
      Finset.sum_congr rfl fun y hy ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    have h4_e : ∑ y ∈ Finset.univ.erase c, Function.update (Q m) c x y * Real.log (P m y) =
        ∑ y ∈ Finset.univ.erase c, Q m y * Real.log (P m y) :=
      Finset.sum_congr rfl fun y hy ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    have h5_e : ∑ y ∈ Finset.univ.erase c,
        (∑ j : ι, Function.update Q m (Function.update (Q m) c x) j y) *
          Real.log (∑ j : ι, Function.update Q m (Function.update (Q m) c x) j y) =
        ∑ y ∈ Finset.univ.erase c, (∑ j : ι, Q j y) * Real.log (∑ j : ι, Q j y) :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hcol_erase y hy]
    have h6_e : ∑ j ∈ Finset.univ.erase m,
        (∑ y : κ, Function.update Q m (Function.update (Q m) c x) j y - 1) ^ 2 =
        ∑ j ∈ Finset.univ.erase m, (∑ y : κ, Q j y - 1) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1_e, h2_e, h3_e, h4_e, h5_e, h6_e]
    dsimp only [C_const]
    ring
  rw [hfun_eq] at hf
  convert hf using 1
  rw [hSc_eq, hSr_eq]
  ring

end Stationarity

section InversePriorUpdate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Stationarity equivalence for `regularisedKL`: the coordinate derivative at `Q m c` vanishes if
and only if `Q m c * clusterPrior Q c = P m c / exp (log N + ∑ y, Q m y + 1)`. -/
theorem stationary_regularisedKL_iff [Nonempty ι] {Q P : ι → κ → ℝ} (m : ι) (c : κ)
    (hQmc : 0 < Q m c) (hPmc : 0 < P m c) (hprior : 0 < clusterPrior Q c) :
    Real.log (Q m c) - Real.log (P m c) + Real.log (∑ j : ι, Q j c) +
        (∑ y : κ, Q m y) + 1 = 0 ↔
      Q m c * clusterPrior Q c =
        P m c / Real.exp (Real.log (Fintype.card ι) + (∑ y : κ, Q m y) + 1) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hS : ∑ j : ι, Q j c = (Fintype.card ι : ℝ) * clusterPrior Q c := by
    rw [clusterPrior_apply, mul_inv_cancel_left₀ hN.ne']
  have hprod_pos : 0 < Q m c * clusterPrior Q c := mul_pos hQmc hprior
  have hrhs_pos : 0 < P m c / Real.exp (Real.log (Fintype.card ι) + (∑ y : κ, Q m y) + 1) :=
    div_pos hPmc (Real.exp_pos _)
  rw [hS, Real.log_mul hN.ne' hprior.ne', ← Real.exp_eq_exp]
  have hlhs_exp : Real.exp (Real.log (Q m c) - Real.log (P m c) +
      (Real.log (Fintype.card ι) + Real.log (clusterPrior Q c)) + (∑ y : κ, Q m y) + 1) =
      (Q m c * clusterPrior Q c) /
        (P m c / Real.exp (Real.log (Fintype.card ι) + (∑ y : κ, Q m y) + 1)) := by
    have h1 : Real.log (Q m c) - Real.log (P m c) +
        (Real.log (Fintype.card ι) + Real.log (clusterPrior Q c)) + (∑ y : κ, Q m y) + 1 =
        (Real.log (Q m c) + Real.log (clusterPrior Q c)) -
          (Real.log (P m c) - (Real.log (Fintype.card ι) + (∑ y : κ, Q m y) + 1)) := by ring
    rw [h1, Real.exp_sub, Real.exp_add, Real.exp_log hQmc, Real.exp_log hprior,
      Real.exp_sub, Real.exp_log hPmc]
  rw [hlhs_exp, Real.exp_zero, div_eq_one_iff_eq hrhs_pos.ne']

/-- Closed-form inverse-prior teacher assignment: whenever `Q m y * prior y = C * P m y` for some
cluster-independent scalar `C > 0` and `∑ y, Q m y = 1`, normalizing across clusters yields
`Q m y = (P m y / prior y) / ∑ y', (P m y' / prior y')`. -/
theorem normalized_inversePrior_of_proportional [Nonempty κ] {q p prior : κ → ℝ} {C : ℝ}
    (hprior : ∀ y, 0 < prior y) (hp : ∀ y, 0 < p y)
    (hq_sum : ∑ y : κ, q y = 1) (hprop : ∀ y : κ, q y * prior y = C * p y) (y : κ) :
    q y = (p y / prior y) / ∑ y' : κ, (p y' / prior y') := by
  have hqy : ∀ c : κ, q c = C * (p c / prior c) := by
    intro c
    have hc := hprop c
    field_simp [(hprior c).ne'] at hc ⊢
    linarith
  have hsum_pos : 0 < ∑ y' : κ, (p y' / prior y') :=
    Finset.sum_pos (fun y' _ ↦ div_pos (hp y') (hprior y')) Finset.univ_nonempty
  have hC_sum : C * ∑ y' : κ, (p y' / prior y') = 1 := by
    calc
      C * ∑ y' : κ, (p y' / prior y') = ∑ y' : κ, C * (p y' / prior y') := Finset.mul_sum _ _ _
      _ = ∑ y' : κ, q y' := Finset.sum_congr rfl fun y' _ ↦ (hqy y').symm
      _ = 1 := hq_sum
  have hC_ne : C ≠ 0 := left_ne_zero_of_mul_eq_one hC_sum
  rw [hqy y]
  field_simp [hsum_pos.ne', hC_ne]
  calc
    (C * p y * ∑ x, p x / prior x) / prior y =
        ((C * ∑ x, p x / prior x) * p y) / prior y := by ring
    _ = p y / prior y := by rw [hC_sum, one_mul]

/-- Raw inverse-prior teacher assignment `P(y | z_i) / Q(y)` (`\label{it9b}`). -/
noncomputable def teacherRawPosterior (P : ι → κ → ℝ) (i : ι) (y : κ) : ℝ :=
  P i y / clusterPrior P y

omit [Fintype κ] in
@[simp]
lemma teacherRawPosterior_apply (P : ι → κ → ℝ) (i : ι) (y : κ) :
    teacherRawPosterior P i y = P i y / clusterPrior P y := by
  exact rfl

/-- Simplex-normalized inverse-prior teacher supervisory signal
`Q(y | z_i) = (P(y | z_i) / Q(y)) / ∑ y', (P(y' | z_i) / Q(y'))`. -/
noncomputable def teacherNormPosterior (P : ι → κ → ℝ) (i : ι) (y : κ) : ℝ :=
  teacherRawPosterior P i y / ∑ y' : κ, teacherRawPosterior P i y'

@[simp]
lemma teacherNormPosterior_apply (P : ι → κ → ℝ) (i : ι) (y : κ) :
    teacherNormPosterior P i y =
      teacherRawPosterior P i y / ∑ y' : κ, teacherRawPosterior P i y' := by
  exact rfl

lemma teacherNormPosterior_pos [Nonempty ι] [Nonempty κ] {P : ι → κ → ℝ}
    (hP : ∀ i y, 0 < P i y) (i : ι) (y : κ) :
    0 < teacherNormPosterior P i y :=
  div_pos (div_pos (hP i y) (clusterPrior_pos hP y))
    (Finset.sum_pos (fun y' _ ↦ div_pos (hP i y') (clusterPrior_pos hP y')) Finset.univ_nonempty)

theorem sum_teacherNormPosterior [Nonempty ι] [Nonempty κ] {P : ι → κ → ℝ}
    (hP : ∀ i y, 0 < P i y) (i : ι) :
    ∑ y : κ, teacherNormPosterior P i y = 1 := by
  have hsum : 0 < ∑ y' : κ, teacherRawPosterior P i y' :=
    Finset.sum_pos (fun y' _ ↦ div_pos (hP i y') (clusterPrior_pos hP y')) Finset.univ_nonempty
  simp only [teacherNormPosterior_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

theorem isSimplexWeightOn_teacherNormPosterior [Nonempty ι] [Nonempty κ] {P : ι → κ → ℝ}
    (hP : ∀ i y, 0 < P i y) (i : ι) :
    (Finset.univ : Finset κ).IsSimplexWeightOn (teacherNormPosterior P i) := by
  rw [Finset.isSimplexWeightOn_iff]
  exact ⟨fun y _ ↦ (teacherNormPosterior_pos hP i y).le, sum_teacherNormPosterior hP i⟩

omit [Fintype κ] in
/-- Empirical dataset mean of `teacherRawPosterior P j y` equals `1` for every cluster `y`. -/
theorem mean_teacherRawPosterior_eq_one {P : ι → κ → ℝ}
    (hprior : ∀ y, 0 < clusterPrior P y) (y : κ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, teacherRawPosterior P j y = 1 := by
  simp only [teacherRawPosterior_apply, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← mul_assoc, ← clusterPrior_apply, mul_inv_cancel₀ (hprior y).ne']

omit [Fintype κ] in
/-- Underpopulated clusters (`clusterPrior P y₁ < clusterPrior P y₂`) receive strictly larger
inverse-prior scaling factors than heavily populated clusters. -/
theorem teacherRawPosterior_boosts_low_prior {P : ι → κ → ℝ} {i : ι} {y₁ y₂ : κ}
    (hPy : 0 < P i y₁) (hp₁ : 0 < clusterPrior P y₁) (hlt : clusterPrior P y₁ < clusterPrior P y₂) :
    P i y₁ / clusterPrior P y₂ < teacherRawPosterior P i y₁ :=
  div_lt_div_of_pos_left hPy hp₁ hlt

/-- Fixed-point property: when the empirical cluster prior is already uniform (`1 / K`),
`teacherNormPosterior` leaves `P` unchanged. -/
theorem teacherNormPosterior_eq_self_of_uniform_prior [Nonempty κ] {P : ι → κ → ℝ}
    (hPsum : ∀ i : ι, ∑ y : κ, P i y = 1)
    (hunif : ∀ y : κ, clusterPrior P y = (Fintype.card κ : ℝ)⁻¹) (i : ι) (y : κ) :
    teacherNormPosterior P i y = P i y := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [teacherNormPosterior_apply, teacherRawPosterior_apply, hunif, div_inv_eq_mul,
    ← Finset.sum_mul, hPsum, one_mul]
  field_simp [hK]

end InversePriorUpdate

end

end Papers.arxiv_2605_11870
