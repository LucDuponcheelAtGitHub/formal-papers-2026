module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, Bella Bose,
   "Combinatorial Capacity Bounds for the $q$-ary Deletion Channel", arXiv:2607.19559 (v2),
   https://arxiv.org/abs/2607.19559v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19559.Model
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.SpecialFunctions.Log.Base
import all PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropy Bounds and Capacity Sandwich (`arXiv:2607.19559v2`)

This module formalizes Section 3 (`\label{sec:bounds}`, *Main Results 1: Entropy Bounds and
Capacity Sandwich*) of Hassan Tavakoli, Thinh Nguyen, and Bella Bose, *"Combinatorial Capacity
Bounds for the $q$-ary Deletion Channel"* (`arXiv:2607.19559v2`), under standard Lean axioms on
top of `Papers.arxiv_2607_19559.Model`:

1. **Row-sum and column-sum identities**: establishes the fixed-input row sum
   $\sum_{y \in \Sigma_q^k} N_n(x, y) = \binom{n}{k}$ (`rowSum_identity`,
   `rowSum_boundedWord_identity`) and fixed-output column sum
   $\sum_{x \in \Sigma_q^n} N_n(x, y) = q^{n-k} \binom{n}{k}$ (`colSum_identity`,
   `colSum_boundedWord_identity`).
2. **Uniform output structure and exact uniform output entropy**: proves that under uniform input
   $X \sim \mathrm{Unif}(\Sigma_q^n)$, every output $y$ of length $k$ receives probability
   $w_k q^{-k}$ (`uniformInput_output_apply`, `uniformInput_output_ofFn_apply`), the output
   length $|Y|$ has marginal $\mathrm{Bin}(n, 1 - d)$ for arbitrary input laws
   (`output_length_marginal`, `uniformInput_output_length_marginal`), the conditional law of $Y$
   given $|Y| = k$ is uniform on $\Sigma_q^k$ for $d \in (0, 1)$
   (`uniformInput_output_cond_length_apply`, `uniformInput_output_cond_length_uniform`), and the
   exact uniform-input output entropy is
   $H_2(Y) = n(1 - d)\log_2 q + H_{\mathrm{Bin}}(n, 1 - d)$ (`uniformInput_outputEntropy`).
3. **Finite-block capacity sandwich and asymptotic upper bound**: bounds the conditional output
   entropy per input by $n h_2(d)$ (`condEntropy_le_mul_binEntropyBase2`) to lower-bound the
   uniform-input mutual information (`uniformInput_mutualInfo_ge`), establishes the erasure-style
   upper bound $H_2(Y) \le H_{\mathrm{Bin}}(n, 1 - d) + n(1 - d)\log_2 q$
   (`outputEntropy_le_of_pmf`) and length-entropy lower bound
   $H_{\mathrm{Bin}}(n, 1 - d) \le H_2(Y \mid X)$
   (`binomialEntropyBase2_le_condEntropy`) to conclude $I(X; Y) \le n(1 - d)\log_2 q$
   (`channelMutualInfo_le_erasure`), and deduces the finite-block and asymptotic capacity
   sandwiches (`finiteBlock_capacity_sandwich`, `asymptotic_capacity_sandwich`,
   `asymptotic_capacity_le`).
4. **Small-$d$ asymptotic lower bound and benchmark comparisons**: derives the explicit and
   asymptotic small-$d$ lower bounds $C_q(d) \ge \log_2 q + d\log_2 d + O(d)$
   (`smallDeletion_explicit_lower_bound`, `smallDeletion_lower_bound`), defines the Section 3
   comparison curves `lb1`, `lb2`, `ub` with `lb2_eq_logb_div` and `lb1_le_lb2`, and verifies a
   non-degenerate witness at $q = 3$, $n = 4$, $d = 1 / 5$ (`witness_q3_n4_sandwich`).

## Main declarations

* `Papers.arxiv_2607_19559.rowSum_identity`,
  `Papers.arxiv_2607_19559.rowSum_boundedWord_identity`,
  `Papers.arxiv_2607_19559.colSum_identity`,
  `Papers.arxiv_2607_19559.colSum_boundedWord_identity`:
  row-sum and column-sum identities for `deletionPatternCount`.
* `Papers.arxiv_2607_19559.uniformInput_output_apply`,
  `Papers.arxiv_2607_19559.uniformInput_output_ofFn_apply`,
  `Papers.arxiv_2607_19559.output_length_marginal`,
  `Papers.arxiv_2607_19559.uniformInput_output_length_marginal`,
  `Papers.arxiv_2607_19559.output_length_marginal_apply_ne_zero`,
  `Papers.arxiv_2607_19559.uniformInput_output_cond_length_apply`,
  `Papers.arxiv_2607_19559.uniformInput_output_cond_length_uniform`,
  `Papers.arxiv_2607_19559.uniformInput_outputEntropy`:
  uniform-input output distribution, binomial length marginal, layerwise uniformity, and exact
  output entropy.
* `Papers.arxiv_2607_19559.condEntropy_le_mul_binEntropyBase2`,
  `Papers.arxiv_2607_19559.uniformInput_mutualInfo_ge`,
  `Papers.arxiv_2607_19559.outputEntropy_le_of_pmf`,
  `Papers.arxiv_2607_19559.binomialEntropyBase2_le_condEntropy`,
  `Papers.arxiv_2607_19559.channelMutualInfo_le_erasure`,
  `Papers.arxiv_2607_19559.finiteBlock_capacity_sandwich`,
  `Papers.arxiv_2607_19559.asymptotic_capacity_sandwich`,
  `Papers.arxiv_2607_19559.asymptotic_capacity_le`:
  entropy bounds, finite-block capacity sandwich, and asymptotic capacity sandwich.
* `Papers.arxiv_2607_19559.smallDeletion_explicit_lower_bound`,
  `Papers.arxiv_2607_19559.smallDeletion_lower_bound`,
  `Papers.arxiv_2607_19559.lb1`, `Papers.arxiv_2607_19559.lb1_def`,
  `Papers.arxiv_2607_19559.lb2`, `Papers.arxiv_2607_19559.lb2_def`,
  `Papers.arxiv_2607_19559.ub`, `Papers.arxiv_2607_19559.ub_def`,
  `Papers.arxiv_2607_19559.lb2_eq_logb_div`, `Papers.arxiv_2607_19559.lb1_le_lb2`,
  `Papers.arxiv_2607_19559.witness_q3_n4_sandwich`:
  small-$d$ asymptotic lower bound, comparison curves, and concrete $q = 3, n = 4$ witness.

## Source correspondence

Corresponds to Section 3 of
`CameraReadyDC.tex` (`arXiv:2607.19559v2`):

* `\label{lem:rowsum}`: `rowSum_identity`, `rowSum_boundedWord_identity`.
* `\label{lem:colsum}`: `colSum_identity`, `colSum_boundedWord_identity`.
* `\label{lem:uniform}`: `uniformInput_output_apply`, `uniformInput_output_ofFn_apply`,
  `output_length_marginal`, `uniformInput_output_length_marginal`,
  `output_length_marginal_apply_ne_zero`, `uniformInput_output_cond_length_apply`,
  `uniformInput_output_cond_length_uniform`.
* `\label{thm:HY}`: `uniformInput_outputEntropy`.
* `\label{thm:sandwich}`: `condEntropy_le_mul_binEntropyBase2`, `uniformInput_mutualInfo_ge`,
  `outputEntropy_le_of_pmf`, `binomialEntropyBase2_le_condEntropy`, `channelMutualInfo_le_erasure`,
  `finiteBlock_capacity_sandwich`, `asymptotic_capacity_sandwich`, `asymptotic_capacity_le`.
* `\label{thm:smalld}`: `smallDeletion_explicit_lower_bound`, `smallDeletion_lower_bound`.
* Section 3 remarks: `lb1`, `lb2`, `ub`, `lb2_eq_logb_div`, `lb1_le_lb2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2607_19559

/-! ### 1. Row-sum and column-sum identities -/

section RowColSums

/-- Row-sum identity for `deletionPatternCount`: for `k ≤ n` and `x : Fin n → Fin q`, summing
`deletionPatternCount x (List.ofFn y)` over all `y : Fin k → Fin q` equals `n.choose k`. -/
theorem rowSum_identity {q n k : ℕ} (hk : k ≤ n) (x : Fin n → Fin q) :
    ∑ y : Fin k → Fin q, deletionPatternCount x (List.ofFn y) = n.choose k :=
  sum_deletionPatternCount_row hk x

/-- Bounded-word row-sum identity for `deletionPatternCount`: summing `deletionPatternCount x y.val`
over all `y : BoundedWord (Fin q) n` with `y.val.length = k` (`k ≤ n`) equals `n.choose k`. -/
theorem rowSum_boundedWord_identity {q n k : ℕ} (hk : k ≤ n) (x : Fin n → Fin q) :
    ∑ y : BoundedWord (Fin q) n with y.val.length = k, deletionPatternCount x y.val =
      n.choose k :=
  sum_boundedWord_deletionPatternCount_row hk x

/-- Column-sum identity for `deletionPatternCount`: for `k ≤ n` and `y : Fin k → Fin q`, summing
`deletionPatternCount x (List.ofFn y)` over all `x : Fin n → Fin q` equals
`q ^ (n - k) * n.choose k`. -/
theorem colSum_identity {q n k : ℕ} (hk : k ≤ n) (y : Fin k → Fin q) :
    ∑ x : Fin n → Fin q, deletionPatternCount x (List.ofFn y) = q ^ (n - k) * n.choose k := by
  simpa [Fintype.card_fin] using sum_deletionPatternCount_col (List.ofFn y) (by simpa using hk)

/-- Bounded-word column-sum identity for `deletionPatternCount`: for `y : BoundedWord (Fin q) n`,
summing `deletionPatternCount x y.val` over all `x : Fin n → Fin q` equals
`q ^ (n - y.val.length) * n.choose y.val.length`. -/
theorem colSum_boundedWord_identity {q n : ℕ} (y : BoundedWord (Fin q) n) :
    ∑ x : Fin n → Fin q, deletionPatternCount x y.val =
      q ^ (n - y.val.length) * n.choose y.val.length := by
  simpa [Fintype.card_fin] using sum_deletionPatternCount_col y.val y.length_le

end RowColSums

/-! ### 2. Uniform output structure and exact output entropy -/

section UniformOutput

private lemma channelOutputPMF_eq_bind {X Y : Type*} (p : PMF X) (W : DiscreteChannel X Y) :
    channelOutputPMF p W = p.bind W :=
  rfl

private lemma pmfEntropyBase_two_eq_div (X : Type*) [Fintype X] (p : PMF X) :
    pmfEntropyBase 2 p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, pmfShannonEntropyReal_def]

private lemma channelMutualInfo_eq_pmfEntropyBase_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W =
      pmfEntropyBase 2 (channelOutputPMF p W) -
        ∑ x : X, (p x).toReal * pmfEntropyBase 2 (W x) := by
  rw [channelMutualInfo_def, pmfEntropyBase_two_eq_div, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfEntropyBase_two_eq_div, mul_div_assoc]

/-- Under uniform input on `Fin n → Fin q`, the deletion-channel output probability at
`y : BoundedWord (Fin q) n` equals `binWeight n y.val.length d / q ^ y.val.length`. -/
theorem uniformInput_output_apply (q n : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (y : BoundedWord (Fin q) n) :
    (channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
        (wordDeletionChannel (Fin q) n d hd0 hd1) y).toReal =
      binWeight n y.val.length d / (q : ℝ) ^ y.val.length := by
  rw [channelOutputPMF_uniformFintype_wordDeletionChannel_apply, Fintype.card_fin, binWeight_def]

/-- Fixed-length evaluation of `uniformInput_output_apply` at `boundedWordOfFn hk y`. -/
theorem uniformInput_output_ofFn_apply (q n k : ℕ) [NeZero q] (hk : k ≤ n) (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (y : Fin k → Fin q) :
    (channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
        (wordDeletionChannel (Fin q) n d hd0 hd1) (boundedWordOfFn hk y)).toReal =
      binWeight n k d / (q : ℝ) ^ k := by
  rw [uniformInput_output_apply, length_val_boundedWordOfFn]

/-- For every input distribution `p : PMF (Fin n → Fin q)`, the output length
`lengthOfBoundedWord n` follows the binomial law `binomialPMF n (1 - d)`. -/
theorem output_length_marginal (q n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (p : PMF (Fin n → Fin q)) :
    (channelOutputPMF p (wordDeletionChannel (Fin q) n d hd0 hd1)).map (lengthOfBoundedWord n) =
      binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0) := by
  rw [channelOutputPMF_eq_bind, PMF.map_bind]
  have hconst :
      (fun x : Fin n → Fin q ↦
          (wordDeletionChannel (Fin q) n d hd0 hd1 x).map (lengthOfBoundedWord n)) =
        fun _ ↦ binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0) := by
    funext x
    exact wordDeletionChannel_map_length (Fin q) n d hd0 hd1 x
  rw [hconst, PMF.bind_const]

/-- Specialization of `output_length_marginal` to the uniform input distribution on
`Fin n → Fin q`. -/
theorem uniformInput_output_length_marginal (q n : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
        (wordDeletionChannel (Fin q) n d hd0 hd1)).map (lengthOfBoundedWord n) =
      binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0) :=
  output_length_marginal q n d hd0 hd1 (PMF.uniformFintype (Fin n → Fin q))

/-- When `k ≤ n` and `0 < d < 1`, the output-length marginal assigns nonzero probability to `k`. -/
theorem output_length_marginal_apply_ne_zero (q n k : ℕ) (hk : k ≤ n) (d : ℝ) (hd0 : 0 < d)
    (hd1 : d < 1) (p : PMF (Fin n → Fin q)) :
    ((channelOutputPMF p (wordDeletionChannel (Fin q) n d hd0.le hd1.le)).map
        (lengthOfBoundedWord n)) ⟨k, Nat.lt_succ_of_le hk⟩ ≠ 0 := by
  rw [output_length_marginal]
  intro h0
  have htr :
      (binomialPMF n (1 - d) (sub_nonneg.mpr hd1.le) (sub_le_self 1 hd0.le)
          ⟨k, Nat.lt_succ_of_le hk⟩).toReal = 0 := by
    simp [h0]
  rw [← binWeight_eq_toReal_binomialPMF n ⟨k, Nat.lt_succ_of_le hk⟩ d hd0.le hd1.le] at htr
  exact (binWeight_pos hk hd0 hd1).ne' htr

/-- Under uniform input and `0 < d < 1`, the conditional output law given `|Y| = k` assigns mass
`((q : ℝ) ^ k)⁻¹` to each bounded word of length `k` and `0` otherwise. -/
theorem uniformInput_output_cond_length_apply (q n k : ℕ) [NeZero q] (hk : k ≤ n) (d : ℝ)
    (hd0 : 0 < d) (hd1 : d < 1)
    (hk_ne :
      ((channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0.le hd1.le)).map (lengthOfBoundedWord n))
          ⟨k, Nat.lt_succ_of_le hk⟩ ≠ 0)
    (y : BoundedWord (Fin q) n) :
    (PMF.fiberCond
        (channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0.le hd1.le))
        (lengthOfBoundedWord n) ⟨k, Nat.lt_succ_of_le hk⟩ hk_ne y).toReal =
      if y.val.length = k then ((q : ℝ) ^ k)⁻¹ else 0 := by
  rw [PMF.fiberCond_apply]
  by_cases hy : y.val.length = k
  · have hmem : y ∈ lengthOfBoundedWord n ⁻¹' {⟨k, Nat.lt_succ_of_le hk⟩} := by
      simp [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, val_lengthOfBoundedWord, hy]
    rw [Set.indicator_of_mem hmem, ite_eq_left hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
      uniformInput_output_apply, hy, uniformInput_output_length_marginal,
      ← binWeight_eq_toReal_binomialPMF n ⟨k, Nat.lt_succ_of_le hk⟩ d hd0.le hd1.le]
    have hw_pos : 0 < binWeight n k d := binWeight_pos hk hd0 hd1
    field_simp [hw_pos.ne']
  · have hnot : y ∉ lengthOfBoundedWord n ⁻¹' {⟨k, Nat.lt_succ_of_le hk⟩} := by
      simp [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, val_lengthOfBoundedWord, hy]
    rw [Set.indicator_of_notMem hnot, zero_mul, ENNReal.toReal_zero, ite_eq_right hy]

private lemma boundedWordOfFn_injective {α : Type*} {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (boundedWordOfFn (α := α) hk) := fun _ _ h ↦
  List.ofFn_injective (congrArg BoundedWord.val h)

private lemma boundedWordOfFn_ofLengthEquiv {α : Type*} {n k : ℕ} (hk : k ≤ n)
    (y : BoundedWord α n) (hy : y.val.length = k) :
    boundedWordOfFn hk (BoundedWord.ofLengthEquiv hk ⟨y, hy⟩) = y := by
  ext1
  rw [val_boundedWordOfFn]
  refine List.ext_getElem (by simp [hy]) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Under uniform input and `0 < d < 1`, conditioning the deletion-channel output on `|Y| = k`
yields the uniform distribution on `Fin k → Fin q` embedded via `boundedWordOfFn hk`. -/
theorem uniformInput_output_cond_length_uniform (q n k : ℕ) [NeZero q] (hk : k ≤ n) (d : ℝ)
    (hd0 : 0 < d) (hd1 : d < 1)
    (hk_ne :
      ((channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0.le hd1.le)).map (lengthOfBoundedWord n))
          ⟨k, Nat.lt_succ_of_le hk⟩ ≠ 0) :
    PMF.fiberCond
        (channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0.le hd1.le))
        (lengthOfBoundedWord n) ⟨k, Nat.lt_succ_of_le hk⟩ hk_ne =
      (PMF.uniformFintype (Fin k → Fin q)).map (boundedWordOfFn hk) := by
  classical
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y),
    uniformInput_output_cond_length_apply q n k hk d hd0 hd1 hk_ne y]
  by_cases hy : y.val.length = k
  · let z₀ : Fin k → Fin q := BoundedWord.ofLengthEquiv hk ⟨y, hy⟩
    have hz₀ : boundedWordOfFn hk z₀ = y := boundedWordOfFn_ofLengthEquiv hk y hy
    have hmap :
        (PMF.uniformFintype (Fin k → Fin q)).map (boundedWordOfFn hk) y =
          PMF.uniformFintype (Fin k → Fin q) z₀ := by
      rw [PMF.map_apply, tsum_eq_single z₀]
      · simp [hz₀]
      · intro z hz
        have hne : y ≠ boundedWordOfFn hk z := fun heq ↦
          hz ((boundedWordOfFn_injective hk) (heq.symm.trans hz₀.symm))
        simp [hne]
    rw [hmap, ite_eq_left hy, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]
  · have hmap : (PMF.uniformFintype (Fin k → Fin q)).map (boundedWordOfFn hk) y = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro z
      have hne : y ≠ boundedWordOfFn hk z := fun heq ↦
        hy (by simpa using congrArg (fun w : BoundedWord (Fin q) n ↦ w.val.length) heq)
      simp [hne]
    rw [hmap, ENNReal.toReal_zero, ite_eq_right hy]

/-- Exact base-$2$ output entropy under uniform input on `Fin n → Fin q`:
`pmfEntropyBase 2 (channelOutputPMF u (wordDeletionChannel (Fin q) n d hd0 hd1)) =`
`n * (1 - d) * Real.logb 2 q + binomialEntropyBase2 n (1 - d)`. -/
theorem uniformInput_outputEntropy (q n : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    pmfEntropyBase 2
        (channelOutputPMF (PMF.uniformFintype (Fin n → Fin q))
          (wordDeletionChannel (Fin q) n d hd0 hd1)) =
      (n : ℝ) * (1 - d) * Real.logb 2 q + binomialEntropyBase2 n (1 - d) := by
  simpa [Fintype.card_fin] using
    pmfEntropyBase_two_channelOutputPMF_uniform_wordDeletionChannel (Fin q) n d hd0 hd1

end UniformOutput

/-! ### 3. Finite-block and asymptotic capacity sandwich -/

section CapacitySandwich

/-- For every input `x : Fin n → Fin q`, the conditional output entropy of the $n$-block deletion
channel is at most `n * binEntropyBase2 d`. -/
theorem condEntropy_le_mul_binEntropyBase2 (q n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Fin q) :
    pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0 hd1 x) ≤ (n : ℝ) * binEntropyBase2 d := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [wordDeletionChannel_map_eq]
  calc
    pmfEntropyBase 2 ((wordDeletionMaskPMF n d hd0 hd1).map (deleteMask x))
        = pmfShannonEntropyReal ((wordDeletionMaskPMF n d hd0 hd1).map (deleteMask x)) /
            Real.log 2 := pmfEntropyBase_two_eq_div _ _
    _ ≤ pmfShannonEntropyReal (wordDeletionMaskPMF n d hd0 hd1) / Real.log 2 :=
          div_le_div_of_nonneg_right
            (pmfShannonEntropyReal_map_le (wordDeletionMaskPMF n d hd0 hd1) (deleteMask x))
            hlog2_pos.le
    _ = pmfEntropyBase 2 (wordDeletionMaskPMF n d hd0 hd1) := (pmfEntropyBase_two_eq_div _ _).symm
    _ = (n : ℝ) * binEntropyBase2 d := pmfEntropyBase_two_wordDeletionMaskPMF n d hd0 hd1

/-- Uniform-input mutual information lower bound:
`n * ((1 - d) * Real.logb 2 q - binEntropyBase2 d) ≤`
`channelMutualInfo u (wordDeletionChannel ...)`. -/
theorem uniformInput_mutualInfo_ge (q n : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (n : ℝ) * ((1 - d) * Real.logb 2 q - binEntropyBase2 d) ≤
      channelMutualInfo (PMF.uniformFintype (Fin n → Fin q))
        (wordDeletionChannel (Fin q) n d hd0 hd1) := by
  let u := PMF.uniformFintype (Fin n → Fin q)
  let W := wordDeletionChannel (Fin q) n d hd0 hd1
  have hout :
      (n : ℝ) * (1 - d) * Real.logb 2 q ≤ pmfEntropyBase 2 (channelOutputPMF u W) := by
    rw [uniformInput_outputEntropy]
    exact le_add_of_nonneg_right
      (binomialEntropyBase2_nonneg (sub_nonneg.mpr hd1) (sub_le_self 1 hd0))
  have hcond :
      ∑ x : Fin n → Fin q, (u x).toReal * pmfEntropyBase 2 (W x) ≤
        (n : ℝ) * binEntropyBase2 d := by
    calc
      ∑ x : Fin n → Fin q, (u x).toReal * pmfEntropyBase 2 (W x)
          ≤ ∑ x : Fin n → Fin q, (u x).toReal * ((n : ℝ) * binEntropyBase2 d) :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (condEntropy_le_mul_binEntropyBase2 q n d hd0 hd1 x)
                ENNReal.toReal_nonneg
      _ = (n : ℝ) * binEntropyBase2 d := by
            rw [← Finset.sum_mul, u.sum_toReal_eq_one, one_mul]
  rw [channelMutualInfo_eq_pmfEntropyBase_sub]
  linarith

private lemma pmfShannonEntropyReal_fiberCond_le_log_pow {q n : ℕ} (hq : 0 < q)
    (r : PMF (BoundedWord (Fin q) n)) (k : Fin (n + 1))
    (hk : r.map (lengthOfBoundedWord n) k ≠ 0) :
    pmfShannonEntropyReal (r.fiberCond (lengthOfBoundedWord n) k hk) ≤
      (k.1 : ℝ) * Real.log q := by
  classical
  have hkn : k.1 ≤ n := Nat.le_of_lt_succ k.isLt
  let e := BoundedWord.ofLengthEquiv (α := Fin q) hkn
  let c : PMF (BoundedWord (Fin q) n) := r.fiberCond (lengthOfBoundedWord n) k hk
  have hc_zero : ∀ y : BoundedWord (Fin q) n, y.val.length ≠ k.1 → c y = 0 := fun y hy ↦ by
    have hnot : y ∉ lengthOfBoundedWord n ⁻¹' {k} := by
      simp [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, val_lengthOfBoundedWord, hy]
    simp [c, PMF.fiberCond_apply, hnot]
  have hc_sum_sub :
      ∑ z : Fin k.1 → Fin q, c (boundedWordOfFn hkn z) = 1 := by
    have he_eq :
        (∑ z : Fin k.1 → Fin q, c (boundedWordOfFn hkn z)) =
          ∑ y : {y : BoundedWord (Fin q) n // y.val.length = k.1}, c y.1 := by
      symm
      refine Fintype.sum_equiv e _ _ fun y ↦ ?_
      have hval : boundedWordOfFn hkn (e y) = y.1 :=
        boundedWordOfFn_ofLengthEquiv hkn y.1 y.2
      rw [hval]
    rw [he_eq]
    have hfilt :
        (∑ y : {y : BoundedWord (Fin q) n // y.val.length = k.1}, c y.1) =
          ∑ y ∈ Finset.univ.filter (fun y : BoundedWord (Fin q) n ↦ y.val.length = k.1),
            c y := by
      rw [← Finset.sum_coe_sort
        (Finset.univ.filter fun y : BoundedWord (Fin q) n ↦ y.val.length = k.1)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun y ↦ by simp) _ _ fun _ ↦ rfl
    rw [hfilt, Finset.sum_filter]
    calc
      ∑ y : BoundedWord (Fin q) n, (if y.val.length = k.1 then c y else 0)
          = ∑ y : BoundedWord (Fin q) n, c y := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs with hy
              · rfl
              · exact (hc_zero y hy).symm
      _ = 1 := (tsum_fintype _).symm.trans c.tsum_coe
  let cFin : PMF (Fin k.1 → Fin q) :=
    ⟨fun z ↦ c (boundedWordOfFn hkn z),
      CompleteLattice.summable.hasSum_iff.2 ((tsum_fintype _).trans hc_sum_sub)⟩
  have hmap : cFin.map (boundedWordOfFn hkn) = c := by
    ext y
    by_cases hy : y.val.length = k.1
    · let z₀ : Fin k.1 → Fin q := e ⟨y, hy⟩
      have hz₀ : boundedWordOfFn hkn z₀ = y := boundedWordOfFn_ofLengthEquiv hkn y hy
      rw [PMF.map_apply, tsum_eq_single z₀]
      · simp only [hz₀, ↓reduceIte]
        change c (boundedWordOfFn hkn z₀) = c y
        rw [hz₀]
      · intro z hz
        have hne : y ≠ boundedWordOfFn hkn z := fun heq ↦
          hz ((boundedWordOfFn_injective hkn) (heq.symm.trans hz₀.symm))
        simp [hne]
    · rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      · exact (hc_zero y hy).symm
      · intro z
        have hne : y ≠ boundedWordOfFn hkn z := fun heq ↦
          hy (by simpa using congrArg (fun w : BoundedWord (Fin q) n ↦ w.val.length) heq)
        simp [hne]
  have hle : pmfShannonEntropyReal c ≤ Real.log (Fintype.card (Fin k.1 → Fin q)) := by
    rw [← hmap]
    exact (pmfShannonEntropyReal_map_le cFin (boundedWordOfFn hkn)).trans
      (pmfShannonEntropyReal_le_log_card cFin)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hle
  exact hle

/-- Erasure-like output entropy upper bound for an arbitrary input distribution
`p : PMF (Fin n → Fin q)`:
`pmfEntropyBase 2 (channelOutputPMF p W) ≤ binomialEntropyBase2 n (1 - d) + n * (1 - d) * logb 2 q`.
-/
theorem outputEntropy_le_of_pmf (q n : ℕ) (hq : 0 < q) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (p : PMF (Fin n → Fin q)) :
    pmfEntropyBase 2 (channelOutputPMF p (wordDeletionChannel (Fin q) n d hd0 hd1)) ≤
      binomialEntropyBase2 n (1 - d) + (n : ℝ) * (1 - d) * Real.logb 2 q := by
  let r := channelOutputPMF p (wordDeletionChannel (Fin q) n d hd0 hd1)
  let f := lengthOfBoundedWord (α := Fin q) n
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmarg := output_length_marginal q n d hd0 hd1 p
  have hgroup := pmfShannonEntropyReal_grouping r f
  have hfib :
      (∑ k : Fin (n + 1), if hk : r.map f k ≠ 0 then
          (r.map f k).toReal * pmfShannonEntropyReal (r.fiberCond f k hk) else 0) ≤
        ∑ k : Fin (n + 1), (r.map f k).toReal * ((k.1 : ℝ) * Real.log q) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : r.map f k = 0
    · simp [hk]
    · rw [dite_eq_left hk]
      exact mul_le_mul_of_nonneg_left
        (pmfShannonEntropyReal_fiberCond_le_log_pow hq r k hk) ENNReal.toReal_nonneg
  have hmean :
      (∑ k : Fin (n + 1), (r.map f k).toReal * ((k.1 : ℝ) * Real.log q)) =
        (n : ℝ) * (1 - d) * Real.log q := by
    have hm : ∀ k : Fin (n + 1), (r.map f k).toReal = binWeight n k.1 d := fun k ↦ by
      change ((channelOutputPMF p (wordDeletionChannel (Fin q) n d hd0 hd1)).map
        (lengthOfBoundedWord n) k).toReal = _
      rw [hmarg, binWeight_eq_toReal_binomialPMF n k d hd0 hd1]
    simp_rw [hm, show ∀ k : Fin (n + 1),
        binWeight n k.1 d * ((k.1 : ℝ) * Real.log q) =
          ((k.1 : ℝ) * binWeight n k.1 d) * Real.log q from fun _ ↦ by ring,
      ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) * binWeight n k d) (n + 1),
      sum_mul_binWeight_eq]
  have hent_le :
      pmfShannonEntropyReal r ≤
        pmfShannonEntropyReal (binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0)) +
          (n : ℝ) * (1 - d) * Real.log q := by
    have hgroup' :
        pmfShannonEntropyReal r ≤
          pmfShannonEntropyReal (r.map f) + (n : ℝ) * (1 - d) * Real.log q := by
      linarith
    simpa [r, f, hmarg] using hgroup'
  calc
    pmfEntropyBase 2 r
        = pmfShannonEntropyReal r / Real.log 2 := pmfEntropyBase_two_eq_div _ _
    _ ≤ (pmfShannonEntropyReal
            (binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0)) +
            (n : ℝ) * (1 - d) * Real.log q) / Real.log 2 :=
          div_le_div_of_nonneg_right hent_le hlog2_pos.le
    _ = pmfEntropyBase 2
            (binomialPMF n (1 - d) (sub_nonneg.mpr hd1) (sub_le_self 1 hd0)) +
          (n : ℝ) * (1 - d) * Real.logb 2 q := by
          rw [add_div, pmfEntropyBase_two_eq_div, Real.logb, mul_div_assoc]
    _ = binomialEntropyBase2 n (1 - d) + (n : ℝ) * (1 - d) * Real.logb 2 q := by
          rw [binomialEntropyBase2_eq_pmfEntropyBase]

/-- For every input distribution `p : PMF (Fin n → Fin q)`, conditional output entropy is bounded
below by the output-length entropy `binomialEntropyBase2 n (1 - d)`. -/
theorem binomialEntropyBase2_le_condEntropy (q n : ℕ) (hq : 0 < q) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (p : PMF (Fin n → Fin q)) :
    binomialEntropyBase2 n (1 - d) ≤
      ∑ x : Fin n → Fin q,
        (p x).toReal * pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0 hd1 x) := by
  have _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hrow : ∀ x : Fin n → Fin q,
      binomialEntropyBase2 n (1 - d) ≤
        pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0 hd1 x) := fun x ↦ by
    rw [← binomialEntropyBase2_eq_pmfEntropyBase n (1 - d) (sub_nonneg.mpr hd1)
        (sub_le_self 1 hd0),
      ← wordDeletionChannel_map_length (Fin q) n d hd0 hd1 x,
      pmfEntropyBase_two_eq_div, pmfEntropyBase_two_eq_div]
    exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le _ _) hlog2_pos.le
  calc
    binomialEntropyBase2 n (1 - d)
        = ∑ x : Fin n → Fin q, (p x).toReal * binomialEntropyBase2 n (1 - d) := by
            rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    _ ≤ ∑ x : Fin n → Fin q,
          (p x).toReal * pmfEntropyBase 2 (wordDeletionChannel (Fin q) n d hd0 hd1 x) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hrow x) ENNReal.toReal_nonneg

/-- Erasure-channel upper bound on mutual information: for every input distribution
`p : PMF (Fin n → Fin q)`,
`channelMutualInfo p (wordDeletionChannel (Fin q) n d hd0 hd1) ≤ n * (1 - d) * Real.logb 2 q`. -/
theorem channelMutualInfo_le_erasure (q n : ℕ) (hq : 0 < q) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (p : PMF (Fin n → Fin q)) :
    channelMutualInfo p (wordDeletionChannel (Fin q) n d hd0 hd1) ≤
      (n : ℝ) * (1 - d) * Real.logb 2 q := by
  rw [channelMutualInfo_eq_pmfEntropyBase_sub]
  linarith [outputEntropy_le_of_pmf q n hq d hd0 hd1 p,
    binomialEntropyBase2_le_condEntropy q n hq d hd0 hd1 p]

private lemma deletionPerSymbolCapacity_eq (α : Type*) [Fintype α] (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    deletionPerSymbolCapacity α n d hd0 hd1 =
      infoCapacity (wordDeletionChannel α n d hd0 hd1) / (n : ℝ) :=
  rfl

/-- Finite-block capacity sandwich: for `0 < q`, `1 ≤ n`, and `0 ≤ d ≤ 1`,
`(1 - d) * Real.logb 2 q - binEntropyBase2 d ≤ deletionPerSymbolCapacity (Fin q) n d hd0 hd1`
and `deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ≤ (1 - d) * Real.logb 2 q`. -/
theorem finiteBlock_capacity_sandwich (q n : ℕ) (hq : 0 < q) (hn : 1 ≤ n) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) :
    (1 - d) * Real.logb 2 q - binEntropyBase2 d ≤
        deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ∧
      deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ≤ (1 - d) * Real.logb 2 q := by
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [deletionPerSymbolCapacity_eq]
  constructor
  · have hmi := uniformInput_mutualInfo_ge q n d hd0 hd1
    have hcap := channelMutualInfo_le_infoCapacity (PMF.uniformFintype (Fin n → Fin q))
      (wordDeletionChannel (Fin q) n d hd0 hd1)
    rw [le_div_iff₀ hn_pos]
    nlinarith
  · rw [div_le_iff₀ hn_pos, infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.uniformFintype (Fin n → Fin q), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact (channelMutualInfo_le_erasure q n hq d hd0 hd1 p).trans_eq (by ring)

/-- Asymptotic capacity sandwich: for `0 < q` and `0 ≤ d ≤ 1`,
`(1 - d) * Real.logb 2 q - binEntropyBase2 d ≤ deletionAsymptoticCapacity (Fin q) d hd0 hd1`
and `deletionAsymptoticCapacity (Fin q) d hd0 hd1 ≤ (1 - d) * Real.logb 2 q`. -/
theorem asymptotic_capacity_sandwich (q : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (1 - d) * Real.logb 2 q - binEntropyBase2 d ≤
        deletionAsymptoticCapacity (Fin q) d hd0 hd1 ∧
      deletionAsymptoticCapacity (Fin q) d hd0 hd1 ≤ (1 - d) * Real.logb 2 q := by
  constructor
  · refine ge_of_tendsto (tendsto_deletionPerSymbolCapacity (Fin q) d hd0 hd1) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (finiteBlock_capacity_sandwich q n (NeZero.pos q) hn d hd0 hd1).1
  · exact (deletionAsymptoticCapacity_le_deletionPerSymbolCapacity (Fin q) d hd0 hd1
      one_ne_zero).trans
      (finiteBlock_capacity_sandwich q 1 (NeZero.pos q) le_rfl d hd0 hd1).2

/-- Erasure upper bound on asymptotic per-symbol deletion capacity:
`deletionAsymptoticCapacity (Fin q) d hd0 hd1 ≤ (1 - d) * Real.logb 2 q`. -/
theorem asymptotic_capacity_le (q : ℕ) [NeZero q] (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    deletionAsymptoticCapacity (Fin q) d hd0 hd1 ≤ (1 - d) * Real.logb 2 q :=
  (asymptotic_capacity_sandwich q d hd0 hd1).2

end CapacitySandwich

/-! ### 4. Small-deletion lower bound and Section 3 comparison bounds -/

section SmallDeletionAndComparisons

/-- Explicit small-$d$ lower bound: for `2 ≤ q` and `0 < d < 1`,
`Real.logb 2 q + d * Real.logb 2 d - d * (Real.logb 2 q + 1 / Real.log 2) ≤`
`deletionAsymptoticCapacity (Fin q) d hd0.le hd1.le`. -/
theorem smallDeletion_explicit_lower_bound (q : ℕ) (hq : 2 ≤ q) (d : ℝ) (hd0 : 0 < d)
    (hd1 : d < 1) :
    Real.logb 2 q + d * Real.logb 2 d - d * (Real.logb 2 q + 1 / Real.log 2) ≤
      @deletionAsymptoticCapacity (Fin q) _ ⟨⟨0, by omega⟩⟩ d hd0.le hd1.le := by
  let _ : NeZero q := ⟨by omega⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h1d_pos : 0 < 1 - d := sub_pos.mpr hd1
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1d_pos)
  rw [Real.log_inv] at hlog_inv
  have hmul : (1 - d) * (-Real.log (1 - d)) ≤ (1 - d) * ((1 - d)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog_inv h1d_pos.le
  have hsimp : (1 - d) * ((1 - d)⁻¹ - 1) = d := by
    field_simp [h1d_pos.ne']
    ring
  rw [hsimp] at hmul
  have hbin_le : binEntropyBase2 d ≤ -d * Real.logb 2 d + d / Real.log 2 := by
    rw [binEntropyBase2_eq_logb]
    simp_rw [Real.logb]
    have hdiv : -(1 - d) * (Real.log (1 - d) / Real.log 2) ≤ d / Real.log 2 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    linarith
  have hs := (asymptotic_capacity_sandwich q d hd0.le hd1.le).1
  linarith [show (1 - d) * Real.logb 2 q - (-d * Real.logb 2 d + d / Real.log 2) =
    Real.logb 2 q + d * Real.logb 2 d - d * (Real.logb 2 q + 1 / Real.log 2) by ring]

/-- Leading-order small-$d$ asymptotic lower bound: for `2 ≤ q`, there exists a remainder
`r =O[nhdsWithin 0 (Set.Ioi 0)] id` such that for every `d ∈ (0, 1)`,
`Real.logb 2 q + d * Real.logb 2 d + r d ≤ deletionAsymptoticCapacity (Fin q) d hd0.le hd1.le`. -/
theorem smallDeletion_lower_bound (q : ℕ) (hq : 2 ≤ q) :
    ∃ r : ℝ → ℝ, r =O[nhdsWithin 0 (Set.Ioi 0)] id ∧
      ∀ (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1),
        Real.logb 2 q + d * Real.logb 2 d + r d ≤
          @deletionAsymptoticCapacity (Fin q) _ ⟨⟨0, by omega⟩⟩ d hd0.le hd1.le := by
  let c : ℝ := Real.logb 2 q + 1 / Real.log 2
  refine ⟨fun d ↦ -d * c, Asymptotics.IsBigO.of_bound |c| (Filter.Eventually.of_forall fun d ↦ ?_),
    fun d hd0 hd1 ↦ ?_⟩
  · simp only [Real.norm_eq_abs, id_eq, abs_mul, abs_neg, mul_comm |d| |c|]
    exact le_rfl
  · simpa [c, sub_eq_add_neg] using smallDeletion_explicit_lower_bound q hq d hd0 hd1

/-- Basic uniform-input lower bound `LB₁(q, d) = (1 - d) log₂ q - h₂(d)`. -/
def lb1 (q : ℕ) (d : ℝ) : ℝ :=
  (1 - d) * Real.logb 2 q - binEntropyBase2 d

/-- Definitional unfolding of `lb1`. -/
theorem lb1_def (q : ℕ) (d : ℝ) :
    lb1 q d = (1 - d) * Real.logb 2 q - binEntropyBase2 d :=
  rfl

/-- Diggavi–Grossglauser lower bound `LB₂(q, d) = log₂ q - d log₂(q - 1) - h₂(d)`. -/
def lb2 (q : ℕ) (d : ℝ) : ℝ :=
  Real.logb 2 q - d * Real.logb 2 (q - 1 : ℝ) - binEntropyBase2 d

/-- Definitional unfolding of `lb2`. -/
theorem lb2_def (q : ℕ) (d : ℝ) :
    lb2 q d = Real.logb 2 q - d * Real.logb 2 (q - 1 : ℝ) - binEntropyBase2 d :=
  rfl

/-- Erasure capacity upper bound `UB(q, d) = (1 - d) log₂ q`. -/
def ub (q : ℕ) (d : ℝ) : ℝ :=
  (1 - d) * Real.logb 2 q

/-- Definitional unfolding of `ub`. -/
theorem ub_def (q : ℕ) (d : ℝ) :
    ub q d = (1 - d) * Real.logb 2 q :=
  rfl

/-- Equivalent `log₂(q / (q - 1)) + (1 - d) log₂(q - 1) - h₂(d)` form of `lb2` for `2 ≤ q`. -/
theorem lb2_eq_logb_div (q : ℕ) (hq : 2 ≤ q) (d : ℝ) :
    lb2 q d =
      Real.logb 2 ((q : ℝ) / ((q : ℝ) - 1)) + (1 - d) * Real.logb 2 ((q : ℝ) - 1) -
        binEntropyBase2 d := by
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : q ≠ 0)
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [lb2_def, Real.logb_div hq0 hq1]
  ring

/-- For `2 ≤ q` and `0 ≤ d`, `lb1 q d ≤ lb2 q d`. -/
theorem lb1_le_lb2 (q : ℕ) (hq : 2 ≤ q) (d : ℝ) (hd : 0 ≤ d) :
    lb1 q d ≤ lb2 q d := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : Real.logb 2 ((q : ℝ) - 1) ≤ Real.logb 2 q :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  rw [lb1_def, lb2_def]
  nlinarith

/-- Non-degenerate concrete sandwich witness at `q = 3`, `n = 4`, `d = 1 / 5`:
`0 < lb1 3 (1 / 5) < lb2 3 (1 / 5)`, the finite-block capacity lies in
`[lb1 3 (1 / 5), ub 3 (1 / 5)]`, and `ub 3 (1 / 5) < Real.logb 2 3`. -/
theorem witness_q3_n4_sandwich :
    0 < lb1 3 (1 / 5) ∧
      lb1 3 (1 / 5) < lb2 3 (1 / 5) ∧
      lb1 3 (1 / 5) ≤ deletionPerSymbolCapacity (Fin 3) 4 (1 / 5) (by norm_num) (by norm_num) ∧
      deletionPerSymbolCapacity (Fin 3) 4 (1 / 5) (by norm_num) (by norm_num) ≤ ub 3 (1 / 5) ∧
      ub 3 (1 / 5) < Real.logb 2 3 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_pow : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hlogb_gt : (3 / 2 : ℝ) < Real.logb 2 3 := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    norm_num at hlog_pow ⊢
    linarith
  have hbin_le : binEntropyBase2 (1 / 5) ≤ 1 := binEntropyBase2_le_one (1 / 5)
  have hlb1_pos : 0 < lb1 3 (1 / 5) := by
    rw [lb1_def]
    norm_num
    linarith
  have hlt_lb : lb1 3 (1 / 5) < lb2 3 (1 / 5) := by
    rw [lb1_def, lb2_def]
    norm_num
    have hlogb2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    linarith
  have hsand := finiteBlock_capacity_sandwich 3 4 (by norm_num) (by norm_num) (1 / 5)
    (by norm_num) (by norm_num)
  have hub_lt : ub 3 (1 / 5) < Real.logb 2 3 := by
    rw [ub_def]
    linarith
  exact ⟨hlb1_pos, hlt_lb, hsand.1, hsand.2, hub_lt⟩

end SmallDeletionAndComparisons

end Papers.arxiv_2607_19559

end
