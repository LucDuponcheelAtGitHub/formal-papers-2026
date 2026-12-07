module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_29390.RandomObjects

/-!
# Extension III (Uniform Specializations): Conditional Uniform and Product-Uniform Priors

This module formalizes the symmetric and product-uniform specializations of Section 6.3
(lines 518–573) of `arXiv:2608.29390v1`, where the number of
objects $K \in \{0, 1, \dots, n\}$ is random and conditional allocations on each layer
$\Gamma_{n,k}$ are uniform (`tfCondUniformPrior`), including the posterior object-count
distribution $\pi'_K(k \mid s)$, Proposition 5 expressing $\alpha_i(s)$ as a posterior expectation
of $\alpha^\pm(x, K)$, the product-uniform prior $\pi'_*$ on $\Gamma'$, coordinatewise i.i.d.
$\mathrm{Bernoulli}(1/2)$ occupancy and independent signals, closed-form single-site Bayes ratios
for $\alpha_i(s)$, and the optimal expected reward under $\pi'_*$.

## Main declarations

* Conditional uniform prior & Proposition 5: `Papers.arxiv_2608_29390.tfCondUniformPrior`,
  `Papers.arxiv_2608_29390.tfRandMarginalProb_tfCondUniformPrior`,
  `Papers.arxiv_2608_29390.tfPostObjectCountProb`,
  `Papers.arxiv_2608_29390.tfRandEmptyBoxProb_tfCondUniformPrior_of_eq_zero`,
  `Papers.arxiv_2608_29390.tfRandEmptyBoxProb_tfCondUniformPrior_of_eq_one`.
* Uniform prior $\pi'_*$ on $\Gamma'$: `Papers.arxiv_2608_29390.tfRandUniformPrior`,
  `Papers.arxiv_2608_29390.tfBinomObjectCountPrior`,
  `Papers.arxiv_2608_29390.tfCondUniformPrior_tfBinomObjectCountPrior`,
  `Papers.arxiv_2608_29390.tfUniformObjectCountPrior`,
  `Papers.arxiv_2608_29390.tfCondUniformPrior_tfUniformObjectCountPrior_ne`,
  `Papers.arxiv_2608_29390.tfRandUniformMeasure`,
  `Papers.arxiv_2608_29390.iIndepFun_fst_coord_tfRandUniformMeasure`,
  `Papers.arxiv_2608_29390.tfUniformSiteMarginal`,
  `Papers.arxiv_2608_29390.tfRandMarginalProb_tfRandUniformPrior`,
  `Papers.arxiv_2608_29390.iIndepFun_snd_coord_tfRandUniformMeasure`,
  `Papers.arxiv_2608_29390.tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_zero`,
  `Papers.arxiv_2608_29390.tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_one`,
  `Papers.arxiv_2608_29390.tfRandOptimalReward_eq_sum_tfRandUniformPrior`,
  `Papers.arxiv_2608_29390.sum_tfRandEmptyBoxProb_line514_counterexample`.

## Source correspondence

Formalizes Section 6.3 (lines 518–573) of `arXiv:2608.29390v1`:
posterior object-count law (`line 520`), Proposition 5 (`lines 523–541`), binomial characterization
of $\pi'_*$ (`lines 543–547`), coordinatewise i.i.d. $\mathrm{Bernoulli}(1/2)$ occupancy and
independent signals (`lines 549–557`), closed-form $\alpha_i(s)$ (`lines 558–568`), and optimal
expected reward (`lines 569–572`).

## Formalization Notes

In `arXiv:2608.29390v1`, Section 6.3 (line 514) states
$\sum_{i=1}^n \alpha_i(s, \pi') = n - \mathrm{E}[K \mid \pi']$ with the unconditional prior
expectation $\mathrm{E}[K \mid \pi']$ rather than the posterior expectation
$\mathrm{E}[K \mid S = s, \pi']$ given the observed signal $S = s$. For $n = 2$, $a = b = 3/4$,
$\pi' = \pi'_*$, and $s = (0, 0)$, the left-hand side equals $3/2$ while
$2 - \mathrm{E}[K \mid \pi'_*] = 1$ (`sum_tfRandEmptyBoxProb_line514_counterexample`). The sharp
repaired identity `sum_tfRandEmptyBoxProb_eq_sub` in `Papers.arxiv_2608_29390.RandomObjects`
replaces $\mathrm{E}[K \mid \pi']$ by $\mathrm{E}[K \mid S = s, \pi']$. Additionally, line 571
writes $\prod_{j=1}^n P(S_i = s_i)$ with dummy index $j$ and free index $i$;
`tfRandOptimalReward_eq_sum_tfRandUniformPrior` uses the intended product
$\prod_{j=1}^n P(S_j = s_j)$.
-/

public section

open scoped ENNReal ProbabilityTheory
open MeasureTheory

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

private lemma cond_real_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {A : Set Ω₀} (hA : MeasurableSet A) (B : Set Ω₀) :
    (P[|A]).real B = P.real (A ∩ B) / P.real A := by
  by_cases hPA : P A = 0
  · have h0 : P.real A = 0 := by simp [measureReal_def, hPA]
    simp [cond_eq_zero_of_meas_eq_zero hPA, h0]
  · rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, measureReal_def, measureReal_def]

/-! ### 1. Conditional Uniform Specialization and Proposition 5 -/

/-- Two-step prior with arbitrary object-count law `πK` and conditional uniform allocation
`tfUniformPrior n k.1` on each layer $\Gamma_{n,k}$ (`GraLiSon.tex`, line 518). -/
noncomputable def tfCondUniformPrior {n : ℕ} (πK : PMF (Fin (n + 1))) :
    PMF (TFRandAllocation n) :=
  tfTwoStepPrior πK (fun k ↦ tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2))

theorem tfCondUniformPrior_def {n : ℕ} (πK : PMF (Fin (n + 1))) :
    tfCondUniformPrior πK =
      tfTwoStepPrior πK (fun k ↦ tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2)) := by rfl

/-- Real mass of `tfCondUniformPrior πK` at `γ` equals
$\pi'_K(k(\gamma)) / \binom{n}{k(\gamma)}$. -/
@[simp] theorem toReal_tfCondUniformPrior {n : ℕ} (πK : PMF (Fin (n + 1)))
    (γ : TFRandAllocation n) :
    (tfCondUniformPrior πK γ).toReal =
      (πK ⟨tfObjectCount γ, Nat.lt_succ_of_le (tfObjectCount_le γ)⟩).toReal *
        (1 / (n.choose (tfObjectCount γ) : ℝ)) := by
  rw [tfCondUniformPrior_def, toReal_tfTwoStepPrior, toReal_tfUniformPrior]

/-- Marginal signal probability under `tfCondUniformPrior πK` and identical testing:
$p(s \mid \pi') = \binom{n}{x}^{-1} \sum_{k=0}^n g_{n,k}(x) \pi'_K(k)$ for $x = M(s)$. -/
theorem tfRandMarginalProb_tfCondUniformPrior {n : ℕ} (a b : ℝ) (πK : PMF (Fin (n + 1)))
    (s : TFSignal n) :
    tfRandMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfCondUniformPrior πK) s =
      (n.choose (tfZeroCount s) : ℝ)⁻¹ *
        ∑ k : Fin (n + 1), tfZeroConvPMF n k.1 a b (tfZeroCount s) * (πK k).toReal := by
  rw [tfCondUniformPrior_def, tfRandMarginalProb_tfTwoStepPrior]
  simp_rw [← tfSymmMarginalProb_def, tfSymmMarginalProb_eq_div_choose]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Posterior distribution $\pi'_K(k \mid s) = \frac{g_{n,k}(x) \pi'_K(k)}{\sum_{j=0}^n g_{n,j}(x)
\pi'_K(j)}$ of the object count $K$ given signal zero-count $x = M(s)$ (`GraLiSon.tex`, line 520).
-/
noncomputable def tfPostObjectCountProb (n : ℕ) (a b : ℝ) (πK : PMF (Fin (n + 1))) (x : ℕ)
    (k : Fin (n + 1)) : ℝ :=
  (tfZeroConvPMF n k.1 a b x * (πK k).toReal) /
    ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b x * (πK j).toReal

theorem tfPostObjectCountProb_def (n : ℕ) (a b : ℝ) (πK : PMF (Fin (n + 1))) (x : ℕ)
    (k : Fin (n + 1)) :
    tfPostObjectCountProb n a b πK x k =
      (tfZeroConvPMF n k.1 a b x * (πK k).toReal) /
        ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b x * (πK j).toReal := by rfl

/-- `tfPostObjectCountProb` sums to `1` over `k : Fin (n + 1)` whenever the denominator is nonzero.
-/
theorem sum_tfPostObjectCountProb_eq_one {n x : ℕ} {a b : ℝ} {πK : PMF (Fin (n + 1))}
    (hden : ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b x * (πK j).toReal ≠ 0) :
    ∑ k : Fin (n + 1), tfPostObjectCountProb n a b πK x k = 1 := by
  simp_rw [tfPostObjectCountProb_def, ← Finset.sum_div]; exact div_self hden

/-- Under `tfCondUniformPrior πK` and identical testing, the conditional probability of
`tfObjectCount ω.1 = k.1` given `ω.2 = s` equals `tfPostObjectCountProb n a b πK (tfZeroCount s) k`.
-/
theorem tfRandMeasure_cond_snd_real_objectCount {n : ℕ} {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (πK : PMF (Fin (n + 1)))
    (s : TFSignal n) (k : Fin (n + 1)) :
    (tfRandMeasure (Function.const (Fin n) a) (Function.const (Fin n) b)
        (fun _ ↦ ha) (fun _ ↦ hb) (tfCondUniformPrior πK))[|{ω | ω.2 = s}].real
        {ω | tfObjectCount ω.1 = k.1} =
      tfPostObjectCountProb n a b πK (tfZeroCount s) k := by
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [cond_real_apply _ MeasurableSet.of_discrete]
  have hsnd : (tfRandMeasure (Function.const (Fin n) a) (Function.const (Fin n) b)
      (fun _ ↦ ha) (fun _ ↦ hb) (tfCondUniformPrior πK)).real {ω | ω.2 = s} =
      tfRandMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfCondUniformPrior πK) s :=
    tfRandMeasure_real_snd_eq _ _ _ _ _ s
  have hinter : ({ω : TFRandAllocation n × TFSignal n | ω.2 = s} ∩
      {ω | tfObjectCount ω.1 = k.1}) =
      {ω | tfObjectCount ω.1 = k.1 ∧ ω.2 = s} := by ext ⟨_, _⟩; simp [and_comm]
  rw [hsnd, tfRandMarginalProb_tfCondUniformPrior, hinter,
    tfRandMeasure_real_prod_pred (Function.const (Fin n) a) (Function.const (Fin n) b)
      (fun _ ↦ ha) (fun _ ↦ hb) (tfCondUniformPrior πK) (fun γ ↦ tfObjectCount γ = k.1) (· = s)]
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  have hfib : (∑ γ ∈ Finset.univ.filter (fun γ : TFRandAllocation n ↦ tfObjectCount γ = k.1),
      (tfCondUniformPrior πK γ).toReal *
        tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ s) =
      (πK k).toReal * tfSymmMarginalProb n k.1 (Nat.lt_succ_iff.mp k.2) a b s := by
    rw [tfSymmMarginalProb_def, tfMarginalProb_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_bij
      (fun γ hγ ↦ (⟨γ, (tfObjectCount_def γ).symm.trans (Finset.mem_filter.mp hγ).2⟩ :
        TFAllocation n k.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun γ' _ ↦ ⟨γ'.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (tfObjectCount_def γ'.1).trans γ'.2⟩, Subtype.ext rfl⟩)
      (fun γ hγ ↦ ?_)
    have hcnt : tfObjectCount γ = k.1 := (Finset.mem_filter.mp hγ).2
    simp only [toReal_tfCondUniformPrior, toReal_tfUniformPrior, hcnt]
    ring
  rw [hfib, tfSymmMarginalProb_eq_div_choose, tfPostObjectCountProb_def, div_eq_mul_inv]
  by_cases hden : ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b (tfZeroCount s) * (πK j).toReal = 0
  · simp [hden]
  · field_simp [hCx, hden]

private lemma toReal_tfCondUniformPrior_alloc {n : ℕ} (πK : PMF (Fin (n + 1))) (k : Fin (n + 1))
    (γ : TFAllocation n k.1) :
    (tfCondUniformPrior πK γ.1).toReal =
      (πK k).toReal * (tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2) γ).toReal := by
  rw [toReal_tfCondUniformPrior]
  have hk : (⟨tfObjectCount γ.1, Nat.lt_succ_of_le (tfObjectCount_le γ.1)⟩ : Fin (n + 1)) = k :=
    Fin.ext ((tfObjectCount_def γ.1).trans γ.2)
  rw [hk, toReal_tfUniformPrior, tfObjectCount_def, γ.2]

/-- Posterior expected object count $\mathrm{E}[K \mid S = s, \pi']$ under `tfCondUniformPrior`
and identical testing equals $\sum_{k=0}^n k \, \pi'_K(k \mid s)$. -/
theorem tfPostExpectedObjectCount_tfCondUniformPrior {n : ℕ} (a b : ℝ) (πK : PMF (Fin (n + 1)))
    (s : TFSignal n) :
    tfPostExpectedObjectCount (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfCondUniformPrior πK) s =
      ∑ k : Fin (n + 1), (k.1 : ℝ) * tfPostObjectCountProb n a b πK (tfZeroCount s) k := by
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [tfPostExpectedObjectCount_def, ← (tfAllocationSigmaEquivRand n).sum_comp
    (fun γ ↦ (tfObjectCount γ : ℝ) *
      tfRandPosteriorProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfCondUniformPrior πK) γ s), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ γ : TFAllocation n k.1,
      (tfObjectCount γ.1 : ℝ) *
        tfRandPosteriorProb (Function.const (Fin n) a) (Function.const (Fin n) b)
          (tfCondUniformPrior πK) γ.1 s =
        (k.1 : ℝ) * (((πK k).toReal *
          ((tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2) γ).toReal *
            tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s)) /
          tfRandMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b)
            (tfCondUniformPrior πK) s) := fun γ ↦ by
    rw [tfRandPosteriorProb_def, tfRandJointProb_def, toReal_tfCondUniformPrior_alloc,
      tfObjectCount_def, γ.2]
    ring
  simp_rw [tfAllocationSigmaEquivRand_apply, hinner, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.mul_sum, ← tfMarginalProb_eq_sum_mul, ← tfSymmMarginalProb_def,
    tfSymmMarginalProb_eq_div_choose, tfRandMarginalProb_tfCondUniformPrior,
    tfPostObjectCountProb_def, div_eq_mul_inv]
  by_cases hden : ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b (tfZeroCount s) * (πK j).toReal = 0
  · simp [hden]
  · field_simp [hCx, hden]

private lemma sum_filter_empty_tfCondUniformPrior_mul {n : ℕ} (a b : ℝ) (πK : PMF (Fin (n + 1)))
    (i : Fin n) (s : TFSignal n) :
    (∑ γ ∈ Finset.univ.filter (fun γ : TFRandAllocation n ↦ γ i = 0),
      (tfCondUniformPrior πK γ).toReal *
        tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ s) =
      ∑ k : Fin (n + 1), (πK k).toReal *
        ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k.1 ↦ γ.1 i = 0),
          (tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2) γ).toReal *
            tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s := by
  rw [Finset.sum_filter, ← (tfAllocationSigmaEquivRand n).sum_comp
    (fun γ ↦ if γ i = 0 then (tfCondUniformPrior πK γ).toReal *
      tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ s else 0),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [tfAllocationSigmaEquivRand_apply, toReal_tfCondUniformPrior_alloc, mul_assoc,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  split_ifs <;> ring

/-- **Proposition 5 (part 1)** (`GraLiSon.tex`, lines 524–527): under `tfCondUniformPrior πK` and
identical testing with $a, b \in [0, 1]$, if $s_i = 0$ and the marginal denominator is nonzero,
then $1 \le M(s) \le n$ and $\alpha_i(s) = \sum_{k=0}^n \alpha^-(M(s), k) \pi'_K(k \mid s)$. -/
theorem tfRandEmptyBoxProb_tfCondUniformPrior_of_eq_zero {n : ℕ} {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (πK : PMF (Fin (n + 1))) {i : Fin n}
    {s : TFSignal n} (hs : s i = 0)
    (hden : ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b (tfZeroCount s) * (πK j).toReal ≠ 0) :
    (1 ≤ tfZeroCount s ∧ tfZeroCount s ≤ n) ∧
      tfRandEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfCondUniformPrior πK) i s =
      ∑ k : Fin (n + 1), tfAlphaMinus n k.1 a b (tfZeroCount s) *
        tfPostObjectCountProb n a b πK (tfZeroCount s) k := by
  refine ⟨⟨pos_tfZeroCount_of_eq_zero hs, tfZeroCount_le s⟩, ?_⟩
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [tfRandEmptyBoxProb_eq_div, ← tfRandMarginalProb_eq_sum_mul,
    tfRandMarginalProb_tfCondUniformPrior, sum_filter_empty_tfCondUniformPrior_mul]
  have hterm : ∀ k : Fin (n + 1),
      (πK k).toReal *
        (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k.1 ↦ γ.1 i = 0),
          (tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2) γ).toReal *
            tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s) =
      (n.choose (tfZeroCount s) : ℝ)⁻¹ *
        (tfAlphaMinus n k.1 a b (tfZeroCount s) *
          (tfZeroConvPMF n k.1 a b (tfZeroCount s) * (πK k).toReal)) := fun k ↦ by
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    rw [sum_filter_empty_tfUniformPrior_mul_eq_of_eq_zero hk a b hs]
    by_cases hgk : tfZeroConvPMF n k.1 a b (tfZeroCount s) = 0
    · simp only [hgk, mul_zero, zero_mul]
      rcases eq_or_lt_of_le hk with hkn | hklt
      · simp [hkn]
      · have hx1 : 1 ≤ tfZeroCount s := pos_tfZeroCount_of_eq_zero hs
        have hstep := tfZeroConvPMF_succ_step hklt hx1 a b
        rw [hgk] at hstep
        have hnonneg1 : 0 ≤ b * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s - 1) :=
          mul_nonneg hb.1 (tfZeroConvPMF_nonneg _ _ ha hb _)
        have hnonneg2 : 0 ≤ (1 - b) * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s) :=
          mul_nonneg (sub_nonneg.mpr hb.2) (tfZeroConvPMF_nonneg _ _ ha hb _)
        have hb0 : b * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s - 1) = 0 := by linarith
        have hzero : b * (((n - k.1 : ℕ) : ℝ) / (tfZeroCount s : ℝ)) *
            tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s - 1) = 0 := by
          calc
            _ = (((n - k.1 : ℕ) : ℝ) / (tfZeroCount s : ℝ)) *
                  (b * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s - 1)) := by ring
            _ = 0 := by rw [hb0, mul_zero]
        rw [hzero, zero_div, mul_zero]
    · rw [tfAlphaMinus_def]; field_simp [hCx, hgk]
  simp_rw [hterm, ← Finset.mul_sum, tfPostObjectCountProb_def]
  field_simp [hCx, hden]
  rw [← Finset.sum_div, mul_div_cancel₀ _ hden]

/-- **Proposition 5 (part 2)** (`GraLiSon.tex`, lines 528–531): under `tfCondUniformPrior πK` and
identical testing with $a, b \in [0, 1]$, if $s_i = 1$ and the marginal denominator is nonzero,
then $M(s) \le n - 1$ and $\alpha_i(s) = \sum_{k=0}^n \alpha^+(M(s), k) \pi'_K(k \mid s)$. -/
theorem tfRandEmptyBoxProb_tfCondUniformPrior_of_eq_one {n : ℕ} {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (πK : PMF (Fin (n + 1))) {i : Fin n}
    {s : TFSignal n} (hs : s i = 1)
    (hden : ∑ j : Fin (n + 1), tfZeroConvPMF n j.1 a b (tfZeroCount s) * (πK j).toReal ≠ 0) :
    tfZeroCount s ≤ n - 1 ∧
      tfRandEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfCondUniformPrior πK) i s =
      ∑ k : Fin (n + 1), tfAlphaPlus n k.1 a b (tfZeroCount s) *
        tfPostObjectCountProb n a b πK (tfZeroCount s) k := by
  refine ⟨tfZeroCount_le_pred_of_eq_one hs, ?_⟩
  have hCx : (n.choose (tfZeroCount s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfZeroCount_le s)).ne'
  rw [tfRandEmptyBoxProb_eq_div, ← tfRandMarginalProb_eq_sum_mul,
    tfRandMarginalProb_tfCondUniformPrior, sum_filter_empty_tfCondUniformPrior_mul]
  have hterm : ∀ k : Fin (n + 1),
      (πK k).toReal *
        (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k.1 ↦ γ.1 i = 0),
          (tfUniformPrior n k.1 (Nat.lt_succ_iff.mp k.2) γ).toReal *
            tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s) =
      (n.choose (tfZeroCount s) : ℝ)⁻¹ *
        (tfAlphaPlus n k.1 a b (tfZeroCount s) *
          (tfZeroConvPMF n k.1 a b (tfZeroCount s) * (πK k).toReal)) := fun k ↦ by
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    rw [sum_filter_empty_tfUniformPrior_mul_eq_of_eq_one hk a b hs]
    by_cases hgk : tfZeroConvPMF n k.1 a b (tfZeroCount s) = 0
    · simp only [hgk, mul_zero, zero_mul]
      rcases eq_or_lt_of_le hk with hkn | hklt
      · simp [hkn]
      · have h1b0 : (1 - b) * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s) = 0 := by
          rcases Nat.eq_zero_or_pos (tfZeroCount s) with hx0 | hx1
          · have hstep := tfZeroConvPMF_zero_step hklt a b
            rw [hx0] at hgk ⊢; rw [hgk] at hstep; exact hstep.symm
          · have hstep := tfZeroConvPMF_succ_step hklt hx1 a b
            rw [hgk] at hstep
            have hnonneg1 : 0 ≤ b * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s - 1) :=
              mul_nonneg hb.1 (tfZeroConvPMF_nonneg _ _ ha hb _)
            have hnonneg2 : 0 ≤ (1 - b) * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s) :=
              mul_nonneg (sub_nonneg.mpr hb.2) (tfZeroConvPMF_nonneg _ _ ha hb _)
            linarith
        have hzero : (1 - b) * (((n - k.1 : ℕ) : ℝ) / ((n - tfZeroCount s : ℕ) : ℝ)) *
            tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s) = 0 := by
          calc
            _ = (((n - k.1 : ℕ) : ℝ) / ((n - tfZeroCount s : ℕ) : ℝ)) *
                  ((1 - b) * tfZeroConvPMF (n - 1) k.1 a b (tfZeroCount s)) := by ring
            _ = 0 := by rw [h1b0, mul_zero]
        rw [hzero, zero_div, mul_zero]
    · rw [tfAlphaPlus_def]; field_simp [hCx, hgk]
  simp_rw [hterm, ← Finset.mul_sum, tfPostObjectCountProb_def]
  field_simp [hCx, hden]
  rw [← Finset.sum_div, mul_div_cancel₀ _ hden]

/-! ### 2. Uniform Prior $\pi'_*$ on $\Gamma'$ and Site-by-Site Independence -/

/-- Uniform prior $\pi'_*$ placing equal mass $2^{-n}$ on every allocation in
`TFRandAllocation n` (`GraLiSon.tex`, lines 543–549). -/
noncomputable def tfRandUniformPrior (n : ℕ) : PMF (TFRandAllocation n) :=
  PMF.ofFintype (fun _ ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, card_tfRandAllocation, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)))

theorem tfRandUniformPrior_def (n : ℕ) :
    tfRandUniformPrior n =
      PMF.ofFintype (fun _ ↦ ((2 : ℝ≥0∞) ^ n)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, card_tfRandAllocation, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num))
          (ENNReal.pow_ne_top (by norm_num))) := by rfl

/-- Real mass of `tfRandUniformPrior n` at any allocation `γ` equals $2^{-n}$. -/
@[simp, grind =] theorem toReal_tfRandUniformPrior (n : ℕ) (γ : TFRandAllocation n) :
    (tfRandUniformPrior n γ).toReal = (2 : ℝ)⁻¹ ^ n := by
  rw [tfRandUniformPrior_def]
  change (((2 : ℝ≥0∞) ^ n)⁻¹).toReal = _
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]

/-- Binomial object-count prior $\pi'_K(k) = \binom{n}{k} / 2^n$ on `Fin (n + 1)`
(`GraLiSon.tex`, line 545). -/
noncomputable def tfBinomObjectCountPrior (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun k : Fin (n + 1) ↦ (n.choose k.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
      Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)))

theorem tfBinomObjectCountPrior_def (n : ℕ) :
    tfBinomObjectCountPrior n =
      PMF.ofFintype (fun k : Fin (n + 1) ↦ (n.choose k.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
          Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num))
          (ENNReal.pow_ne_top (by norm_num))) := by rfl

/-- Real mass of `tfBinomObjectCountPrior n` at `k : Fin (n + 1)` equals
$\binom{n}{k} / 2^n$. -/
@[simp, grind =] theorem toReal_tfBinomObjectCountPrior (n : ℕ) (k : Fin (n + 1)) :
    (tfBinomObjectCountPrior n k).toReal = (n.choose k.1 : ℝ) / (2 : ℝ) ^ n := by
  rw [tfBinomObjectCountPrior_def]
  change ((n.choose k.1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n).toReal = _
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Taking $\pi'_K(k) = \binom{n}{k} / 2^n$ with conditional uniform allocations recovers the
uniform prior $\pi'_*$ on $\Gamma'$ (`GraLiSon.tex`, line 545). -/
theorem tfCondUniformPrior_tfBinomObjectCountPrior (n : ℕ) :
    tfCondUniformPrior (tfBinomObjectCountPrior n) = tfRandUniformPrior n := by
  refine PMF.ext fun γ ↦ ?_
  rw [← ENNReal.ofReal_toReal ((tfCondUniformPrior (tfBinomObjectCountPrior n)).apply_ne_top γ),
    ← ENNReal.ofReal_toReal ((tfRandUniformPrior n).apply_ne_top γ)]
  congr 1
  have hCk : (n.choose (tfObjectCount γ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (tfObjectCount_le γ)).ne'
  rw [toReal_tfCondUniformPrior, toReal_tfBinomObjectCountPrior, toReal_tfRandUniformPrior,
    inv_pow]
  field_simp [hCk]

/-- Uniform object-count prior placing mass $1 / (n + 1)$ on each $k \in \{0, 1, \dots, n\}$. -/
noncomputable def tfUniformObjectCountPrior (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun _ ↦ ((n + 1 : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp))

theorem tfUniformObjectCountPrior_def (n : ℕ) :
    tfUniformObjectCountPrior n =
      PMF.ofFintype (fun _ ↦ ((n + 1 : ℝ≥0∞))⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        exact ENNReal.mul_inv_cancel (by positivity) (by simp)) := by rfl

/-- Real mass of `tfUniformObjectCountPrior n` at any `k : Fin (n + 1)` is $1 / (n + 1)$. -/
@[simp, grind =] theorem toReal_tfUniformObjectCountPrior (n : ℕ) (k : Fin (n + 1)) :
    (tfUniformObjectCountPrior n k).toReal = 1 / ((n : ℝ) + 1) := by
  rw [tfUniformObjectCountPrior_def]
  change (((n + 1 : ℝ≥0∞))⁻¹).toReal = _
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, one_div]

/-- Taking $\pi'_K$ uniform on $\{0, 1, \dots, n\}$ with conditional uniform allocations does NOT
produce the uniform prior $\pi'_*$ on $\Gamma'$ whenever $2 \le n$ (`GraLiSon.tex`, line 543). -/
theorem tfCondUniformPrior_tfUniformObjectCountPrior_ne {n : ℕ} (hn : 2 ≤ n) :
    tfCondUniformPrior (tfUniformObjectCountPrior n) ≠ tfRandUniformPrior n := by
  intro heq
  have h0 := congrArg (fun p : PMF (TFRandAllocation n) ↦ (p 0).toReal) heq
  simp only [toReal_tfCondUniformPrior, tfObjectCount_zero, Nat.choose_zero_right, Nat.cast_one,
    div_one, mul_one, toReal_tfUniformObjectCountPrior, toReal_tfRandUniformPrior, inv_pow,
    one_div] at h0
  clear heq
  have hlt : n + 1 < 2 ^ n := by
    clear h0
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ, mul_two]
      linarith
  have hreal : ((n : ℝ) + 1) < (2 : ℝ) ^ n := by exact_mod_cast hlt
  have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hreal
  linarith

/-- Two-stage probability measure on `TFRandAllocation n × TFSignal n` under identical testing
parameters `a, b ∈ [0, 1]` and the product-uniform prior `tfRandUniformPrior n`. -/
noncomputable abbrev tfRandUniformMeasure (n : ℕ) (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : Measure (TFRandAllocation n × TFSignal n) :=
  tfRandMeasure (Function.const (Fin n) a) (Function.const (Fin n) b) (fun _ ↦ ha) (fun _ ↦ hb)
    (tfRandUniformPrior n)

theorem tfRandUniformMeasure_def (n : ℕ) (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    tfRandUniformMeasure n a b ha hb =
      tfRandMeasure (Function.const (Fin n) a) (Function.const (Fin n) b)
        (fun _ ↦ ha) (fun _ ↦ hb) (tfRandUniformPrior n) := by rfl

/-- `tfRandUniformMeasure` is a probability measure. -/
scoped instance instIsProbabilityMeasureTfRandUniformMeasure (n : ℕ) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (tfRandUniformMeasure n a b ha hb) :=
  instIsProbabilityMeasureTfRandMeasure _ _ _ _ _

/-- Under `tfRandUniformMeasure`, each coordinate $T_i$ equals `γi` (`0` or `1`) with
probability $1/2$ (`GraLiSon.tex`, line 551). -/
@[simp] theorem tfRandUniformMeasure_real_fst_coord_eq {n : ℕ} (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (γi : Fin 2) :
    (tfRandUniformMeasure n a b ha hb).real {ω | ω.1 i = γi} = 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
  have happ : (tfRandUniformMeasure (m + 1) a b ha hb).real {ω | ω.1 i = γi} =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = γi),
        (tfRandUniformPrior (m + 1) γ).toReal :=
    tfRandMeasure_real_fst_coord_eq _ _ _ _ _ i γi
  rw [happ]
  simp_rw [toReal_tfRandUniformPrior, Finset.sum_const, nsmul_eq_mul]
  let e : {γ : TFRandAllocation (m + 1) // γ i = γi} ≃ (Fin m → Fin 2) :=
    { toFun := fun γ j ↦ γ.1 (i.succAbove j)
      invFun := fun f ↦ ⟨i.insertNth (α := fun _ ↦ Fin 2) γi f, Fin.insertNth_apply_same _ _ _⟩
      left_inv := fun ⟨γ, hγ⟩ ↦ Subtype.ext <| funext <|
        i.succAboveCases (by simp [hγ]) (fun j ↦ by simp)
      right_inv := fun f ↦ funext fun j ↦ by simp }
  let e' : (Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = γi)) ≃ (Fin m → Fin 2) :=
    (Equiv.subtypeEquivRight fun (_ : TFRandAllocation (m + 1)) ↦ Finset.mem_filter_univ _).trans e
  have hcard : (Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = γi)).card = 2 ^ m := by
    rw [← Fintype.card_coe (Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = γi)),
      Fintype.card_congr e', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp
  rw [← mul_pow]
  norm_num

/-- Under `tfRandUniformMeasure`, the occupancy indicators $T_1, \dots, T_n$ are mutually
independent (`GraLiSon.tex`, line 549). -/
theorem iIndepFun_fst_coord_tfRandUniformMeasure {n : ℕ} (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    iIndepFun (fun i (ω : TFRandAllocation n × TFSignal n) ↦ ω.1 i)
      (tfRandUniformMeasure n a b ha hb) := by
  let μ := tfRandUniformMeasure n a b ha hb
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_of_countable _).aemeasurable)]
  refine Measure.ext fun E _ ↦ ?_
  have hfin : ∀ ν : Measure (TFRandAllocation n),
      ν E = ∑ γ : TFRandAllocation n, E.indicator (fun γ ↦ ν {γ}) γ := fun ν ↦ by
    classical
    rw [show E = ⋃ γ ∈ Finset.univ.filter (· ∈ E), ({γ} : Set (TFRandAllocation n)) by ext; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun γ _ ↦ measurableSet_singleton γ), Finset.sum_filter]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      by_cases hγ : γ ∈ E <;> simp [hγ]
  rw [hfin, hfin]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : γ ∈ E
  · simp only [Set.indicator_of_mem hγ]
    have hfst : μ.real {ω | ω.1 = γ} = (2 : ℝ)⁻¹ ^ n :=
      (tfRandMeasure_real_fst_eq _ _ _ _ _ γ).trans (toReal_tfRandUniformPrior n γ)
    have hlhs : (μ.map (fun ω : TFRandAllocation n × TFSignal n ↦ ω.1)) {γ} =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton γ),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        show (Prod.fst : TFRandAllocation n × TFSignal n → TFRandAllocation n) ⁻¹' {γ} =
          {ω | ω.1 = γ} by rfl, hfst]
    rw [hlhs, show ({γ} : Set (TFRandAllocation n)) = Set.univ.pi (fun i ↦ {γ i}) by
        ext; simp [funext_iff],
      Measure.pi_pi]
    have hrhs_i : ∀ i : Fin n,
        (μ.map (fun ω : TFRandAllocation n × TFSignal n ↦ ω.1 i)) {γ i} =
          ENNReal.ofReal (2 : ℝ)⁻¹ := fun i ↦ by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (γ i)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        show (fun ω : TFRandAllocation n × TFSignal n ↦ ω.1 i) ⁻¹' {γ i} =
          {ω | ω.1 i = γ i} by rfl,
        tfRandUniformMeasure_real_fst_coord_eq a b ha hb i (γ i), one_div]
    rw [Finset.prod_congr rfl fun i _ ↦ hrhs_i i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  · exact (Set.indicator_of_notMem hγ _).trans (Set.indicator_of_notMem hγ _).symm

/-- Single-site marginal signal probability $P(S_i = s_i)$ under the uniform prior $\pi'_*$,
equal to $(b + 1 - a) / 2$ when $s_i = 0$ and $(1 - b + a) / 2$ when $s_i = 1$
(`GraLiSon.tex`, lines 555–557). -/
noncomputable def tfUniformSiteMarginal (a b : ℝ) (si : Fin 2) : ℝ :=
  if si = 0 then (b + 1 - a) / 2 else (1 - b + a) / 2

theorem tfUniformSiteMarginal_def (a b : ℝ) (si : Fin 2) :
    tfUniformSiteMarginal a b si = if si = 0 then (b + 1 - a) / 2 else (1 - b + a) / 2 := by rfl

@[simp, grind =] theorem tfUniformSiteMarginal_zero (a b : ℝ) :
    tfUniformSiteMarginal a b 0 = (b + 1 - a) / 2 := by simp [tfUniformSiteMarginal_def]

@[simp, grind =] theorem tfUniformSiteMarginal_one (a b : ℝ) :
    tfUniformSiteMarginal a b 1 = (1 - b + a) / 2 := by simp [tfUniformSiteMarginal_def]

/-- Total-probability expansion $P(S_i = s_i) = \frac{1}{2} P(S_i = s_i \mid T_i = 0) +
\frac{1}{2} P(S_i = s_i \mid T_i = 1)$ (`GraLiSon.tex`, line 555). -/
theorem tfUniformSiteMarginal_eq_half_add (a b : ℝ) (i : Fin 1) (si : Fin 2) :
    tfUniformSiteMarginal a b si =
      (1 / 2) * tfSiteProb (Function.const (Fin 1) a) (Function.const (Fin 1) b) i 0 si +
        (1 / 2) * tfSiteProb (Function.const (Fin 1) a) (Function.const (Fin 1) b) i 1 si := by
  fin_cases si <;> simp <;> ring

/-- Product factorization $p(s \mid \pi'_*) = \prod_{j=1}^n P(S_j = s_j)$ of the marginal signal
distribution under $\pi'_*$ (`GraLiSon.tex`, line 571). -/
theorem tfRandMarginalProb_tfRandUniformPrior (n : ℕ) (a b : ℝ) (s : TFSignal n) :
    tfRandMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfRandUniformPrior n) s =
      ∏ j : Fin n, tfUniformSiteMarginal a b (s j) := by
  rw [tfRandMarginalProb_def]
  have hterm : ∀ γ : TFRandAllocation n,
      tfRandJointProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfRandUniformPrior n) γ s =
      ∏ j : Fin n, (2 : ℝ)⁻¹ *
        tfSiteProb (Function.const (Fin n) a) (Function.const (Fin n) b) j (γ j) (s j) := fun γ ↦ by
    rw [tfRandJointProb_def, toReal_tfRandUniformPrior, tfCondSignalProb_def,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j (y : Fin 2) ↦
    (2 : ℝ)⁻¹ * tfSiteProb (Function.const (Fin n) a) (Function.const (Fin n) b) j y (s j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  rcases fin_two_eq_zero_or_one (s j) with hs | hs <;> simp [hs] <;> ring

/-- Under `tfRandUniformMeasure`, each signal coordinate $S_i$ has marginal probability
`tfUniformSiteMarginal a b si` (`(b + 1 - a) / 2` at `0` and `(1 - b + a) / 2` at `1`). -/
@[simp] theorem tfRandUniformMeasure_real_snd_coord_eq {n : ℕ} (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (si : Fin 2) :
    (tfRandUniformMeasure n a b ha hb).real {ω | ω.2 i = si} = tfUniformSiteMarginal a b si := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
  have happ : (tfRandUniformMeasure (m + 1) a b ha hb).real {ω | ω.2 i = si} =
      ∑ s ∈ Finset.univ.filter (fun s : TFSignal (m + 1) ↦ s i = si),
        tfRandMarginalProb (Function.const (Fin (m + 1)) a)
          (Function.const (Fin (m + 1)) b) (tfRandUniformPrior (m + 1)) s :=
    tfRandMeasure_real_snd_coord_eq _ _ _ _ _ i si
  rw [happ]
  simp_rw [tfRandMarginalProb_tfRandUniformPrior]
  let e : {s : TFSignal (m + 1) // s i = si} ≃ (Fin m → Fin 2) :=
    { toFun := fun s j ↦ s.1 (i.succAbove j)
      invFun := fun f ↦ ⟨i.insertNth (α := fun _ ↦ Fin 2) si f, Fin.insertNth_apply_same _ _ _⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| funext <|
        i.succAboveCases (by simp [hs]) (fun j ↦ by simp)
      right_inv := fun f ↦ funext fun j ↦ by simp }
  let e' : (Finset.univ.filter (fun s : TFSignal (m + 1) ↦ s i = si)) ≃ (Fin m → Fin 2) :=
    (Equiv.subtypeEquivRight fun (_ : TFSignal (m + 1)) ↦ Finset.mem_filter_univ _).trans e
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s : TFSignal (m + 1) ↦ s i = si)),
    Fintype.sum_equiv e' _
    (fun f ↦ tfUniformSiteMarginal a b si * ∏ j : Fin m, tfUniformSiteMarginal a b (f j))
    (fun s ↦ by
      have hsi : s.1 i = si := (Finset.mem_filter.mp s.2).2
      rw [Fin.prod_univ_succAbove (fun j ↦ tfUniformSiteMarginal a b (s.1 j)) i, hsi]
      rfl)]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin m) (y : Fin 2) ↦
    tfUniformSiteMarginal a b y)]
  simp only [Fin.sum_univ_two, tfUniformSiteMarginal_zero, tfUniformSiteMarginal_one]
  ring_nf
  simp

/-- Under `tfRandUniformMeasure`, the signal coordinates $S_1, \dots, S_n$ are mutually
independent (`GraLiSon.tex`, line 553). -/
theorem iIndepFun_snd_coord_tfRandUniformMeasure {n : ℕ} (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    iIndepFun (fun i (ω : TFRandAllocation n × TFSignal n) ↦ ω.2 i)
      (tfRandUniformMeasure n a b ha hb) := by
  let μ := tfRandUniformMeasure n a b ha hb
  have hnonneg : ∀ si : Fin 2, 0 ≤ tfUniformSiteMarginal a b si := fun si ↦ by
    rcases ha with ⟨_, _⟩; rcases hb with ⟨_, _⟩; fin_cases si <;> simp <;> linarith
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_of_countable _).aemeasurable)]
  refine Measure.ext fun E _ ↦ ?_
  have hfin : ∀ ν : Measure (TFSignal n),
      ν E = ∑ s : TFSignal n, E.indicator (fun s ↦ ν {s}) s := fun ν ↦ by
    classical
    rw [show E = ⋃ s ∈ Finset.univ.filter (· ∈ E), ({s} : Set (TFSignal n)) by ext; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun s _ ↦ measurableSet_singleton s), Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by
      by_cases hs : s ∈ E <;> simp [hs]
  rw [hfin, hfin]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ E
  · simp only [Set.indicator_of_mem hs]
    have hsnd : μ.real {ω | ω.2 = s} = ∏ j : Fin n, tfUniformSiteMarginal a b (s j) :=
      (tfRandMeasure_real_snd_eq _ _ _ _ _ s).trans (tfRandMarginalProb_tfRandUniformPrior n a b s)
    have hlhs : (μ.map (fun ω : TFRandAllocation n × TFSignal n ↦ ω.2)) {s} =
        ENNReal.ofReal (∏ j : Fin n, tfUniformSiteMarginal a b (s j)) := by
      rw [Measure.map_apply measurable_snd (measurableSet_singleton s),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        show (Prod.snd : TFRandAllocation n × TFSignal n → TFSignal n) ⁻¹' {s} =
          {ω | ω.2 = s} by rfl, hsnd]
    rw [hlhs, show ({s} : Set (TFSignal n)) = Set.univ.pi (fun i ↦ {s i}) by
        ext; simp [funext_iff],
      Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hnonneg (s j))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (s i)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
      show (fun ω : TFRandAllocation n × TFSignal n ↦ ω.2 i) ⁻¹' {s i} =
        {ω | ω.2 i = s i} by rfl,
      tfRandUniformMeasure_real_snd_coord_eq a b ha hb i (s i)]
  · exact (Set.indicator_of_notMem hs _).trans (Set.indicator_of_notMem hs _).symm

/-- Single-site Bayes formula for $\alpha_i(s) = P(T_i = 0 \mid S_i = s_i)$ under $\pi'_*$
(`GraLiSon.tex`, lines 559–560) whenever the marginal probability at `s` is nonzero. -/
theorem tfRandEmptyBoxProb_tfRandUniformPrior_eq_div {n : ℕ} (a b : ℝ) (i : Fin n)
    (s : TFSignal n) (hmarg : (∏ j : Fin n, tfUniformSiteMarginal a b (s j)) ≠ 0) :
    tfRandEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfRandUniformPrior n) i s =
      ((1 / 2) * tfSiteProb (Function.const (Fin n) a) (Function.const (Fin n) b) i 0 (s i)) /
        tfUniformSiteMarginal a b (s i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
  rw [Fin.prod_univ_succAbove _ i, mul_ne_zero_iff] at hmarg
  rw [tfRandEmptyBoxProb_eq_div, ← tfRandMarginalProb_eq_sum_mul,
    tfRandMarginalProb_tfRandUniformPrior, Fin.prod_univ_succAbove _ i]
  let e : {γ : TFRandAllocation (m + 1) // γ i = 0} ≃ (Fin m → Fin 2) :=
    { toFun := fun γ j ↦ γ.1 (i.succAbove j)
      invFun := fun f ↦ ⟨i.insertNth (α := fun _ ↦ Fin 2) 0 f, Fin.insertNth_apply_same _ _ _⟩
      left_inv := fun ⟨γ, hγ⟩ ↦ Subtype.ext <| funext <|
        i.succAboveCases (by simp [hγ]) (fun j ↦ by simp)
      right_inv := fun f ↦ funext fun j ↦ by simp }
  let e' : (Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = 0)) ≃ (Fin m → Fin 2) :=
    (Equiv.subtypeEquivRight fun (_ : TFRandAllocation (m + 1)) ↦ Finset.mem_filter_univ _).trans e
  have hnum : (∑ γ ∈ Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = 0),
      (tfRandUniformPrior (m + 1) γ).toReal *
        tfCondSignalProb (Function.const (Fin (m + 1)) a)
          (Function.const (Fin (m + 1)) b) γ s) =
      ((1 / 2) * tfSiteProb (Function.const (Fin (m + 1)) a)
        (Function.const (Fin (m + 1)) b) i 0 (s i)) *
        ∏ j : Fin m, tfUniformSiteMarginal a b (s (i.succAbove j)) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun γ : TFRandAllocation (m + 1) ↦ γ i = 0)),
      Fintype.sum_equiv e' _
      (fun f ↦ ((1 / 2) * tfSiteProb (Function.const (Fin (m + 1)) a)
        (Function.const (Fin (m + 1)) b) i 0 (s i)) *
        ∏ j : Fin m, (2 : ℝ)⁻¹ * tfSiteProb (Function.const (Fin (m + 1)) a)
          (Function.const (Fin (m + 1)) b) (i.succAbove j) (f j) (s (i.succAbove j)))
      (fun γ ↦ by
        have hγi : γ.1 i = 0 := (Finset.mem_filter.mp γ.2).2
        rw [toReal_tfRandUniformPrior, tfCondSignalProb_def,
          Fin.prod_univ_succAbove
            (fun j ↦ tfSiteProb (Function.const (Fin (m + 1)) a)
              (Function.const (Fin (m + 1)) b) j (γ.1 j) (s j)) i,
          hγi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_succ]
        simp only [e', e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Equiv.coe_fn_mk]
        ring)]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin m) (y : Fin 2) ↦
      (2 : ℝ)⁻¹ * tfSiteProb (Function.const (Fin (m + 1)) a)
        (Function.const (Fin (m + 1)) b) (i.succAbove j) y (s (i.succAbove j)))]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    rcases fin_two_eq_zero_or_one (s (i.succAbove j)) with hs | hs <;> simp [hs] <;> ring
  rw [hnum, mul_div_mul_right _ _ hmarg.2]

/-- Under $\pi'_*$ and identical testing, when $s_i = 0$, $b + 1 - a \ne 0$, and $1 - b + a \ne 0$,
$\alpha_i(s) = \frac{b}{b + 1 - a}$ (`GraLiSon.tex`, line 563). -/
theorem tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_zero {n : ℕ} {a b : ℝ}
    (hb0 : b + 1 - a ≠ 0) (hb1 : 1 - b + a ≠ 0) {i : Fin n} {s : TFSignal n} (hs : s i = 0) :
    tfRandEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfRandUniformPrior n) i s =
      b / (b + 1 - a) := by
  have hmarg : (∏ j : Fin n, tfUniformSiteMarginal a b (s j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rcases fin_two_eq_zero_or_one (s j) with hj | hj <;> simp [hj, hb0, hb1]
  rw [tfRandEmptyBoxProb_tfRandUniformPrior_eq_div a b i s hmarg, hs, tfSiteProb_zero_zero,
    Function.const_apply, tfUniformSiteMarginal_zero]
  field_simp [hb0]

/-- Under $\pi'_*$ and identical testing, when $s_i = 1$, $b + 1 - a \ne 0$, and $1 - b + a \ne 0$,
$\alpha_i(s) = \frac{1 - b}{1 - b + a}$ (`GraLiSon.tex`, line 567). -/
theorem tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_one {n : ℕ} {a b : ℝ}
    (hb0 : b + 1 - a ≠ 0) (hb1 : 1 - b + a ≠ 0) {i : Fin n} {s : TFSignal n} (hs : s i = 1) :
    tfRandEmptyBoxProb (Function.const (Fin n) a) (Function.const (Fin n) b)
        (tfRandUniformPrior n) i s =
      (1 - b) / (1 - b + a) := by
  have hmarg : (∏ j : Fin n, tfUniformSiteMarginal a b (s j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rcases fin_two_eq_zero_or_one (s j) with hj | hj <;> simp [hj, hb0, hb1]
  rw [tfRandEmptyBoxProb_tfRandUniformPrior_eq_div a b i s hmarg, hs, tfSiteProb_zero_one,
    Function.const_apply, tfUniformSiteMarginal_one]
  field_simp [hb1]

/-- Optimal expected reward formula under the product-uniform prior $\pi'_*$:
$R_{\mathrm{opt}}(\pi'_*) = \sum_{s \in \Sigma} \sum_{i \in \mathcal{I}_s} R_i(s, \pi'_*)
\prod_{j=1}^n P(S_j = s_j)$ (`GraLiSon.tex`, line 571). -/
theorem tfRandOptimalReward_eq_sum_tfRandUniformPrior {n m : ℕ} (a b : ℝ) (c d : Fin n → ℝ)
    {I : TFSignal n → Finset (Fin n)}
    (hI : IsRandAlgorithmOneStrategy (Function.const (Fin n) a) (Function.const (Fin n) b)
      c d (tfRandUniformPrior n) m I) :
    tfRandOptimalReward (Function.const (Fin n) a) (Function.const (Fin n) b)
        c d (tfRandUniformPrior n) m =
      ∑ s : TFSignal n, ∑ i ∈ I s,
        tfRandSiteReward (Function.const (Fin n) a) (Function.const (Fin n) b)
          c d (tfRandUniformPrior n) i s *
        ∏ j : Fin n, tfUniformSiteMarginal a b (s j) := by
  rw [tfRandOptimalReward_eq_sum_of_isRandAlgorithmOneStrategy hI]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tfRandMarginalProb_tfRandUniformPrior, Finset.sum_mul]

/-- Compiling counterexample to the literal prior-expectation form of `GraLiSon.tex` line 514:
for $n = 2$, $a = b = 3/4 \in [1/2, 1)$, $\pi' = \pi'_*$, and $s = (0, 0)$, the sum of posterior
empty-box probabilities is $3/2$, whereas $n - \mathrm{E}[K \mid \pi'_*] = 1$. -/
theorem sum_tfRandEmptyBoxProb_line514_counterexample :
    (∑ i : Fin 2, tfRandEmptyBoxProb (Function.const (Fin 2) (3 / 4 : ℝ))
        (Function.const (Fin 2) (3 / 4 : ℝ)) (tfRandUniformPrior 2) i 0) = 3 / 2 ∧
      (2 : ℝ) - tfExpectedObjectCount (tfRandUniformPrior 2) = 1 ∧
      (∑ i : Fin 2, tfRandEmptyBoxProb (Function.const (Fin 2) (3 / 4 : ℝ))
        (Function.const (Fin 2) (3 / 4 : ℝ)) (tfRandUniformPrior 2) i 0) ≠
        (2 : ℝ) - tfExpectedObjectCount (tfRandUniformPrior 2) := by
  have hsum : (∑ i : Fin 2, tfRandEmptyBoxProb (Function.const (Fin 2) (3 / 4 : ℝ))
      (Function.const (Fin 2) (3 / 4 : ℝ)) (tfRandUniformPrior 2) i 0) = 3 / 2 := by
    rw [Fin.sum_univ_two,
      tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_zero (by norm_num) (by norm_num)
        (s := 0) (i := 0) rfl,
      tfRandEmptyBoxProb_tfRandUniformPrior_of_eq_zero (by norm_num) (by norm_num)
        (s := 0) (i := 1) rfl]
    norm_num
  have hexp : (2 : ℝ) - tfExpectedObjectCount (tfRandUniformPrior 2) = 1 := by
    rw [← tfCondUniformPrior_tfBinomObjectCountPrior 2, tfCondUniformPrior_def,
      tfExpectedObjectCount_tfTwoStepPrior, Fin.sum_univ_three]
    simp only [toReal_tfBinomObjectCountPrior, Fin.val_zero, CharP.cast_eq_zero,
      Nat.choose_zero_right, Nat.cast_one, Fin.val_one, Nat.choose_one_right, Nat.cast_ofNat,
      Fin.val_two, Nat.choose_self]
    norm_num
  exact ⟨hsum, hexp, by linarith⟩

end Papers.arxiv_2608_29390
