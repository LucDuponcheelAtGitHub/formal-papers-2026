module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2601_08610.BicliqueDecomp
public import Papers.arxiv_2601_08610.DyadicTest

/-!
# Conditional Invariant Permutation Testing under Missing Data

This module formalizes the general permutation-group invariant permutation test on $\mathbb{R}^N$,
conditional missingness independence, concatenated sub-array cyclic block permutations on disjoint
families of fully observed blocks, unconditional finite-sample validity and confidence coverage
under missing data, and a Rademacher random-effects witness on the $4 \times 4$ benchmark from Guo,
Toulis, and Wang (2026), *Finite-sample Valid Permutation Inference under Multi-way Clustering*
(`arXiv:2601.08610v2`).

## Main declarations

* `permVec`, `permMatrix`, `permMat`, `linearOutcomeVec`, `iptPValue_valid_of_indexPerm_perm`,
  `iptConfidenceRegion_coverage_of_indexPerm_perm`, `iptPValue_valid_of_cyclicPerm`,
  `iptConfidenceRegion_coverage_of_cyclicPerm`, `iptPValue_valid_of_permGroup`,
  `iptConfidenceRegion_coverage_of_permGroup`: General index-permuted vectors/matrices and
  finite-sample validity and $(1 - \alpha)$ coverage on $\mathbb{R}^N$.
* `IsMissingIndependent`, `IsMissingIndependent.map_cond_eq`,
  `IsDoublyExchangeable.cond_of_isMissingIndependent`,
  `IsDoublyExchangeable.cond_mask_eq_of_isMissingIndependent`, `isMissingIndependent_of_prod`:
  Missingness independence and preservation of double exchangeability given realized masks.
* `concatSubarrayPerm`, `subarrayAlgPerm`, `ciptRowPerm`, `ciptColPerm`,
  `ciptPerm_maps_block_to_observed`, `blockFamilyIdxEquiv`, `blockStackVec`, `blockStackMatrix`,
  `ciptBlockPerm`, `ciptPValue_valid`, `ciptPValue_cond_valid`, `ciptConfidenceRegion_coverage`,
  `ciptConfidenceRegion_cond_coverage`, `nonvacuity_cipt_fig1Blocks`: Sub-array block permutations,
  missing-data validity without block-size restrictions, and the $4 \times 4$ Rademacher witness.

## Source correspondence

* Section 2 and Appendix F (Proposition 2, line 1256): Section 1 below.
* Appendix A, Assumption 5: Section 2 below.
* Appendix A, Procedure 2, Theorem 4, Figure 4, and Appendix H: Section 3 below.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Finset Matrix ProbabilityTheory

/-! ### 1. General Permutation Group Invariant Permutation Testing on `Fin N` -/

/-- General index-permuted vector $\mathbf{v}_g$ of length $N$: $(\mathbf{v}_g)_r = v_{g(r)}$. -/
def permVec {N : ℕ} (g : Equiv.Perm (Fin N)) (v : Fin N → ℝ) : Fin N → ℝ := fun r ↦ v (g r)
theorem permVec_def {N : ℕ} (g : Equiv.Perm (Fin N)) (v : Fin N → ℝ) :
    permVec g v = fun r ↦ v (g r) := by rfl
@[simp, grind =] theorem permVec_apply {N : ℕ} (g : Equiv.Perm (Fin N)) (v : Fin N → ℝ)
    (r : Fin N) : permVec g v r = v (g r) := by rfl
@[simp, grind =] theorem permVec_one {N : ℕ} (v : Fin N → ℝ) :
    permVec (1 : Equiv.Perm (Fin N)) v = v := by ext r; simp
/-- Composition identity `permVec (g₁.trans g₂) v = permVec g₁ (permVec g₂ v)`. -/
theorem permVec_trans {N : ℕ} (g₁ g₂ : Equiv.Perm (Fin N)) (v : Fin N → ℝ) :
    permVec (g₁.trans g₂) v = permVec g₁ (permVec g₂ v) := by ext r; simp
/-- Measurability of `permVec g` on $\mathbb{R}^N$. -/
theorem measurable_permVec {N : ℕ} (g : Equiv.Perm (Fin N)) : Measurable (permVec g) :=
  Measurable.of_eval fun r ↦ measurable_pi_apply (g r)

/-- Row-permuted design matrix $\mathbf{X}_g$ ($N \times p$): $(X_g)_{r,l} = X_{g(r),l}$. -/
def permMatrix {N p : ℕ} (g : Equiv.Perm (Fin N)) (X : Matrix (Fin N) (Fin p) ℝ) :
    Matrix (Fin N) (Fin p) ℝ := X.submatrix g id
theorem permMatrix_def {N p : ℕ} (g : Equiv.Perm (Fin N)) (X : Matrix (Fin N) (Fin p) ℝ) :
    permMatrix g X = X.submatrix g id := by rfl
@[simp, grind =] theorem permMatrix_apply {N p : ℕ} (g : Equiv.Perm (Fin N))
    (X : Matrix (Fin N) (Fin p) ℝ) (r : Fin N) (l : Fin p) : permMatrix g X r l = X (g r) l := by
  rfl
@[simp, grind =] theorem permMatrix_one {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) :
    permMatrix (1 : Equiv.Perm (Fin N)) X = X := by ext r l; simp

/-- The $N \times N$ permutation matrix $P_g$ associated with $g \in S_N$. -/
def permMat {N : ℕ} (g : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s ↦ if s = g r then 1 else 0
theorem permMat_def {N : ℕ} (g : Equiv.Perm (Fin N)) :
    permMat g = Matrix.of fun r s ↦ if s = g r then 1 else 0 := by rfl
@[simp, grind =] theorem permMat_apply {N : ℕ} (g : Equiv.Perm (Fin N)) (r s : Fin N) :
    permMat g r s = if s = g r then 1 else 0 := by rfl
@[simp, grind =] theorem permMat_mulVec {N : ℕ} (g : Equiv.Perm (Fin N)) (v : Fin N → ℝ) :
    (permMat g).mulVec v = permVec g v := by ext r; simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem permMat_mul {N p : ℕ} (g : Equiv.Perm (Fin N))
    (X : Matrix (Fin N) (Fin p) ℝ) : permMat g * X = permMatrix g X := by
  ext r l; simp [Matrix.mul_apply]

/-- Stacked linear regression outcome vector $\mathbf{y} = \mathbf{X}\gamma + \mathbf{D}\beta +
\boldsymbol{\varepsilon}$ of dimension $N$. -/
def linearOutcomeVec {N p d : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin N → ℝ) : Fin N → ℝ := X.mulVec γ + D.mulVec β + ε
theorem linearOutcomeVec_def {N p d : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin N → ℝ) :
    linearOutcomeVec X D γ β ε = X.mulVec γ + D.mulVec β + ε := by rfl
@[simp, grind =] theorem linearOutcomeVec_apply {N p d : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin N → ℝ) (r : Fin N) :
    linearOutcomeVec X D γ β ε r = X.mulVec γ r + D.mulVec β r + ε r := by rfl
@[simp, grind =] theorem linearOutcomeVec_zero_beta {N p d : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    linearOutcomeVec X D γ 0 ε = X.mulVec γ + ε := by simp [linearOutcomeVec_def]
@[simp, grind =] theorem linearOutcomeVec_sub_mulVec {N p d : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin N → ℝ) :
    linearOutcomeVec X D γ β ε - D.mulVec β = X.mulVec γ + ε := by
  ext r; simp only [Pi.sub_apply, linearOutcomeVec_apply, Pi.add_apply]; ring

/-- Rewriting `infeasibleMinorizedPValue` over `Fin K` as the normalized rank fraction over
`Fin (K + 1)` for `g : Fin (K + 1) → Equiv.Perm (Fin N)` with `g 0 = 1`. -/
theorem infeasibleMinorizedPValue_eq_fullGroupRank_of_perm {N d r K : ℕ} [NeZero K]
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1) (ε : Fin N → ℝ) :
    infeasibleMinorizedPValue D V (fun k : Fin K ↦ permMat (g k.succ)) ε =
      ((Finset.univ.filter fun k : Fin (K + 1) ↦
        minorizedStat D V ε ≤ minorizedStat D V (fun i ↦ ε (g k i))).card : ℝ) /
        ((K + 1 : ℕ) : ℝ) := by
  rw [infeasibleMinorizedPValue_def]
  congr 1; simp only [Finset.card_filter, Nat.cast_sum]; rw [Fin.sum_univ_succ]; congr 1
  · have h0 : (fun i ↦ ε (g 0 i)) = ε := by ext i; simp [hg0]
    simp [h0]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [permMat_mulVec, permVec_def]

private lemma measurable_iptPValue_permMat {Ω : Type*} [MeasurableSpace Ω]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    (g : Fin (K + 1) → Equiv.Perm (Fin N)) (V : Fin K → Matrix (Fin N) (Fin r) ℝ) :
    Measurable (fun ω : Ω ↦ iptPValue D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ 0 (ε ω))) := by
  let P : Fin K → Matrix (Fin N) (Fin N) ℝ := fun k ↦ permMat (g k.succ)
  have hy0_meas : Measurable (fun ω : Ω ↦ linearOutcomeVec X D γ 0 (ε ω)) := by
    simp only [linearOutcomeVec_zero_beta]; exact measurable_const.add hε_meas
  have hcard : (fun ω : Ω ↦ iptPValue D V P (linearOutcomeVec X D γ 0 (ε ω))) =
      fun ω ↦ (1 + ∑ k : Fin K, if minorizedStat D V (linearOutcomeVec X D γ 0 (ε ω)) ≤
          partiallingStat D (V k) ((P k).mulVec (linearOutcomeVec X D γ 0 (ε ω)))
        then (1 : ℝ) else 0) / ((K + 1 : ℕ) : ℝ) := by
    ext ω; rw [iptPValue_def]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  change Measurable (fun ω : Ω ↦ iptPValue D V P (linearOutcomeVec X D γ 0 (ε ω)))
  rw [hcard]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).div_const _
  have hPk_meas : Measurable (fun v : Fin N → ℝ ↦ (P k).mulVec v) := by
    simp only [P, permMat_mulVec]; exact measurable_permVec _
  exact Measurable.ite (measurableSet_le ((measurable_minorizedStat D V).comp hy0_meas)
      (((measurable_partiallingStat D (V k)).comp hPk_meas).comp hy0_meas))
    measurable_const measurable_const

/-- Finite-sample validity of the invariant permutation test on $\mathbb{R}^N$ for any indexed
permutation family `g : Fin (K + 1) → Equiv.Perm (Fin N)` with `g 0 = 1` admitting index-level
translation equivalences `τ` satisfying `g (τ r s) i = g r (g s i)`, without injectivity of `g`. -/
theorem iptPValue_valid_of_indexPerm_perm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1)
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), ∀ i : Fin N, g (τ r s) i = g r (g s i))
    (hε_inv : ∀ k : Fin (K + 1), Measure.map (fun ω ↦ permVec (g k) (ε ω)) μ = Measure.map ε μ)
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (permMatrix (g k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α := by
  have hV' : ∀ k : Fin K, IsPartiallingOutMatrix X (permMat (g k.succ) * X) (V k) :=
    fun k ↦ by simpa [permMat_mul] using hV k
  have hsub :
      {ω | iptPValue D V (fun k ↦ permMat (g k.succ)) (linearOutcomeVec X D γ 0 (ε ω)) ≤ α} ⊆
      {ω | ((Finset.univ.filter fun k : Fin (K + 1) ↦
        minorizedStat D V (ε ω) ≤ minorizedStat D V (fun i ↦ ε ω (g k i))).card : ℝ) /
        ((K + 1 : ℕ) : ℝ) ≤ α} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, linearOutcomeVec_zero_beta] at hω ⊢
    rw [← infeasibleMinorizedPValue_eq_fullGroupRank_of_perm D V hg0 (ε ω)]
    exact (infeasibleMinorizedPValue_le_iptPValue hV' D γ (ε ω)).trans hω
  have hε_inv' : ∀ k : Fin (K + 1),
      Measure.map (fun ω i ↦ ε ω (g k i)) μ = Measure.map ε μ := fun k ↦ by
    simpa [permVec_def] using hε_inv k
  exact (measureReal_mono hsub).trans
    (measureReal_indexGroupPValue_le μ h_mul (measurable_minorizedStat D V) hε_meas hε_inv' hα.1)

/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` on $\mathbb{R}^N$ for any indexed
permutation family `g` with `g 0 = 1` admitting index-level translation equivalences `τ`. -/
theorem iptConfidenceRegion_coverage_of_indexPerm_perm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1)
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), ∀ i : Fin N, g (τ r s) i = g r (g s i))
    (hε_inv : ∀ k : Fin (K + 1), Measure.map (fun ω ↦ permVec (g k) (ε ω)) μ = Measure.map ε μ)
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (permMatrix (g k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ β (ε ω)) α} := by
  let P : Fin K → Matrix (Fin N) (Fin N) ℝ := fun k ↦ permMat (g k.succ)
  let A : Set Ω := {ω | iptPValue D V P (linearOutcomeVec X D γ 0 (ε ω)) ≤ α}
  have hA_meas : MeasurableSet A :=
    (measurable_iptPValue_permMat X D γ hε_meas g V) measurableSet_Iic
  have hcompl : {ω | β ∈ iptConfidenceRegion D V P (linearOutcomeVec X D γ β (ε ω)) α} = Aᶜ := by
    ext ω; simp [A, mem_iptConfidenceRegion_iff, iptPValueAt_def, not_le]
  rw [hcompl, probReal_compl_eq_one_sub hA_meas]
  linarith [iptPValue_valid_of_indexPerm_perm μ X D γ hε_meas hg0 h_mul hε_inv hV hα]

/-- Finite-sample validity of the invariant permutation test on $\mathbb{R}^N$ for any cyclic
permutation family `g` with `g 0 = 1` and `g (cyclicIndexShiftPerm K r s) = (g s).trans (g r)`. -/
theorem iptPValue_valid_of_cyclicPerm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1)
    (hg_cyc : ∀ r s : Fin (K + 1), g (cyclicIndexShiftPerm K r s) = (g s).trans (g r))
    (hε_inv : ∀ k : Fin (K + 1), Measure.map (fun ω ↦ permVec (g k) (ε ω)) μ = Measure.map ε μ)
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (permMatrix (g k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α :=
  iptPValue_valid_of_indexPerm_perm μ X D γ hε_meas hg0
    (τ := cyclicIndexShiftPerm K) (fun r s i ↦ by rw [hg_cyc r s]; rfl) hε_inv hV hα

/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` on $\mathbb{R}^N$ for any cyclic
permutation family `g` with `g 0 = 1` and `g (cyclicIndexShiftPerm K r s) = (g s).trans (g r)`. -/
theorem iptConfidenceRegion_coverage_of_cyclicPerm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1)
    (hg_cyc : ∀ r s : Fin (K + 1), g (cyclicIndexShiftPerm K r s) = (g s).trans (g r))
    (hε_inv : ∀ k : Fin (K + 1), Measure.map (fun ω ↦ permVec (g k) (ε ω)) μ = Measure.map ε μ)
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (permMatrix (g k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ β (ε ω)) α} :=
  iptConfidenceRegion_coverage_of_indexPerm_perm μ X D γ β hε_meas hg0
    (τ := cyclicIndexShiftPerm K) (fun r s i ↦ by rw [hg_cyc r s]; rfl) hε_inv hV hα

/-- Finite-sample validity of the invariant permutation test on $\mathbb{R}^N$ for an injective
composition-closed permutation group $\{g_0, \dots, g_K\} \subseteq S_N$ with $g_0 = 1$. -/
theorem iptPValue_valid_of_permGroup
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1)
    (hg_closed : ∀ s₁ s₂ : Fin (K + 1), ∃ k : Fin (K + 1), g k = (g s₂).trans (g s₁))
    (hg_inj : Function.Injective g)
    (hε_inv : ∀ k : Fin (K + 1), Measure.map (fun ω ↦ permVec (g k) (ε ω)) μ = Measure.map ε μ)
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (permMatrix (g k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ α := by
  have hg_closed' : ∀ s₁ s₂ : Fin (K + 1), ∃ k : Fin (K + 1), ∀ i : Fin N, g k i = g s₁ (g s₂ i) :=
    fun s₁ s₂ ↦ let ⟨k, hk⟩ := hg_closed s₁ s₂; ⟨k, fun i ↦ by simp [hk]⟩
  exact iptPValue_valid_of_indexPerm_perm μ X D γ hε_meas hg0
    (groupIndexMulEquiv_spec hg_closed' hg_inj) hε_inv hV hα

/-- Finite-sample $(1 - \alpha)$ coverage of `iptConfidenceRegion` on $\mathbb{R}^N$ for an
injective composition-closed permutation group $\{g_0, \dots, g_K\} \subseteq S_N$ with
$g_0 = 1$. -/
theorem iptConfidenceRegion_coverage_of_permGroup
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N p d r K : ℕ} [NeZero K] (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    {g : Fin (K + 1) → Equiv.Perm (Fin N)} (hg0 : g 0 = 1)
    (hg_closed : ∀ s₁ s₂ : Fin (K + 1), ∃ k : Fin (K + 1), g k = (g s₂).trans (g s₁))
    (hg_inj : Function.Injective g)
    (hε_inv : ∀ k : Fin (K + 1), Measure.map (fun ω ↦ permVec (g k) (ε ω)) μ = Measure.map ε μ)
    {V : Fin K → Matrix (Fin N) (Fin r) ℝ}
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (permMatrix (g k.succ) X) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D V (fun k ↦ permMat (g k.succ))
      (linearOutcomeVec X D γ β (ε ω)) α} := by
  have hg_closed' : ∀ s₁ s₂ : Fin (K + 1), ∃ k : Fin (K + 1), ∀ i : Fin N, g k i = g s₁ (g s₂ i) :=
    fun s₁ s₂ ↦ let ⟨k, hk⟩ := hg_closed s₁ s₂; ⟨k, fun i ↦ by simp [hk]⟩
  exact iptConfidenceRegion_coverage_of_indexPerm_perm μ X D γ β hε_meas hg0
    (groupIndexMulEquiv_spec hg_closed' hg_inj) hε_inv hV hα

/-! ### 2. Missingness Independence and Conditional Double Exchangeability -/

/-- Missingness independence condition: under the covariate-conditional law $\mu$, the Boolean
missingness mask $M$ is stochastically independent of the dyadic error array $\varepsilon$. -/
def IsMissingIndependent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (M : Ω → Fin n → Fin n → Bool) (ε : Ω → Fin n → Fin n → ℝ) : Prop := IndepFun M ε μ
theorem isMissingIndependent_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (M : Ω → Fin n → Fin n → Bool) (ε : Ω → Fin n → Fin n → ℝ) :
    IsMissingIndependent μ M ε = IndepFun M ε μ := by rfl
@[simp, grind =] theorem isMissingIndependent_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (M : Ω → Fin n → Fin n → Bool) (ε : Ω → Fin n → Fin n → ℝ) :
    IsMissingIndependent μ M ε ↔ IndepFun M ε μ := by rfl

/-- Under `IsMissingIndependent μ M ε`, conditioning on any positive-measure measurable mask event
$M \in S$ preserves the distribution of $\varepsilon$. -/
theorem IsMissingIndependent.map_cond_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    {M : Ω → Fin n → Fin n → Bool} {ε : Ω → Fin n → Fin n → ℝ}
    (hIndep : IsMissingIndependent μ M ε) (hM : Measurable M) (hε : Measurable ε)
    {S : Set (Fin n → Fin n → Bool)} (hS : MeasurableSet S) (hμS : μ (M ⁻¹' S) ≠ 0) :
    Measure.map ε (μ[|M ⁻¹' S]) = Measure.map ε μ := by
  rw [isMissingIndependent_iff] at hIndep; ext T hT
  rw [Measure.map_apply hε hT, Measure.map_apply hε hT, cond_apply (hM hS),
    indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep S T hS hT, ← mul_assoc,
    ENNReal.inv_mul_cancel hμS (measure_ne_top μ (M ⁻¹' S)), one_mul]

/-- Double exchangeability of $\varepsilon$ is preserved conditional on any positive-measure
measurable mask event $M \in S$ whenever $M$ and $\varepsilon$ satisfy `IsMissingIndependent`. -/
theorem IsDoublyExchangeable.cond_of_isMissingIndependent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    {M : Ω → Fin n → Fin n → Bool} {ε : Ω → Fin n → Fin n → ℝ}
    (hEx : IsDoublyExchangeable μ ε) (hIndep : IsMissingIndependent μ M ε)
    (hM : Measurable M) (hε : Measurable ε)
    {S : Set (Fin n → Fin n → Bool)} (hS : MeasurableSet S) (hμS : μ (M ⁻¹' S) ≠ 0) :
    IsDoublyExchangeable (μ[|M ⁻¹' S]) ε := by
  rw [isDoublyExchangeable_iff] at hEx ⊢; intro π σ
  let permArr : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun y i j ↦ y (π i) (σ j)
  have hperm : Measurable permArr := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply (σ j)).comp (measurable_pi_apply (π i))
  have hmap := hIndep.map_cond_eq hM hε hS hμS
  calc Measure.map (fun ω i j ↦ ε ω (π i) (σ j)) (μ[|M ⁻¹' S])
      = Measure.map permArr (Measure.map ε (μ[|M ⁻¹' S])) := (Measure.map_map hperm hε).symm
    _ = Measure.map permArr (Measure.map ε μ) := by rw [hmap]
    _ = Measure.map (fun ω i j ↦ ε ω (π i) (σ j)) μ := Measure.map_map hperm hε
    _ = Measure.map ε μ := hEx π σ
    _ = Measure.map ε (μ[|M ⁻¹' S]) := hmap.symm

/-- Double exchangeability of $\varepsilon$ is preserved conditional on any positive-measure
realized mask event $\{M = M_0\}$ whenever $M$ and $\varepsilon$ satisfy `IsMissingIndependent`. -/
theorem IsDoublyExchangeable.cond_mask_eq_of_isMissingIndependent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    {M : Ω → Fin n → Fin n → Bool} {ε : Ω → Fin n → Fin n → ℝ}
    (hEx : IsDoublyExchangeable μ ε) (hIndep : IsMissingIndependent μ M ε)
    (hM : Measurable M) (hε : Measurable ε)
    (M₀ : Fin n → Fin n → Bool) (hμM₀ : μ {ω | M ω = M₀} ≠ 0) :
    IsDoublyExchangeable (μ[|{ω | M ω = M₀}]) ε := by
  have hpre : {ω | M ω = M₀} = M ⁻¹' {M₀} := rfl
  rw [hpre] at hμM₀ ⊢
  exact hEx.cond_of_isMissingIndependent hIndep hM hε (measurableSet_singleton M₀) hμM₀

/-- On any product probability space `(Fin n → Fin n → Bool) × Ω` with measure `μ_M.prod μ_ε`,
`Prod.fst` and `ε ∘ Prod.snd` satisfy `IsMissingIndependent`. -/
theorem isMissingIndependent_of_prod {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ_M : Measure (Fin n → Fin n → Bool)) [IsProbabilityMeasure μ_M]
    (μ_ε : Measure Ω) [IsProbabilityMeasure μ_ε] (ε : Ω → Fin n → Fin n → ℝ) :
    IsMissingIndependent (μ_M.prod μ_ε) Prod.fst (ε ∘ Prod.snd) := by
  rw [isMissingIndependent_iff, indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have hpre : Prod.fst ⁻¹' s ∩ (ε ∘ Prod.snd) ⁻¹' t = s ×ˢ (ε ⁻¹' t) := by ext ⟨m, ω⟩; simp
  have hfst : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω) := by ext ⟨m, ω⟩; simp
  have hsnd : (ε ∘ Prod.snd) ⁻¹' t =
      (Set.univ : Set (Fin n → Fin n → Bool)) ×ˢ (ε ⁻¹' t) := by ext ⟨m, ω⟩; simp
  rw [hpre, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp [measure_univ]

/-- On `μ_M.prod μ_ε`, if `ε` is doubly exchangeable under `μ_ε`, then `ε ∘ Prod.snd` is doubly
exchangeable under `μ_M.prod μ_ε`. -/
theorem isDoublyExchangeable_prod_snd {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ_M : Measure (Fin n → Fin n → Bool)) [IsProbabilityMeasure μ_M]
    (μ_ε : Measure Ω) [SigmaFinite μ_ε] {ε : Ω → Fin n → Fin n → ℝ} (hε : Measurable ε)
    (hEx : IsDoublyExchangeable μ_ε ε) : IsDoublyExchangeable (μ_M.prod μ_ε) (ε ∘ Prod.snd) := by
  rw [isDoublyExchangeable_iff] at hEx ⊢; intro π σ
  have hperm : Measurable (fun ω : Ω ↦ fun i j : Fin n ↦ ε ω (π i) (σ j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply (σ j)).comp ((measurable_pi_apply (π i)).comp hε)
  have h1 : (fun p : (Fin n → Fin n → Bool) × Ω ↦ fun i j : Fin n ↦ (ε ∘ Prod.snd) p (π i) (σ j)) =
      (fun ω i j ↦ ε ω (π i) (σ j)) ∘ Prod.snd := rfl
  have hsnd : Measure.map Prod.snd (μ_M.prod μ_ε) = μ_ε := by simp [Measure.map_snd_prod]
  rw [h1, ← Measure.map_map hperm measurable_snd, ← Measure.map_map hε measurable_snd,
    hsnd, hEx π σ]

/-! ### 3. Sub-Array Permutations, Block Concatenation, and Conditional Validity -/

private noncomputable def concatSubarrayFun {n Q : ℕ} (I : Fin Q → Finset (Fin n))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) (i : Fin n) : Fin n :=
  if h : ∃ q : Fin Q, i ∈ I q then (τ h.choose ⟨i, h.choose_spec⟩).val else i
private lemma concatSubarrayFun_of_mem {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) {q : Fin Q} {i : Fin n} (hi : i ∈ I q) :
    concatSubarrayFun I τ i = (τ q ⟨i, hi⟩).val := by
  have hex : ∃ q' : Fin Q, i ∈ I q' := ⟨q, hi⟩
  simp only [concatSubarrayFun, hex, ↓reduceDIte]
  have hq : hex.choose = q := by
    by_contra hne; exact Finset.disjoint_left.mp (hDisj hex.choose q hne) hex.choose_spec hi
  subst hq; rfl
private lemma concatSubarrayFun_of_not_mem {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) {i : Fin n} (hi : ∀ q : Fin Q, i ∉ I q) :
    concatSubarrayFun I τ i = i := by
  have hnot : ¬ ∃ q : Fin Q, i ∈ I q := fun ⟨q, hq⟩ ↦ hi q hq
  simp [concatSubarrayFun, hnot]
private lemma concatSubarrayFun_one {n Q : ℕ} (I : Fin Q → Finset (Fin n)) (i : Fin n) :
    concatSubarrayFun I (fun _ ↦ 1) i = i := by
  by_cases h : ∃ q : Fin Q, i ∈ I q <;> simp [concatSubarrayFun, h]
private lemma concatSubarrayFun_comp {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ₁ τ₂ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) (i : Fin n) :
    concatSubarrayFun I τ₂ (concatSubarrayFun I τ₁ i) =
      concatSubarrayFun I (fun q ↦ (τ₁ q).trans (τ₂ q)) i := by
  by_cases h : ∃ q : Fin Q, i ∈ I q
  · rcases h with ⟨q, hi⟩
    rw [concatSubarrayFun_of_mem hDisj τ₁ hi, concatSubarrayFun_of_mem hDisj τ₂ (τ₁ q ⟨i, hi⟩).2,
      concatSubarrayFun_of_mem hDisj (fun q ↦ (τ₁ q).trans (τ₂ q)) hi]; rfl
  · push Not at h
    rw [concatSubarrayFun_of_not_mem τ₁ h, concatSubarrayFun_of_not_mem τ₂ h,
      concatSubarrayFun_of_not_mem _ h]

/-- Concatenated sub-array permutation $(\tau_1 : \dots : \tau_Q) \in S_n$ acting as $\tau_q$ on
each block $I_q$ of a pairwise disjoint family $\{I_q\}_{q \in \mathrm{Fin}\,Q}$ and fixing all
elements outside $\bigcup_q I_q$. -/
noncomputable def concatSubarrayPerm {n Q : ℕ} (I : Fin Q → Finset (Fin n))
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) : Equiv.Perm (Fin n) where
  toFun := concatSubarrayFun I τ
  invFun := concatSubarrayFun I (fun q ↦ (τ q).symm)
  left_inv i := by
    rw [concatSubarrayFun_comp hDisj]
    have h1 : (fun q : Fin Q ↦ (τ q).trans (τ q).symm) = fun _ ↦ 1 := by ext q x; simp
    rw [h1, concatSubarrayFun_one]
  right_inv i := by
    rw [concatSubarrayFun_comp hDisj]
    have h1 : (fun q : Fin Q ↦ (τ q).symm.trans (τ q)) = fun _ ↦ 1 := by ext q x; simp
    rw [h1, concatSubarrayFun_one]
/-- On an element $i \in I_q$, `concatSubarrayPerm` evaluates via $\tau_q$. -/
theorem concatSubarrayPerm_apply_of_mem {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) {q : Fin Q} {i : Fin n} (hi : i ∈ I q) :
    concatSubarrayPerm I hDisj τ i = (τ q ⟨i, hi⟩).val := concatSubarrayFun_of_mem hDisj τ hi
/-- Outside $\bigcup_q I_q$, `concatSubarrayPerm` fixes $i$. -/
theorem concatSubarrayPerm_apply_of_not_mem {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) {i : Fin n} (hi : ∀ q : Fin Q, i ∉ I q) :
    concatSubarrayPerm I hDisj τ i = i := concatSubarrayFun_of_not_mem τ hi
/-- Membership in each block $I_q$ is invariant under `concatSubarrayPerm`. -/
theorem concatSubarrayPerm_mem_iff {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) (q : Fin Q) (i : Fin n) :
    concatSubarrayPerm I hDisj τ i ∈ I q ↔ i ∈ I q := by
  refine ⟨fun himg ↦ ?_, fun hi ↦ ?_⟩
  · by_cases hex : ∃ q' : Fin Q, i ∈ I q'
    · rcases hex with ⟨q', hq'⟩
      rw [concatSubarrayPerm_apply_of_mem hDisj τ hq'] at himg
      have hqq' : q' = q := by
        by_contra hne; exact Finset.disjoint_left.mp (hDisj q' q hne) (τ q' ⟨i, hq'⟩).2 himg
      subst hqq'; exact hq'
    · push Not at hex; rwa [concatSubarrayPerm_apply_of_not_mem hDisj τ hex] at himg
  · rw [concatSubarrayPerm_apply_of_mem hDisj τ hi]; exact (τ q ⟨i, hi⟩).2
/-- For each block $q \in \mathrm{Fin}\,Q$, `concatSubarrayPerm I hDisj τ` maps $I_q$ onto $I_q$. -/
theorem concatSubarrayPerm_image {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) (q : Fin Q) :
    (I q).image (concatSubarrayPerm I hDisj τ) = I q := by
  ext j; simp only [Finset.mem_image]
  refine ⟨fun ⟨i, hi, hji⟩ ↦ hji ▸ (concatSubarrayPerm_mem_iff hDisj τ q i).mpr hi, fun hj ↦ ?_⟩
  refine ⟨(concatSubarrayPerm I hDisj τ).symm j, ?_, Equiv.apply_symm_apply _ j⟩
  have hsymm : (concatSubarrayPerm I hDisj τ).symm =
      concatSubarrayPerm I hDisj (fun q' ↦ (τ q').symm) := rfl
  rwa [hsymm, concatSubarrayPerm_mem_iff]
@[simp, grind =] theorem concatSubarrayPerm_one {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q')) :
    concatSubarrayPerm I hDisj (fun _ ↦ 1) = 1 := Equiv.ext fun i ↦ concatSubarrayFun_one I i
/-- Blockwise composition identity for `concatSubarrayPerm`. -/
theorem concatSubarrayPerm_trans {n Q : ℕ} {I : Fin Q → Finset (Fin n)}
    (hDisj : ∀ q q' : Fin Q, q ≠ q' → Disjoint (I q) (I q'))
    (τ₁ τ₂ : ∀ q : Fin Q, Equiv.Perm ↥(I q)) :
    (concatSubarrayPerm I hDisj τ₁).trans (concatSubarrayPerm I hDisj τ₂) =
      concatSubarrayPerm I hDisj (fun q ↦ (τ₁ q).trans (τ₂ q)) :=
  Equiv.ext fun i ↦ concatSubarrayFun_comp hDisj τ₁ τ₂ i

/-- Cyclic block permutation on a finite index subset $S \subseteq \mathrm{Fin}\,n$, transported
from `Fin #S` via `S.equivFin`. -/
noncomputable def subarrayAlgPerm {n : ℕ} (S : Finset (Fin n)) (K : ℕ)
    (π₀ : Equiv.Perm (Fin #S)) (k : Fin (K + 1)) : Equiv.Perm ↥S :=
  S.equivFin.trans ((algConstructPerm K π₀ k).trans S.equivFin.symm)
theorem subarrayAlgPerm_def {n : ℕ} (S : Finset (Fin n)) (K : ℕ)
    (π₀ : Equiv.Perm (Fin #S)) (k : Fin (K + 1)) :
    subarrayAlgPerm S K π₀ k = S.equivFin.trans ((algConstructPerm K π₀ k).trans S.equivFin.symm) :=
  by rfl
@[simp, grind =] theorem subarrayAlgPerm_zero {n : ℕ} (S : Finset (Fin n)) (K : ℕ)
    (π₀ : Equiv.Perm (Fin #S)) : subarrayAlgPerm S K π₀ 0 = 1 := by
  refine Equiv.ext fun x ↦ ?_; simp [subarrayAlgPerm]
/-- Exact cyclic composition law for `subarrayAlgPerm`. -/
theorem subarrayAlgPerm_trans {n : ℕ} (S : Finset (Fin n)) (K : ℕ)
    (π₀ : Equiv.Perm (Fin #S)) (r s : Fin (K + 1)) :
    (subarrayAlgPerm S K π₀ s).trans (subarrayAlgPerm S K π₀ r) =
      subarrayAlgPerm S K π₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  refine Equiv.ext fun x ↦ ?_
  simp only [subarrayAlgPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg S.equivFin.symm (Equiv.congr_fun (algConstructPerm_trans K π₀ r s) (S.equivFin x))
/-- Compatibility of `subarrayAlgPerm S K π₀` with `cyclicIndexShiftPerm K`. -/
theorem subarrayAlgPerm_cyclicIndexShiftPerm {n : ℕ} (S : Finset (Fin n)) (K : ℕ)
    (π₀ : Equiv.Perm (Fin #S)) (r s : Fin (K + 1)) :
    subarrayAlgPerm S K π₀ (cyclicIndexShiftPerm K r s) =
      (subarrayAlgPerm S K π₀ s).trans (subarrayAlgPerm S K π₀ r) := by
  refine Equiv.ext fun x ↦ ?_
  simp only [subarrayAlgPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg S.equivFin.symm
    (Equiv.congr_fun (algConstructPerm_cyclicIndexShiftPerm K π₀ r s) (S.equivFin x))
/-- When $K + 1 \le |S|$, the $K + 1$ sub-array permutations `subarrayAlgPerm S K π₀ k` are
pairwise distinct. -/
theorem injective_subarrayAlgPerm {n K : ℕ} {S : Finset (Fin n)} (hKS : K + 1 ≤ #S)
    (π₀ : Equiv.Perm (Fin #S)) : Function.Injective (subarrayAlgPerm S K π₀) := fun _ _ hk ↦
  injective_algConstructPerm hKS π₀ (Equiv.ext fun i ↦ by
    simpa [subarrayAlgPerm] using congrArg S.equivFin (Equiv.congr_fun hk (S.equivFin.symm i)))

/-- Concatenated global row permutation $\pi_k = (\pi_{k,1} : \dots : \pi_{k,Q}) \in S_m$ across a
disjoint family of fully observed blocks. -/
noncomputable def ciptRowPerm {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (k : Fin (K + 1)) : Equiv.Perm (Fin m) :=
  concatSubarrayPerm (fun q ↦ (F q).1)
    (fun q q' h ↦ (((isDisjointBlockFamily_def M F).mp hF).2 q q' h).1)
    (fun q ↦ subarrayAlgPerm (F q).1 K (π₀ q) k)
/-- Concatenated global column permutation $\sigma_k = (\sigma_{k,1} : \dots : \sigma_{k,Q}) \in
S_n$ across a disjoint family of fully observed blocks. -/
noncomputable def ciptColPerm {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1)) : Equiv.Perm (Fin n) :=
  concatSubarrayPerm (fun q ↦ (F q).2)
    (fun q q' h ↦ (((isDisjointBlockFamily_def M F).mp hF).2 q q' h).2)
    (fun q ↦ subarrayAlgPerm (F q).2 K (σ₀ q) k)
/-- Restriction of `ciptRowPerm` to row block $(F_q)_1$ agrees with `subarrayAlgPerm`. -/
theorem ciptRowPerm_apply_of_mem {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (k : Fin (K + 1))
    {q : Fin Q} {i : Fin m} (hi : i ∈ (F q).1) :
    ciptRowPerm hF K π₀ k i = (subarrayAlgPerm (F q).1 K (π₀ q) k ⟨i, hi⟩).val :=
  concatSubarrayPerm_apply_of_mem (I := fun q ↦ (F q).1) _ _ hi
/-- Restriction of `ciptColPerm` to column block $(F_q)_2$ agrees with `subarrayAlgPerm`. -/
theorem ciptColPerm_apply_of_mem {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1))
    {q : Fin Q} {j : Fin n} (hj : j ∈ (F q).2) :
    ciptColPerm hF K σ₀ k j = (subarrayAlgPerm (F q).2 K (σ₀ q) k ⟨j, hj⟩).val :=
  concatSubarrayPerm_apply_of_mem (I := fun q ↦ (F q).2) _ _ hj
/-- `ciptRowPerm` preserves membership in each row block $(F_q)_1$. -/
theorem ciptRowPerm_mem_iff {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (k : Fin (K + 1))
    (q : Fin Q) (i : Fin m) : ciptRowPerm hF K π₀ k i ∈ (F q).1 ↔ i ∈ (F q).1 :=
  concatSubarrayPerm_mem_iff (I := fun q ↦ (F q).1) _ _ q i
/-- `ciptColPerm` preserves membership in each column block $(F_q)_2$. -/
theorem ciptColPerm_mem_iff {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1))
    (q : Fin Q) (j : Fin n) : ciptColPerm hF K σ₀ k j ∈ (F q).2 ↔ j ∈ (F q).2 :=
  concatSubarrayPerm_mem_iff (I := fun q ↦ (F q).2) _ _ q j

/-- Every cell $(i, j)$ in a block $I_q \times J_q$ of a disjoint fully observed block family is
mapped by $(\pi_k, \sigma_k)$ to an observed cell $(\pi_k(i), \sigma_k(j)) \in I_q \times J_q$
satisfying $M_{\pi_k(i), \sigma_k(j)} = \mathrm{true}$. -/
theorem ciptPerm_maps_block_to_observed {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1))
    {q : Fin Q} {i : Fin m} {j : Fin n} (hi : i ∈ (F q).1) (hj : j ∈ (F q).2) :
    ciptRowPerm hF K π₀ k i ∈ (F q).1 ∧ ciptColPerm hF K σ₀ k j ∈ (F q).2 ∧
      M (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j) = true := by
  have hi' := (ciptRowPerm_mem_iff hF K π₀ k q i).mpr hi
  have hj' := (ciptColPerm_mem_iff hF K σ₀ k q j).mpr hj
  have hobs := (isFullyObservedBlock_def M (F q).1 (F q).2).mp
    (((isDisjointBlockFamily_def M F).mp hF).1 q)
  exact ⟨hi', hj', hobs _ hi' _ hj'⟩
@[simp, grind =] theorem ciptRowPerm_zero {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) : ciptRowPerm hF K π₀ 0 = 1 := by
  simp [ciptRowPerm]
@[simp, grind =] theorem ciptColPerm_zero {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) : ciptColPerm hF K σ₀ 0 = 1 := by
  simp [ciptColPerm]
/-- Cyclic composition law for `ciptRowPerm`. -/
theorem ciptRowPerm_trans {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (r s : Fin (K + 1)) :
    (ciptRowPerm hF K π₀ s).trans (ciptRowPerm hF K π₀ r) =
      ciptRowPerm hF K π₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  simp only [ciptRowPerm, concatSubarrayPerm_trans, subarrayAlgPerm_trans]
/-- Cyclic composition law for `ciptColPerm`. -/
theorem ciptColPerm_trans {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (r s : Fin (K + 1)) :
    (ciptColPerm hF K σ₀ s).trans (ciptColPerm hF K σ₀ r) =
      ciptColPerm hF K σ₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  simp only [ciptColPerm, concatSubarrayPerm_trans, subarrayAlgPerm_trans]

/-- Sigma type $\Sigma_{q \in \mathrm{Fin}\,Q} (I_q \times J_q)$ indexing sub-array cells of $F$. -/
abbrev BlockCellIdx {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n)) : Type :=
  Σ q : Fin Q, ↥(F q).1 × ↥(F q).2
/-- Cardinality of `BlockCellIdx F` equals `blockFamilySize F`. -/
theorem card_blockCellIdx {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    Fintype.card (BlockCellIdx F) = blockFamilySize F := by simp [BlockCellIdx, blockFamilySize_def]
/-- Equivalence between `BlockCellIdx F` and `Fin (blockFamilySize F)`. -/
noncomputable def blockFamilyIdxEquiv {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    BlockCellIdx F ≃ Fin (blockFamilySize F) :=
  (Fintype.equivFin (BlockCellIdx F)).trans (finCongr (card_blockCellIdx F))

/-- Stacked sub-array vector $\mathbf{y}_{\mathcal{F}} \in \mathbb{R}^{\widetilde{N}}$ obtained by
stacking $\{(y_{ij})_{(i,j)\in I_q \times J_q}\}_{q=1}^Q$. -/
noncomputable def blockStackVec {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (y : Fin m → Fin n → ℝ) : Fin (blockFamilySize F) → ℝ :=
  fun r ↦ let c := (blockFamilyIdxEquiv F).symm r; y c.2.1.val c.2.2.val
theorem blockStackVec_apply {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (y : Fin m → Fin n → ℝ) (r : Fin (blockFamilySize F)) : blockStackVec F y r =
      y ((blockFamilyIdxEquiv F).symm r).2.1.val ((blockFamilyIdxEquiv F).symm r).2.2.val := by rfl
@[simp, grind =] theorem blockStackVec_blockFamilyIdxEquiv {m n Q : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (y : Fin m → Fin n → ℝ) (q : Fin Q) (i : ↥(F q).1) (j : ↥(F q).2) :
    blockStackVec F y (blockFamilyIdxEquiv F ⟨q, (i, j)⟩) = y i.val j.val := by
  unfold blockStackVec; dsimp only; rw [Equiv.symm_apply_apply]
/-- Measurability of `blockStackVec F`. -/
theorem measurable_blockStackVec {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    Measurable (blockStackVec F) := Measurable.of_eval fun r ↦
    (measurable_pi_apply ((blockFamilyIdxEquiv F).symm r).2.2.val).comp
      (measurable_pi_apply ((blockFamilyIdxEquiv F).symm r).2.1.val)

/-- Stacked sub-array design matrix $\mathbf{X}_{\mathcal{F}} \in \mathbb{R}^{\widetilde{N} \times
p}$. -/
noncomputable def blockStackMatrix {m n Q p : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (x : Fin m → Fin n → Fin p → ℝ) : Matrix (Fin (blockFamilySize F)) (Fin p) ℝ :=
  Matrix.of fun r l ↦ let c := (blockFamilyIdxEquiv F).symm r; x c.2.1.val c.2.2.val l
@[simp, grind =] theorem blockStackMatrix_apply {m n Q p : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (x : Fin m → Fin n → Fin p → ℝ) (r : Fin (blockFamilySize F)) (l : Fin p) :
    blockStackMatrix F x r l = x ((blockFamilyIdxEquiv F).symm r).2.1.val
      ((blockFamilyIdxEquiv F).symm r).2.2.val l := by rfl
/-- Stacking $y_{ij} = x_{ij}^\top \gamma + d_{ij}^\top \beta + \varepsilon_{ij}$ over $F$ yields
$\mathbf{y}_{\mathcal{F}} = \mathbf{X}_{\mathcal{F}}\gamma + \mathbf{D}_{\mathcal{F}}\beta +
\boldsymbol{\varepsilon}_{\mathcal{F}}$. -/
theorem blockStackVec_cellModel_eq_linearOutcomeVec {m n Q p d : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (x : Fin m → Fin n → Fin p → ℝ) (dCov : Fin m → Fin n → Fin d → ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin m → Fin n → ℝ) :
    blockStackVec F (fun i j ↦ (∑ l : Fin p, x i j l * γ l) +
        (∑ r : Fin d, dCov i j r * β r) + ε i j) =
      linearOutcomeVec (blockStackMatrix F x) (blockStackMatrix F dCov)
        γ β (blockStackVec F ε) := by
  ext r; simp [blockStackVec_apply, linearOutcomeVec_apply, Matrix.mulVec, dotProduct]

/-- Permutation on stacked sub-array indices `Fin (blockFamilySize F)` induced by block-local
permutations $\tau_{\mathrm{row},q} \in \mathrm{Perm}(I_q)$ and $\tau_{\mathrm{col},q} \in
\mathrm{Perm}(J_q)$. -/
noncomputable def blockIndexPerm {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (τ_row : ∀ q : Fin Q, Equiv.Perm ↥(F q).1) (τ_col : ∀ q : Fin Q, Equiv.Perm ↥(F q).2) :
    Equiv.Perm (Fin (blockFamilySize F)) :=
  (blockFamilyIdxEquiv F).symm.trans
    ((Equiv.sigmaCongrRight fun q ↦ Equiv.prodCongr (τ_row q) (τ_col q)).trans
      (blockFamilyIdxEquiv F))
@[simp, grind =] theorem blockIndexPerm_blockFamilyIdxEquiv {m n Q : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (τ_row : ∀ q : Fin Q, Equiv.Perm ↥(F q).1) (τ_col : ∀ q : Fin Q, Equiv.Perm ↥(F q).2)
    (q : Fin Q) (i : ↥(F q).1) (j : ↥(F q).2) :
    blockIndexPerm F τ_row τ_col (blockFamilyIdxEquiv F ⟨q, (i, j)⟩) =
      blockFamilyIdxEquiv F ⟨q, (τ_row q i, τ_col q j)⟩ := by simp [blockIndexPerm]
@[simp, grind =] theorem blockIndexPerm_one {m n Q : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) :
    blockIndexPerm F (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  refine Equiv.ext fun r ↦ ?_; simp [blockIndexPerm]
/-- Blockwise composition law for `blockIndexPerm`. -/
theorem blockIndexPerm_trans {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (τ_row₁ τ_row₂ : ∀ q : Fin Q, Equiv.Perm ↥(F q).1)
    (τ_col₁ τ_col₂ : ∀ q : Fin Q, Equiv.Perm ↥(F q).2) :
    (blockIndexPerm F τ_row₁ τ_col₁).trans (blockIndexPerm F τ_row₂ τ_col₂) =
      blockIndexPerm F (fun q ↦ (τ_row₁ q).trans (τ_row₂ q))
        (fun q ↦ (τ_col₁ q).trans (τ_col₂ q)) := by
  refine Equiv.ext fun r ↦ ?_
  simp only [blockIndexPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- Induced permutation on stacked sub-array indices `Fin (blockFamilySize F)` for the $k$-th
concatenated cyclic block permutation pair $(\pi_k, \sigma_k)$. -/
noncomputable def ciptBlockPerm {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1)) :
    Equiv.Perm (Fin (blockFamilySize F)) :=
  blockIndexPerm F (fun q ↦ subarrayAlgPerm (F q).1 K (π₀ q) k)
    (fun q ↦ subarrayAlgPerm (F q).2 K (σ₀ q) k)
@[simp, grind =] theorem ciptBlockPerm_blockFamilyIdxEquiv {m n Q : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) (K : ℕ)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    (k : Fin (K + 1)) (q : Fin Q) (i : ↥(F q).1) (j : ↥(F q).2) :
    ciptBlockPerm F K π₀ σ₀ k (blockFamilyIdxEquiv F ⟨q, (i, j)⟩) = blockFamilyIdxEquiv F
      ⟨q, (subarrayAlgPerm (F q).1 K (π₀ q) k i, subarrayAlgPerm (F q).2 K (σ₀ q) k j)⟩ := by
  simp [ciptBlockPerm]
@[simp, grind =] theorem ciptBlockPerm_zero {m n Q : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) : ciptBlockPerm F K π₀ σ₀ 0 = 1 := by
  simp [ciptBlockPerm]
/-- Exact cyclic composition law for `ciptBlockPerm`. -/
theorem ciptBlockPerm_trans {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (r s : Fin (K + 1)) :
    (ciptBlockPerm F K π₀ σ₀ s).trans (ciptBlockPerm F K π₀ σ₀ r) =
      ciptBlockPerm F K π₀ σ₀ ⟨(r.val + s.val) % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩ := by
  simp only [ciptBlockPerm, blockIndexPerm_trans, subarrayAlgPerm_trans]
/-- Compatibility of `ciptBlockPerm F K π₀ σ₀` with `cyclicIndexShiftPerm K`. -/
theorem ciptBlockPerm_cyclicIndexShiftPerm {m n Q : ℕ}
    (F : Fin Q → Finset (Fin m) × Finset (Fin n)) (K : ℕ)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    (r s : Fin (K + 1)) : ciptBlockPerm F K π₀ σ₀ (cyclicIndexShiftPerm K r s) =
      (ciptBlockPerm F K π₀ σ₀ s).trans (ciptBlockPerm F K π₀ σ₀ r) := by
  simp only [ciptBlockPerm, blockIndexPerm_trans, subarrayAlgPerm_cyclicIndexShiftPerm]
/-- Existential group-closure form for `ciptBlockPerm` over `Fin (K + 1)`. -/
theorem ciptBlockPerm_comp {m n Q : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (r s : Fin (K + 1)) : ∃ k : Fin (K + 1),
      ciptBlockPerm F K π₀ σ₀ k = (ciptBlockPerm F K π₀ σ₀ s).trans (ciptBlockPerm F K π₀ σ₀ r) :=
  ⟨cyclicIndexShiftPerm K r s, ciptBlockPerm_cyclicIndexShiftPerm F K π₀ σ₀ r s⟩
/-- Whenever at least one block $q$ satisfies $K + 1 \le |I_q|$ and $J_q \ne \emptyset$, the $K + 1$
stacked block permutations `ciptBlockPerm F K π₀ σ₀ k` are pairwise distinct. -/
theorem injective_ciptBlockPerm {m n Q K : ℕ} (F : Fin Q → Finset (Fin m) × Finset (Fin n))
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    (hq : ∃ q : Fin Q, K + 1 ≤ #(F q).1 ∧ (F q).2.Nonempty) :
    Function.Injective (ciptBlockPerm F K π₀ σ₀) := by
  rcases hq with ⟨q, hKq, ⟨j₀, hj₀⟩⟩; intro k₁ k₂ hk
  refine injective_subarrayAlgPerm hKq (π₀ q) (Equiv.ext fun i ↦ ?_)
  have h1 := Equiv.congr_fun hk (blockFamilyIdxEquiv F ⟨q, (i, ⟨j₀, hj₀⟩)⟩)
  simp only [ciptBlockPerm_blockFamilyIdxEquiv, (blockFamilyIdxEquiv F).injective.eq_iff] at h1
  exact (Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)).1

/-- Permuting `blockStackVec F y` by `ciptBlockPerm F K π₀ σ₀ k` agrees identically with stacking
the globally permuted array $(i, j) \mapsto y_{\pi_k(i), \sigma_k(j)}$. -/
theorem permVec_ciptBlockPerm_blockStackVec {m n Q : ℕ} {M : Fin m → Fin n → Bool}
    {F : Fin Q → Finset (Fin m) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1)) (y : Fin m → Fin n → ℝ) :
    permVec (ciptBlockPerm F K π₀ σ₀ k) (blockStackVec F y) =
      blockStackVec F (fun i j ↦ y (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j)) := by
  ext r; obtain ⟨⟨q, i, j⟩, rfl⟩ := (blockFamilyIdxEquiv F).surjective r
  simp [ciptRowPerm_apply_of_mem hF K π₀ k i.2, ciptColPerm_apply_of_mem hF K σ₀ k j.2]

/-- If the $n \times n$ error array $\varepsilon$ is doubly exchangeable under $\mu$, then
`fun ω ↦ blockStackVec F (ε ω)` is distributionally invariant under `ciptBlockPerm F K π₀ σ₀ k`. -/
theorem map_permVec_ciptBlockPerm_blockStackVec_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n Q : ℕ}
    {M : Fin n → Fin n → Bool} {F : Fin Q → Finset (Fin n) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily M F) {ε : Ω → Fin n → Fin n → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeable μ ε) (K : ℕ) (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1))
    (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2)) (k : Fin (K + 1)) :
    Measure.map (fun ω ↦ permVec (ciptBlockPerm F K π₀ σ₀ k) (blockStackVec F (ε ω))) μ =
      Measure.map (fun ω ↦ blockStackVec F (ε ω)) μ := by
  have hfun : (fun ω ↦ permVec (ciptBlockPerm F K π₀ σ₀ k) (blockStackVec F (ε ω))) =
      blockStackVec F ∘ fun ω i j ↦ ε ω (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j) :=
    funext fun ω ↦ permVec_ciptBlockPerm_blockStackVec hF K π₀ σ₀ k (ε ω)
  have hperm_meas :
      Measurable (fun ω i j ↦ ε ω (ciptRowPerm hF K π₀ k i) (ciptColPerm hF K σ₀ k j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply (ciptColPerm hF K σ₀ k j)).comp
        ((measurable_pi_apply (ciptRowPerm hF K π₀ k i)).comp hε_meas)
  rw [hfun, ← Measure.map_map (measurable_blockStackVec F) hperm_meas,
    (isDoublyExchangeable_iff μ ε).mp hε_ex (ciptRowPerm hF K π₀ k) (ciptColPerm hF K σ₀ k),
    Measure.map_map (measurable_blockStackVec F) hε_meas]; rfl

/-- Finite-sample validity of the conditional permutation test on any disjoint family of fully
observed blocks $\mathcal{F}_M = \{I_q \times J_q\}_{q=1}^Q$ under double exchangeability of
$\varepsilon$ and $\beta = 0$, for arbitrary $n, Q, p, d, r, K$ and arbitrary block sizes. -/
theorem ciptPValue_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n Q p d r K : ℕ} [NeZero K] {M : Fin n → Fin n → Bool}
    {F : Fin Q → Finset (Fin n) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (X_F : Matrix (Fin (blockFamilySize F)) (Fin p) ℝ)
    (D_F : Matrix (Fin (blockFamilySize F)) (Fin d) ℝ)
    (γ : Fin p → ℝ) {ε : Ω → Fin n → Fin n → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeable μ ε)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize F)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_F (permMatrix (ciptBlockPerm F K π₀ σ₀ k.succ) X_F) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | iptPValue D_F V (fun k ↦ permMat (ciptBlockPerm F K π₀ σ₀ k.succ))
      (linearOutcomeVec X_F D_F γ 0 (blockStackVec F (ε ω))) ≤ α} ≤ α :=
  iptPValue_valid_of_cyclicPerm μ X_F D_F γ ((measurable_blockStackVec F).comp hε_meas)
    (ciptBlockPerm_zero F K π₀ σ₀) (ciptBlockPerm_cyclicIndexShiftPerm F K π₀ σ₀)
    (map_permVec_ciptBlockPerm_blockStackVec_eq hF hε_meas hε_ex K π₀ σ₀) hV hα

/-- Conditional finite-sample validity given $\{M = M_0\}$: under `IsDoublyExchangeable μ ε` and
`IsMissingIndependent μ M ε`, conditional on any positive-measure realized mask $\{M = M_0\}$ and
any disjoint family $F$ of fully observed blocks under $M_0$, the conditional randomization
$p$-value under $\beta = 0$ is super-uniform on $[0, 1]$. -/
theorem ciptPValue_cond_valid
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n Q p d r K : ℕ} [NeZero K] {M : Ω → Fin n → Fin n → Bool} (hM_meas : Measurable M)
    {ε : Ω → Fin n → Fin n → ℝ} (hε_meas : Measurable ε) (hε_ex : IsDoublyExchangeable μ ε)
    (hIndep : IsMissingIndependent μ M ε) (M₀ : Fin n → Fin n → Bool)
    (hμM₀ : μ {ω | M ω = M₀} ≠ 0) {F : Fin Q → Finset (Fin n) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily M₀ F) (X_F : Matrix (Fin (blockFamilySize F)) (Fin p) ℝ)
    (D_F : Matrix (Fin (blockFamilySize F)) (Fin d) ℝ) (γ : Fin p → ℝ)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize F)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_F (permMatrix (ciptBlockPerm F K π₀ σ₀ k.succ) X_F) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (μ[|{ω | M ω = M₀}]).real {ω | iptPValue D_F V
      (fun k ↦ permMat (ciptBlockPerm F K π₀ σ₀ k.succ))
      (linearOutcomeVec X_F D_F γ 0 (blockStackVec F (ε ω))) ≤ α} ≤ α := by
  have : IsProbabilityMeasure (μ[|{ω | M ω = M₀}]) := cond_isProbabilityMeasure hμM₀
  exact ciptPValue_valid (μ[|{ω | M ω = M₀}]) hF X_F D_F γ hε_meas
    (hε_ex.cond_mask_eq_of_isMissingIndependent hIndep hM_meas hε_meas M₀ hμM₀) π₀ σ₀ hV hα

/-- Finite-sample $(1 - \alpha)$ coverage of the test-inversion confidence region on any disjoint
family of fully observed blocks under double exchangeability of $\varepsilon$. -/
theorem ciptConfidenceRegion_coverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n Q p d r K : ℕ} [NeZero K] {M : Fin n → Fin n → Bool}
    {F : Fin Q → Finset (Fin n) × Finset (Fin n)} (hF : IsDisjointBlockFamily M F)
    (X_F : Matrix (Fin (blockFamilySize F)) (Fin p) ℝ)
    (D_F : Matrix (Fin (blockFamilySize F)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) {ε : Ω → Fin n → Fin n → ℝ} (hε_meas : Measurable ε)
    (hε_ex : IsDoublyExchangeable μ ε)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize F)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_F (permMatrix (ciptBlockPerm F K π₀ σ₀ k.succ) X_F) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ μ.real {ω | β ∈ iptConfidenceRegion D_F V
      (fun k ↦ permMat (ciptBlockPerm F K π₀ σ₀ k.succ))
      (linearOutcomeVec X_F D_F γ β (blockStackVec F (ε ω))) α} :=
  iptConfidenceRegion_coverage_of_cyclicPerm μ X_F D_F γ β
    ((measurable_blockStackVec F).comp hε_meas) (ciptBlockPerm_zero F K π₀ σ₀)
    (ciptBlockPerm_cyclicIndexShiftPerm F K π₀ σ₀)
    (map_permVec_ciptBlockPerm_blockStackVec_eq hF hε_meas hε_ex K π₀ σ₀) hV hα

/-- Conditional finite-sample $(1 - \alpha)$ coverage of the test-inversion confidence region given
a positive-measure realized mask $\{M = M_0\}$ under `IsDoublyExchangeable μ ε` and
`IsMissingIndependent μ M ε`. -/
theorem ciptConfidenceRegion_cond_coverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n Q p d r K : ℕ} [NeZero K] {M : Ω → Fin n → Fin n → Bool} (hM_meas : Measurable M)
    {ε : Ω → Fin n → Fin n → ℝ} (hε_meas : Measurable ε) (hε_ex : IsDoublyExchangeable μ ε)
    (hIndep : IsMissingIndependent μ M ε) (M₀ : Fin n → Fin n → Bool)
    (hμM₀ : μ {ω | M ω = M₀} ≠ 0) {F : Fin Q → Finset (Fin n) × Finset (Fin n)}
    (hF : IsDisjointBlockFamily M₀ F) (X_F : Matrix (Fin (blockFamilySize F)) (Fin p) ℝ)
    (D_F : Matrix (Fin (blockFamilySize F)) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ)
    (π₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).1)) (σ₀ : ∀ q : Fin Q, Equiv.Perm (Fin #(F q).2))
    {V : Fin K → Matrix (Fin (blockFamilySize F)) (Fin r) ℝ} (hV : ∀ k : Fin K,
      IsPartiallingOutMatrix X_F (permMatrix (ciptBlockPerm F K π₀ σ₀ k.succ) X_F) (V k))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - α ≤ (μ[|{ω | M ω = M₀}]).real {ω | β ∈ iptConfidenceRegion D_F V
      (fun k ↦ permMat (ciptBlockPerm F K π₀ σ₀ k.succ))
      (linearOutcomeVec X_F D_F γ β (blockStackVec F (ε ω))) α} := by
  have : IsProbabilityMeasure (μ[|{ω | M ω = M₀}]) := cond_isProbabilityMeasure hμM₀
  exact ciptConfidenceRegion_coverage (μ[|{ω | M ω = M₀}]) hF X_F D_F γ β hε_meas
    (hε_ex.cond_mask_eq_of_isMissingIndependent hIndep hM_meas hε_meas M₀ hμM₀) π₀ σ₀ hV hα

/-- Concrete non-vacuity witness for conditional permutation testing on the $4 \times 4$ benchmark
`fig1Mask` / `fig1Blocks` ($\widetilde{N} = 10, K = 2, p = 1, d = 1, 2p = 2 < 10$) with
non-degenerate i.i.d. Rademacher row, column, and cell random effects. -/
theorem nonvacuity_cipt_fig1Blocks (X_F : Matrix (Fin (blockFamilySize fig1Blocks)) (Fin 1) ℝ)
    (D_F : Matrix (Fin (blockFamilySize fig1Blocks)) (Fin 1) ℝ) (γ : Fin 1 → ℝ) :
    ∃ (V : Fin 2 → Matrix (Fin (blockFamilySize fig1Blocks)) (Fin 8) ℝ), (∀ k : Fin 2,
        IsPartiallingOutMatrix X_F
          (permMatrix (ciptBlockPerm fig1Blocks 2 (fun _ ↦ 1) (fun _ ↦ 1) k.succ) X_F) (V k)) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        (randomEffectsMeasure (n := 4) TauCeti.Probability.rademacherMeasure
          TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure).real
          {ω | iptPValue D_F V
            (fun k ↦ permMat (ciptBlockPerm fig1Blocks 2 (fun _ ↦ 1) (fun _ ↦ 1) k.succ))
            (linearOutcomeVec X_F D_F γ 0
              (blockStackVec fig1Blocks (randomEffectsError 4 ω))) ≤ α} ≤ α) := by
  have hr : 8 + 2 * 1 ≤ blockFamilySize fig1Blocks := by decide
  let V : Fin 2 → Matrix (Fin (blockFamilySize fig1Blocks)) (Fin 8) ℝ := fun k ↦
    choosePartiallingOutMatrix X_F
      (permMatrix (ciptBlockPerm fig1Blocks 2 (fun _ ↦ 1) (fun _ ↦ 1) k.succ) X_F) hr
  have hV : ∀ k : Fin 2, IsPartiallingOutMatrix X_F
      (permMatrix (ciptBlockPerm fig1Blocks 2 (fun _ ↦ 1) (fun _ ↦ 1) k.succ) X_F) (V k) :=
    fun k ↦ isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ hr
  refine ⟨V, hV, fun α hα ↦ ciptPValue_valid
    (randomEffectsMeasure (n := 4) TauCeti.Probability.rademacherMeasure
      TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure)
    isDisjointBlockFamily_fig1Blocks X_F D_F γ (measurable_randomEffectsError 4)
    (isDoublyExchangeable_randomEffectsError _ _ _) (fun _ ↦ 1) (fun _ ↦ 1) hV hα⟩

end Papers.arxiv_2601_08610
