module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_01463.ProblemIPoles

import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Exact Moments and Nørlund–Rice Residue Calculus for Problem I

This module establishes the exact distributional, moment, contour-integral, and meromorphic
residue formulas for the multi-draw keep-all coupon collector hitting time `keepAllTime`
($T_{N,d}$) studied in Section 2, Section 4, and Section 5 of Doumas and Spektor
(*Two Multi--Draw Coupon Collector models with different retention rules*, `arXiv:2607.01463`):

1. **Exact avoidance, CDF, and survival tail probabilities**: product-measure cylinder evaluation of
   multi-draw avoidance events, exact CDF formula for `keepAllTimeENat`, and the alternating
   binomial survival tail formula (`\label{dix}`).
2. **Geometric tail decay, a.s. finiteness, and $L^1$/$L^2$ integrability**: geometric upper bound
   on the survival tail, almost-sure finiteness of `keepAllTimeENat` for $1 \le d \le N$, transfer
   of tail and CDF formulas to `keepAllTime`, and integrability of `keepAllTime` and
   `keepAllTime ^ 2`.
3. **Exact expectation and second moment**: closed-form alternating binomial formulas for
   $\mathbb{E}[T_{N,d}]$ (`\label{theorem1}`, `\label{1}`) and $\mathbb{E}[T_{N,d}^2]$, classical
   boundary checks at $d = 1$ and $d = N$, and complex reformulations in terms of `keepAllPhi`.
4. **Nørlund–Rice contour representation and global residue decomposition**: cycle-integral
   representation of $\mathbb{E}[T_{N,d}]$ (`\label{2}`, `\label{3bb}`) together with contour
   existence, and meromorphic residue push to $s = 0$ and the nonzero roots of `keepAllQPoly`
   (`\label{thm:resdecomp}`, `\label{3b}`) for both `keepAllPhi` and `keepAllPhi ^ 2`.
5. **Jet of $Q_N$ and exact $s = 0$ residues**: exact first three derivatives of `keepAllQ` at
   $s = 0$ (`\label{4}`), simple-pole residue formula at $s = 0$ (`\label{11}`), and double-pole
   residue formula at $s = 0$ for the second-moment integrand.

## Main declarations

- **Survival tail, CDF, and finiteness**:
  `Papers.«arxiv-2607.01463».uniformDrawMeasure_subset_sdiff`,
  `Papers.«arxiv-2607.01463».uniformDrawMeasure_real_subset_sdiff`,
  `Papers.«arxiv-2607.01463».drawProcessMeasure_collectedSet_subset_sdiff`,
  `Papers.«arxiv-2607.01463».drawProcessMeasure_real_collectedSet_subset_sdiff`,
  `Papers.«arxiv-2607.01463».measureReal_keepAllTimeENat_le`,
  `Papers.«arxiv-2607.01463».measureReal_le_keepAllTimeENat`,
  `Papers.«arxiv-2607.01463».measureReal_le_keepAllTimeENat_le_geom`,
  `Papers.«arxiv-2607.01463».ae_keepAllTimeENat_ne_top`,
  `Papers.«arxiv-2607.01463».measureReal_le_keepAllTime`,
  `Papers.«arxiv-2607.01463».measureReal_keepAllTime_le`,
  `Papers.«arxiv-2607.01463».integrable_keepAllTime`,
  `Papers.«arxiv-2607.01463».integrable_keepAllTime_sq`.
- **Exact first and second moments**:
  `Papers.«arxiv-2607.01463».integral_keepAllTime`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_one`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_self`,
  `Papers.«arxiv-2607.01463».keepAllQ_natCast_eq_phaseSuccessProb`,
  `Papers.«arxiv-2607.01463».keepAllPhi_natCast_eq`,
  `Papers.«arxiv-2607.01463».ofReal_integral_keepAllTime_eq_sum_keepAllPhi`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_sq`,
  `Papers.«arxiv-2607.01463».ofReal_integral_keepAllTime_sq_eq_sum_keepAllPhi`.
- **Nørlund–Rice integral and residue decomposition**:
  `Papers.«arxiv-2607.01463».ofReal_integral_keepAllTime_eq_norlundRice_integral`,
  `Papers.«arxiv-2607.01463».exists_cycle_integral_keepAllTime_eq_norlundRice`,
  `Papers.«arxiv-2607.01463».ofReal_integral_keepAllTime_eq_neg_residue_sub_sum`,
  `Papers.«arxiv-2607.01463».sum_keepAllPhi_sq_eq_neg_residue_sub_sum`.
- **Jet at $s = 0$ and exact $s = 0$ residues**:
  `Papers.«arxiv-2607.01463».keepAllHarmSumC`,
  `Papers.«arxiv-2607.01463».iteratedDeriv_two_keepAllQ_zero`,
  `Papers.«arxiv-2607.01463».iteratedDeriv_three_keepAllQ_zero`,
  `Papers.«arxiv-2607.01463».neg_residue_keepAllIntegrand_zero`,
  `Papers.«arxiv-2607.01463».neg_residue_riceKernel_mul_keepAllPhi_sq_zero`,
  `Papers.«arxiv-2607.01463».neg_residue_riceKernel_mul_keepAllPhi_sq_zero_iteratedDeriv`.

## Source correspondence

- `d_CCP_03.tex`:
  - `\label{dix}` (lines 173–180) and CDF expansion (lines 1260–1270):
    `measureReal_le_keepAllTimeENat`, `measureReal_le_keepAllTime`,
    `measureReal_keepAllTimeENat_le`, `measureReal_keepAllTime_le`.
  - `\label{theorem1}` (`\label{1}`, lines 164–186): `integral_keepAllTime`,
    `ofReal_integral_keepAllTime_eq_sum_keepAllPhi`.
  - `\label{firstlemma}` (`\label{2}`, lines 190–196; general statement in
    `Complex.sum_Icc_choose_mul_eq_norlundRice_integral` and
    `Complex.exists_cycle_norlundRice_sum_eq_integral_of_halfLine`) and `\label{3bb}` (lines
    224–246): `ofReal_integral_keepAllTime_eq_norlundRice_integral`,
    `exists_cycle_integral_keepAllTime_eq_norlundRice`.
  - `\label{thm:resdecomp}` (`\label{3b}`, lines 247–315):
    `ofReal_integral_keepAllTime_eq_neg_residue_sub_sum`,
    `sum_keepAllPhi_sq_eq_neg_residue_sub_sum`.
  - `\label{4}` and `\label{11}` (lines 331–373; first derivative in `deriv_keepAllQ_zero`):
    `iteratedDeriv_two_keepAllQ_zero`, `iteratedDeriv_three_keepAllQ_zero`,
    `neg_residue_keepAllIntegrand_zero`.
  - Problem I second moment and $s = 0$ double-pole residue (lines 1803–1815):
    `integral_keepAllTime_sq`, `ofReal_integral_keepAllTime_sq_eq_sum_keepAllPhi`,
    `neg_residue_riceKernel_mul_keepAllPhi_sq_zero`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2607_01463

/-! ### 1. Avoidance Cylinder Probabilities, CDF, and Survival Tail -/

/-- Under `uniformDrawMeasure N d`, the probability that a single `d`-draw misses `J` is
$\binom{N - |J|}{d} / \binom{N}{d}$ in `ℝ≥0∞`. -/
theorem uniformDrawMeasure_subset_sdiff (N d : ℕ) (J : Finset (Fin N)) :
    uniformDrawMeasure N d {S : Finset (Fin N) | S ⊆ Finset.univ \ J} =
      (((N - J.card).choose d : ℕ) : ℝ≥0∞) / ((N.choose d : ℕ) : ℝ≥0∞) := by
  rw [uniformDrawMeasure_def, Measure.uniformOfFinset_apply, card_drawFinset]
  congr 2
  refine Eq.trans (b := ((Finset.univ \ J).powersetCard d).card) ?_ ?_
  · congr 1
    ext S
    simp only [Finset.mem_filter, mem_drawFinset_iff, Set.mem_ofPred_eq, Finset.mem_powersetCard]
    exact and_comm
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ J),
      Finset.card_univ, Fintype.card_fin]

/-- Real-valued probability that a single `d`-draw misses `J`. -/
theorem uniformDrawMeasure_real_subset_sdiff (N d : ℕ) (J : Finset (Fin N)) :
    (uniformDrawMeasure N d).real {S : Finset (Fin N) | S ⊆ Finset.univ \ J} =
      ((N - J.card).choose d : ℝ) / (N.choose d : ℝ) := by
  rw [Measure.real, uniformDrawMeasure_subset_sdiff, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Under `drawProcessMeasure N d` with `d ≤ N`, the `ℝ≥0∞` probability that all of the first `t`
draws miss `J` equals $\bigl(\binom{N - |J|}{d} / \binom{N}{d}\bigr)^t$. -/
theorem drawProcessMeasure_collectedSet_subset_sdiff {N d : ℕ} (hdN : d ≤ N) (t : ℕ)
    (J : Finset (Fin N)) :
    drawProcessMeasure N d {ω | collectedSet ω t ⊆ Finset.univ \ J} =
      ((((N - J.card).choose d : ℕ) : ℝ≥0∞) / ((N.choose d : ℕ) : ℝ≥0∞)) ^ t := by
  have hev : {ω : ℕ → Finset (Fin N) | collectedSet ω t ⊆ Finset.univ \ J} =
      (Finset.range t : Set ℕ).pi (fun _ ↦ {S : Finset (Fin N) | S ⊆ Finset.univ \ J}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h i hi x hx
      exact h ((mem_collectedSet_iff ω t x).mpr ⟨i, hi, hx⟩)
    · intro h x hx
      obtain ⟨i, hi, hxi⟩ := (mem_collectedSet_iff ω t x).mp hx
      exact h i hi hxi
  rw [drawProcessMeasure_def, hev,
    Measure.infinitePi_pi (hμ := fun _ ↦ isProbabilityMeasure_uniformDrawMeasure hdN) _
      fun _ _ ↦ MeasurableSet.of_discrete,
    Finset.prod_const, Finset.card_range, uniformDrawMeasure_subset_sdiff]

/-- Real-valued probability under `drawProcessMeasure N d` (`d ≤ N`) that the coupons collected
during the first `t` steps all miss `J`. -/
theorem drawProcessMeasure_real_collectedSet_subset_sdiff {N d : ℕ} (hdN : d ≤ N) (t : ℕ)
    (J : Finset (Fin N)) :
    (drawProcessMeasure N d).real {ω | collectedSet ω t ⊆ Finset.univ \ J} =
      (((N - J.card).choose d : ℝ) / (N.choose d : ℝ)) ^ t := by
  rw [Measure.real, drawProcessMeasure_collectedSet_subset_sdiff hdN, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ J ∈ A.powerset, (-1 : ℝ) ^ J.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ J ∈ B.powerset.image (insert a), (-1 : ℝ) ^ J.card =
          -∑ J ∈ B.powerset, (-1 : ℝ) ^ J.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp hJ h)
          rw [Finset.card_insert_of_notMem haJ, pow_succ]
          ring
        · intro J₁ hJ₁ J₂ hJ₂ heq
          have ha1 : a ∉ J₁ := fun h ↦ ha (Finset.mem_powerset.mp hJ₁ h)
          have ha2 : a ∉ J₂ := fun h ↦ ha (Finset.mem_powerset.mp hJ₂ h)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha1, ha2]
          · have h := Finset.ext_iff.mp heq x
            simpa [hxa] using h
      have hne : insert a B ≠ ∅ := Finset.insert_ne_empty a B
      simp [himg, hne]
    · rw [Finset.disjoint_left]
      intro J hJ₁ hJ₂
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJ₂
      exact ha (Finset.mem_powerset.mp hJ₁ (Finset.mem_insert_self a K))

private lemma indicator_eq_univ_eq_sum_powerset (N : ℕ) (S : Finset (Fin N)) :
    (if S = Finset.univ then (1 : ℝ) else 0) =
      ∑ J ∈ (Finset.univ : Finset (Fin N)).powerset,
        (-1 : ℝ) ^ J.card * (if S ⊆ Finset.univ \ J then 1 else 0) := by
  have hsub : (Finset.univ \ S).powerset ⊆ (Finset.univ : Finset (Fin N)).powerset :=
    Finset.powerset_mono.mpr Finset.sdiff_subset
  have hiff : ∀ J : Finset (Fin N), S ⊆ Finset.univ \ J ↔ J ∈ (Finset.univ \ S).powerset := by
    intro J
    rw [Finset.mem_powerset]
    constructor
    · intro h x hxJ
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, fun hxS ↦ (Finset.mem_sdiff.mp (h hxS)).2 hxJ⟩
    · intro h x hxS
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ x, fun hxJ ↦ (Finset.mem_sdiff.mp (h hxJ)).2 hxS⟩
  have hzero : ∀ J ∈ (Finset.univ : Finset (Fin N)).powerset,
      J ∉ (Finset.univ \ S).powerset →
        (-1 : ℝ) ^ J.card * (if S ⊆ Finset.univ \ J then (1 : ℝ) else 0) = 0 := by
    intro J _ hnot
    have hnot' : ¬(S ⊆ Finset.univ \ J) := (hiff J).not.mpr hnot
    simp [hnot']
  rw [← Finset.sum_subset hsub hzero]
  have hcongr : ∀ J ∈ (Finset.univ \ S).powerset,
      (-1 : ℝ) ^ J.card * (if S ⊆ Finset.univ \ J then (1 : ℝ) else 0) = (-1 : ℝ) ^ J.card := by
    intro J hJ
    have hyes : S ⊆ Finset.univ \ J := (hiff J).mpr hJ
    simp [hyes]
  rw [Finset.sum_congr rfl hcongr, sum_powerset_neg_one_pow_card]
  by_cases hS : S = Finset.univ
  · subst hS; simp
  · have hne : Finset.univ \ S ≠ ∅ := by
      intro h0
      exact hS (Finset.Subset.antisymm (Finset.subset_univ S)
        (Finset.sdiff_eq_empty_iff_subset.mp h0))
    simp [hS, hne]

private lemma sum_powerset_univ_card (N : ℕ) (f : ℕ → ℝ) :
    ∑ J ∈ (Finset.univ : Finset (Fin N)).powerset, f J.card =
      ∑ r ∈ Finset.range (N + 1), (N.choose r : ℝ) * f r := by
  have hpart : (Finset.univ : Finset (Fin N)).powerset =
      (Finset.range (N + 1)).biUnion (fun r ↦ (Finset.univ : Finset (Fin N)).powersetCard r) := by
    ext J
    constructor
    · intro _
      refine Finset.mem_biUnion.mpr ⟨J.card, Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_succ_of_le (J.card_le_univ.trans_eq (Fintype.card_fin N))
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, rfl⟩
    · intro _
      exact Finset.mem_powerset.mpr (Finset.subset_univ J)
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard r, f J.card = f r := by
      intro J hJ
      rw [(Finset.mem_powersetCard.mp hJ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun J hJ₁ hJ₂ ↦ hne ?_
    rw [← (Finset.mem_powersetCard.mp hJ₁).2, (Finset.mem_powersetCard.mp hJ₂).2]

/-- Exact CDF formula for `keepAllTimeENat`: for `d ≤ N` and any `t : ℕ`,
$$\mathbb{P}(T_{N,d} \le t) = \sum_{r=0}^N (-1)^r \binom{N}{r}
  \left(\frac{\binom{N - r}{d}}{\binom{N}{d}}\right)^t.$$ -/
theorem measureReal_keepAllTimeENat_le {N d : ℕ} (hdN : d ≤ N) (t : ℕ) :
    (drawProcessMeasure N d).real {ω | keepAllTimeENat N ω ≤ (t : ℕ∞)} =
      ∑ r ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ r * (N.choose r : ℝ) * (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ t := by
  let μ := drawProcessMeasure N d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_drawProcessMeasure hdN
  let A : Set (ℕ → Finset (Fin N)) := {ω | collectedSet ω t = Finset.univ}
  let B : Finset (Fin N) → Set (ℕ → Finset (Fin N)) :=
    fun J ↦ {ω | collectedSet ω t ⊆ Finset.univ \ J}
  have hA_eq : {ω | keepAllTimeENat N ω ≤ (t : ℕ∞)} = A := by
    ext ω
    exact keepAllTimeENat_le_natCast_iff N ω t
  have hA_meas : MeasurableSet A :=
    (measurable_collectedSet N t) (MeasurableSet.singleton Finset.univ)
  have hB_meas : ∀ J : Finset (Fin N), MeasurableSet (B J) := fun J ↦
    (MeasurableSet.of_discrete (s := {S : Finset (Fin N) | S ⊆ Finset.univ \ J})).preimage
      (measurable_collectedSet N t)
  have hpt : A.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∑ J ∈ (Finset.univ : Finset (Fin N)).powerset,
        (-1 : ℝ) ^ J.card * (B J).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [Set.indicator_apply, A, B, Set.mem_ofPred_eq]
    exact indicator_eq_univ_eq_sum_powerset N (collectedSet ω t)
  have hint : ∀ J ∈ (Finset.univ : Finset (Fin N)).powerset,
      Integrable (fun ω ↦ (-1 : ℝ) ^ J.card * (B J).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    intro J _
    exact ((integrable_const (1 : ℝ)).indicator (hB_meas J)).const_mul _
  have hLHS : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A := by
    rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one]
  rw [hA_eq, ← hLHS, hpt, integral_finsetSum _ hint]
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin N)).powerset,
      (∫ ω, (-1 : ℝ) ^ J.card * (B J).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        (-1 : ℝ) ^ J.card * (((N - J.card).choose d : ℝ) / (N.choose d : ℝ)) ^ t := by
    intro J _
    rw [integral_const_mul, integral_indicator_const _ (hB_meas J), smul_eq_mul, mul_one]
    exact congrArg ((-1 : ℝ) ^ J.card * ·)
      (drawProcessMeasure_real_collectedSet_subset_sdiff hdN t J)
  rw [Finset.sum_congr rfl hterm, sum_powerset_univ_card N
    (fun r ↦ (-1 : ℝ) ^ r * (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ t)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- **Survival tail formula** for `keepAllTimeENat`: for `d ≤ N` and `1 ≤ k`,
$$\mathbb{P}(T_{N,d} \ge k) = \sum_{m=1}^N (-1)^{m+1} \binom{N}{m}
  \left(\frac{\binom{N - m}{d}}{\binom{N}{d}}\right)^{k - 1}.$$ -/
theorem measureReal_le_keepAllTimeENat {N d k : ℕ} (hdN : d ≤ N) (hk : 1 ≤ k) :
    (drawProcessMeasure N d).real {ω | (k : ℕ∞) ≤ keepAllTimeENat N ω} =
      ∑ m ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) *
          (((N - m).choose d : ℝ) / (N.choose d : ℝ)) ^ (k - 1) := by
  let μ := drawProcessMeasure N d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_drawProcessMeasure hdN
  have hcompl : {ω | (k : ℕ∞) ≤ keepAllTimeENat N ω} =
      {ω | keepAllTimeENat N ω ≤ ((k - 1 : ℕ) : ℕ∞)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [succ_le_keepAllTimeENat_iff N ω hk, keepAllTimeENat_le_natCast_iff]
  have hmeas : MeasurableSet {ω | keepAllTimeENat N ω ≤ ((k - 1 : ℕ) : ℕ∞)} := by
    have heq : {ω | keepAllTimeENat N ω ≤ ((k - 1 : ℕ) : ℕ∞)} =
        {ω | collectedSet ω (k - 1) = Finset.univ} := by
      ext ω; exact keepAllTimeENat_le_natCast_iff N ω (k - 1)
    rw [heq]
    exact (measurable_collectedSet N (k - 1)) (MeasurableSet.singleton Finset.univ)
  have hprob : μ.real {ω | keepAllTimeENat N ω ≤ ((k - 1 : ℕ) : ℕ∞)} +
      μ.real {ω | keepAllTimeENat N ω ≤ ((k - 1 : ℕ) : ℕ∞)}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl₀ hmeas.nullMeasurableSet]
    simp [Measure.real]
  have hpos : (N.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdN).ne'
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hcdf := measureReal_keepAllTimeENat_le hdN (k - 1)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N), zero_add,
    hIco] at hcdf
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
    div_self hpos, one_pow] at hcdf
  have htail : μ.real {ω | keepAllTimeENat N ω ≤ ((k - 1 : ℕ) : ℕ∞)}ᶜ =
      -∑ m ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ m * (N.choose m : ℝ) *
          (((N - m).choose d : ℝ) / (N.choose d : ℝ)) ^ (k - 1) := by
    linarith [hprob, hcdf]
  rw [hcompl, htail, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pow_succ]
  ring

/-! ### 2. Geometric Tail Decay, Almost-Sure Finiteness, and Integrability -/

/-- Union-bound geometric estimate on the survival tail of `keepAllTimeENat`: for `d ≤ N` and
`1 ≤ k`,
$$\mathbb{P}(T_{N,d} \ge k) \le N \left(\frac{\binom{N - 1}{d}}{\binom{N}{d}}\right)^{k - 1}.$$ -/
theorem measureReal_le_keepAllTimeENat_le_geom {N d k : ℕ} (hdN : d ≤ N) (hk : 1 ≤ k) :
    (drawProcessMeasure N d).real {ω | (k : ℕ∞) ≤ keepAllTimeENat N ω} ≤
      (N : ℝ) * (((N - 1).choose d : ℝ) / (N.choose d : ℝ)) ^ (k - 1) := by
  let μ := drawProcessMeasure N d
  have hcov : {ω | (k : ℕ∞) ≤ keepAllTimeENat N ω} ⊆
      ⋃ x : Fin N, {ω | collectedSet ω (k - 1) ⊆ Finset.univ \ {x}} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, succ_le_keepAllTimeENat_iff N ω hk] at hω
    have hnot : ¬ ∀ x : Fin N, x ∈ collectedSet ω (k - 1) :=
      mt Finset.eq_univ_iff_forall.mpr hω
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    refine Set.mem_iUnion.mpr ⟨x, fun y hy ↦ ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨Finset.mem_univ y, fun hyx ↦ hx (hyx ▸ hy)⟩
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_drawProcessMeasure hdN
  calc μ.real {ω | (k : ℕ∞) ≤ keepAllTimeENat N ω}
      ≤ μ.real (⋃ x : Fin N, {ω | collectedSet ω (k - 1) ⊆ Finset.univ \ {x}}) :=
        measureReal_mono hcov
    _ ≤ ∑ x : Fin N, μ.real {ω | collectedSet ω (k - 1) ⊆ Finset.univ \ {x}} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _x : Fin N, (((N - 1).choose d : ℝ) / (N.choose d : ℝ)) ^ (k - 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simpa [Finset.card_singleton] using
          drawProcessMeasure_real_collectedSet_subset_sdiff hdN (k - 1) {x}
    _ = (N : ℝ) * (((N - 1).choose d : ℝ) / (N.choose d : ℝ)) ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Almost-sure finiteness of `keepAllTimeENat N` under `drawProcessMeasure N d` whenever
`1 ≤ d` and `d ≤ N`. -/
theorem ae_keepAllTimeENat_ne_top {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∀ᵐ ω ∂(drawProcessMeasure N d), keepAllTimeENat N ω ≠ ⊤ := by
  let μ := drawProcessMeasure N d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_drawProcessMeasure hdN
  let q : ℝ := ((N - 1).choose d : ℝ) / (N.choose d : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have hp := phaseSuccessProb_pos hd hdN le_rfl (hd.trans hdN)
    rw [phaseSuccessProb_def] at hp
    linarith
  have hbound : ∀ t : ℕ, μ.real {ω | keepAllTimeENat N ω = ⊤} ≤ (N : ℝ) * q ^ t := by
    intro t
    have hsub : {ω | keepAllTimeENat N ω = ⊤} ⊆
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ keepAllTimeENat N ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
      exact le_top
    exact (measureReal_mono hsub).trans
      (by simpa [q] using measureReal_le_keepAllTimeENat_le_geom hdN (Nat.succ_pos t))
  have htend : Tendsto (fun t : ℕ ↦ (N : ℝ) * q ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul (N : ℝ)
  have hle0 : μ.real {ω | keepAllTimeENat N ω = ⊤} ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hbound)
  have hzero : μ.real {ω | keepAllTimeENat N ω = ⊤} = 0 :=
    le_antisymm hle0 measureReal_nonneg
  rw [ae_iff]
  have heq : {ω | ¬ keepAllTimeENat N ω ≠ ⊤} = {ω | keepAllTimeENat N ω = ⊤} := by
    ext ω; simp
  rw [heq]
  exact (measureReal_eq_zero_iff).mp hzero

/-- Exact survival tail formula for the `ℕ`-valued hitting time `keepAllTime` when
`1 ≤ d` and `d ≤ N`. -/
theorem measureReal_le_keepAllTime {N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hk : 1 ≤ k) :
    (drawProcessMeasure N d).real {ω | k ≤ keepAllTime N ω} =
      ∑ m ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) *
          (((N - m).choose d : ℝ) / (N.choose d : ℝ)) ^ (k - 1) := by
  have hae : ({ω | k ≤ keepAllTime N ω} : Set _) =ᵐ[drawProcessMeasure N d]
      {ω | (k : ℕ∞) ≤ keepAllTimeENat N ω} := by
    filter_upwards [ae_keepAllTimeENat_ne_top hd hdN] with ω hfin
    exact le_keepAllTime_iff_of_ne_top hfin k
  rw [measureReal_congr hae, measureReal_le_keepAllTimeENat hdN hk]

/-- Exact CDF formula for the `ℕ`-valued hitting time `keepAllTime` when `1 ≤ d` and `d ≤ N`. -/
theorem measureReal_keepAllTime_le {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (t : ℕ) :
    (drawProcessMeasure N d).real {ω | keepAllTime N ω ≤ t} =
      ∑ r ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ r * (N.choose r : ℝ) * (((N - r).choose d : ℝ) / (N.choose d : ℝ)) ^ t := by
  have hae : ({ω | keepAllTime N ω ≤ t} : Set _) =ᵐ[drawProcessMeasure N d]
      {ω | keepAllTimeENat N ω ≤ (t : ℕ∞)} := by
    filter_upwards [ae_keepAllTimeENat_ne_top hd hdN] with ω hfin
    rw [keepAllTime_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hfin]
  rw [measureReal_congr hae, measureReal_keepAllTimeENat_le hdN t]

private lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ t ∈ Finset.range n, (2 * (t : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma tsum_indicator_tail_eq_natCast (n : ℕ) :
    (∑' t : ℕ, if t + 1 ≤ n then (1 : ℝ) else 0) = (n : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · have hcongr : ∀ t ∈ Finset.range n, (if t + 1 ≤ n then (1 : ℝ) else 0) = 1 := by
      intro t ht
      have hle : t + 1 ≤ n := Finset.mem_range.mp ht
      simp [hle]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · intro t ht
    have hge : ¬(t + 1 ≤ n) := by
      have := not_lt.mp (Finset.mem_range.not.mp ht)
      omega
    simp [hge]

private lemma tsum_indicator_tail_eq_natCast_sq (n : ℕ) :
    (∑' t : ℕ, if t + 1 ≤ n then 2 * (t : ℝ) + 1 else 0) = (n : ℝ) ^ 2 := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · have hcongr : ∀ t ∈ Finset.range n,
        (if t + 1 ≤ n then 2 * (t : ℝ) + 1 else 0) = 2 * (t : ℝ) + 1 := by
      intro t ht
      have hle : t + 1 ≤ n := Finset.mem_range.mp ht
      simp [hle]
    rw [Finset.sum_congr rfl hcongr, sum_range_two_mul_add_one]
  · intro t ht
    have hge : ¬(t + 1 ≤ n) := by
      have := not_lt.mp (Finset.mem_range.not.mp ht)
      omega
    simp [hge]

private lemma integrable_tsum_nonneg_of_summable_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ} (hF_nn : ∀ t ω, 0 ≤ F t ω)
    (hF_int : ∀ t, Integrable (F t) μ) (hsum : Summable (fun t ↦ ∫ ω, F t ω ∂μ)) :
    Integrable (fun ω ↦ ∑' t, F t ω) μ ∧
      ∫ ω, (∑' t, F t ω) ∂μ = ∑' t, ∫ ω, F t ω ∂μ := by
  have hnorm_eq : (fun t ↦ ∫ ω, ‖F t ω‖ ∂μ) = fun t ↦ ∫ ω, F t ω ∂μ := by
    ext t
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact Real.norm_of_nonneg (hF_nn t ω)
  have hsum_norm : Summable (fun t ↦ ∫ ω, ‖F t ω‖ ∂μ) := hnorm_eq ▸ hsum
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact AEStronglyMeasurable.tsum fun t ↦ (hF_int t).1
    · rw [HasFiniteIntegral]
      have hle : ∀ ω, ‖∑' t, F t ω‖ₑ ≤ ∑' t, ‖F t ω‖ₑ := fun ω ↦ eNorm_tsum_le_tsum_eNorm
      calc ∫⁻ ω, ‖∑' t, F t ω‖ₑ ∂μ
          ≤ ∫⁻ ω, ∑' t, ‖F t ω‖ₑ ∂μ := lintegral_mono hle
        _ = ∑' t, ∫⁻ ω, ‖F t ω‖ₑ ∂μ :=
            lintegral_tsum fun t ↦ (hF_int t).1.eNorm
        _ < ⊤ := by
            have heq : ∀ t, ∫⁻ ω, ‖F t ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, ‖F t ω‖ ∂μ) := fun t ↦
              (ofReal_integral_norm_eq_lintegral_eNorm (hF_int t)).symm
            simp_rw [heq, lt_top_iff_ne_top]
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun t ↦ integral_nonneg fun ω ↦ norm_nonneg _) hsum_norm]
            exact ENNReal.ofReal_ne_top
  · exact (integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm

private lemma integrable_and_integral_keepAllTime_weight {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {w : ℕ → ℝ} (hw_nn : ∀ t, 0 ≤ w t)
    (hw_sum : Summable (fun t : ℕ ↦ w t * ((N : ℝ) *
      (((N - 1).choose d : ℝ) / (N.choose d : ℝ)) ^ t))) :
    Integrable (fun ω ↦ ∑' t : ℕ, if t + 1 ≤ keepAllTime N ω then w t else 0)
        (drawProcessMeasure N d) ∧
      (∫ ω, (∑' t : ℕ, if t + 1 ≤ keepAllTime N ω then w t else 0)
          ∂(drawProcessMeasure N d)) =
        ∑' t : ℕ, w t * (drawProcessMeasure N d).real {ω | t + 1 ≤ keepAllTime N ω} := by
  let μ := drawProcessMeasure N d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_drawProcessMeasure hdN
  let F : ℕ → (ℕ → Finset (Fin N)) → ℝ :=
    fun t ↦ {ω | t + 1 ≤ keepAllTime N ω}.indicator (fun _ ↦ w t)
  have hmeas : ∀ t, MeasurableSet {ω | t + 1 ≤ keepAllTime N ω} := fun t ↦
    (MeasurableSet.of_discrete (s := {m : ℕ | t + 1 ≤ m})).preimage (measurable_keepAllTime N)
  have hF_nn : ∀ t ω, 0 ≤ F t ω := fun t ω ↦ Set.indicator_nonneg (fun _ _ ↦ hw_nn t) ω
  have hF_int : ∀ t, Integrable (F t) μ := fun t ↦ (integrable_const (w t)).indicator (hmeas t)
  have hF_sum : Summable (fun t ↦ ∫ ω, F t ω ∂μ) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg (hF_nn t)) (fun t ↦ ?_) hw_sum
    rw [integral_indicator_const _ (hmeas t), smul_eq_mul, mul_comm]
    have hae : ({ω | t + 1 ≤ keepAllTime N ω} : Set _) =ᵐ[μ]
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ keepAllTimeENat N ω} := by
      filter_upwards [ae_keepAllTimeENat_ne_top hd hdN] with ω hfin
      exact le_keepAllTime_iff_of_ne_top hfin (t + 1)
    rw [measureReal_congr hae]
    exact mul_le_mul_of_nonneg_left
      (by simpa using measureReal_le_keepAllTimeENat_le_geom hdN (Nat.succ_pos t)) (hw_nn t)
  have hpt : (fun ω ↦ ∑' t : ℕ, if t + 1 ≤ keepAllTime N ω then w t else 0) =
      fun ω ↦ ∑' t, F t ω := by
    ext ω; simp [F, Set.indicator_apply]
  rw [hpt]
  obtain ⟨hint, heq⟩ := integrable_tsum_nonneg_of_summable_integral hF_nn hF_int hF_sum
  refine ⟨hint, heq.trans (tsum_congr fun t ↦ ?_)⟩
  rw [integral_indicator_const _ (hmeas t), smul_eq_mul, mul_comm]

private lemma integrable_and_integral_keepAllTime_aux {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Integrable (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d) ∧
      ∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) =
        ∑' t : ℕ, (drawProcessMeasure N d).real {ω | t + 1 ≤ keepAllTime N ω} := by
  let q : ℝ := ((N - 1).choose d : ℝ) / (N.choose d : ℝ)
  have hq_lt : q < 1 := by
    have hp := phaseSuccessProb_pos hd hdN le_rfl (hd.trans hdN)
    rw [phaseSuccessProb_def] at hp; linarith
  have hsum : Summable (fun t : ℕ ↦ (1 : ℝ) * ((N : ℝ) * q ^ t)) := by
    simpa [one_mul] using (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left (N : ℝ)
  obtain ⟨hint, heq⟩ :=
    integrable_and_integral_keepAllTime_weight hd hdN (fun _ ↦ zero_le_one) hsum
  have hpt : (fun ω ↦ (keepAllTime N ω : ℝ)) =
      fun ω ↦ ∑' t : ℕ, if t + 1 ≤ keepAllTime N ω then (1 : ℝ) else 0 :=
    funext fun ω ↦ (tsum_indicator_tail_eq_natCast (keepAllTime N ω)).symm
  rw [hpt]
  exact ⟨hint, heq.trans (tsum_congr fun _ ↦ one_mul _)⟩

private lemma integrable_and_integral_keepAllTime_sq_aux {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Integrable (fun ω ↦ (keepAllTime N ω : ℝ) ^ 2) (drawProcessMeasure N d) ∧
      ∫ ω, (keepAllTime N ω : ℝ) ^ 2 ∂(drawProcessMeasure N d) =
        ∑' t : ℕ, (2 * (t : ℝ) + 1) *
          (drawProcessMeasure N d).real {ω | t + 1 ≤ keepAllTime N ω} := by
  let q : ℝ := ((N - 1).choose d : ℝ) / (N.choose d : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have hp := phaseSuccessProb_pos hd hdN le_rfl (hd.trans hdN)
    rw [phaseSuccessProb_def] at hp; linarith
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
  have hsum : Summable (fun t : ℕ ↦ (2 * (t : ℝ) + 1) * ((N : ℝ) * q ^ t)) := by
    have h1 : Summable (fun t : ℕ ↦ (2 * (N : ℝ)) * ((t : ℝ) * q ^ t)) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable.mul_left _
    have h2 : Summable (fun t : ℕ ↦ (N : ℝ) * q ^ t) :=
      (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
    exact (h1.add h2).congr fun _ ↦ by ring
  obtain ⟨hint, heq⟩ :=
    integrable_and_integral_keepAllTime_weight hd hdN (fun _ ↦ by positivity) hsum
  have hpt : (fun ω ↦ (keepAllTime N ω : ℝ) ^ 2) =
      fun ω ↦ ∑' t : ℕ, if t + 1 ≤ keepAllTime N ω then 2 * (t : ℝ) + 1 else 0 :=
    funext fun ω ↦ (tsum_indicator_tail_eq_natCast_sq (keepAllTime N ω)).symm
  rw [hpt]
  exact ⟨hint, heq⟩

/-- For `1 ≤ d` and `d ≤ N`, `(keepAllTime N · : ℝ)` is integrable under `drawProcessMeasure N d`.
-/
theorem integrable_keepAllTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Integrable (fun ω ↦ (keepAllTime N ω : ℝ)) (drawProcessMeasure N d) :=
  (integrable_and_integral_keepAllTime_aux hd hdN).1

/-- For `1 ≤ d` and `d ≤ N`, `(keepAllTime N · : ℝ) ^ 2` is integrable under
`drawProcessMeasure N d`. -/
theorem integrable_keepAllTime_sq {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    Integrable (fun ω ↦ (keepAllTime N ω : ℝ) ^ 2) (drawProcessMeasure N d) :=
  (integrable_and_integral_keepAllTime_sq_aux hd hdN).1

/-! ### 3. Exact Expectation and Exact Second Moment -/

/-- **Exact expectation of Problem I**: for `1 ≤ d` and `d ≤ N`,
$$\mathbb{E}[T_{N,d}] = \binom{N}{d} \sum_{k=1}^N (-1)^{k+1} \binom{N}{k}
  \left(\binom{N}{d} - \binom{N - k}{d}\right)^{-1}.$$ -/
theorem integral_keepAllTime {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) =
      (N.choose d : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) /
          ((N.choose d : ℝ) - ((N - k).choose d : ℝ)) := by
  have hcho_pos : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [(integrable_and_integral_keepAllTime_aux hd hdN).2]
  have htail : (fun t : ℕ ↦ (drawProcessMeasure N d).real {ω | t + 1 ≤ keepAllTime N ω}) =
      fun t : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) *
          (((N - k).choose d : ℝ) / (N.choose d : ℝ)) ^ t := by
    ext t
    simpa using measureReal_le_keepAllTime hd hdN (Nat.le_add_left 1 t)
  rw [htail, Summable.tsum_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    let q : ℝ := ((N - k).choose d : ℝ) / (N.choose d : ℝ)
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < 1 := by
      have hp := phaseSuccessProb_pos hd hdN hk1 hkN
      rw [phaseSuccessProb_def] at hp
      linarith
    have hsub_ne : (N.choose d : ℝ) - ((N - k).choose d : ℝ) ≠ 0 := by
      have h1 : 0 < 1 - q := sub_pos.mpr hq_lt
      have h2 : 1 - q = ((N.choose d : ℝ) - ((N - k).choose d : ℝ)) / (N.choose d : ℝ) := by
        simp only [q]; field_simp [hcho_pos.ne']
      rw [h2, div_pos_iff_of_pos_right hcho_pos] at h1
      exact h1.ne'
    have htsum : (∑' t : ℕ, (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) * q ^ t) =
        (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]
    change (∑' t : ℕ, (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) * q ^ t) = _
    rw [htsum]
    simp only [q]
    field_simp [hcho_pos.ne', hsub_ne]
  · intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hq_lt : ((N - k).choose d : ℝ) / (N.choose d : ℝ) < 1 := by
      have hp := phaseSuccessProb_pos hd hdN hk1 hkN
      rw [phaseSuccessProb_def] at hp
      linarith
    exact (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _

/-- Classical single-draw reduction ($d = 1$): for `1 ≤ N`,
$\mathbb{E}[T_{N,1}] = N H_N$. -/
theorem integral_keepAllTime_one {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N 1) = (N : ℝ) * (harmonic N : ℝ) := by
  rw [integral_keepAllTime le_rfl hN, Nat.choose_one_right,
    ← Real.sum_Icc_neg_one_pow_choose_div_eq_harmonic N]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  rw [Nat.choose_one_right, Nat.cast_sub hkN]
  ring

/-- Full-library draw reduction ($d = N$): for `1 ≤ N`, $\mathbb{E}[T_{N,N}] = 1$. -/
theorem integral_keepAllTime_self {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N N) = 1 := by
  rw [integral_keepAllTime hN le_rfl, Nat.choose_self, Nat.cast_one, one_mul]
  have hcongr : ∀ k ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) / (1 - ((N - k).choose N : ℝ)) =
        (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlt : N - k < N := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, sub_zero, div_one]
  rw [Finset.sum_congr rfl hcongr]
  have h1 := Complex.sum_Icc_one_choose_mul_one_eq_one hN
  have hre := congrArg Complex.re h1
  simp only [Complex.re_sum, Complex.one_re] at hre
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hre
  have hcast : ((N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1)) =
      (((-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- At any integer `k ≤ N` (`d ≤ N`), `keepAllQ N d (k : ℂ)` agrees with
`(phaseSuccessProb N d k : ℂ)`. -/
theorem keepAllQ_natCast_eq_phaseSuccessProb {N d k : ℕ} (hdN : d ≤ N) (hkN : k ≤ N) :
    keepAllQ N d (k : ℂ) = (phaseSuccessProb N d k : ℂ) := by
  rw [keepAllQ_def, phaseSuccessProb_def]
  by_cases hdk : d ≤ N - k
  · have hprod := congrArg (Complex.ofReal) (choose_sub_div_choose_eq_prod hkN hdN hdk)
    push_cast at hprod ⊢
    rw [hprod]
  · push Not at hdk
    rw [Nat.choose_eq_zero_of_lt hdk, Nat.cast_zero, zero_div, sub_zero, Complex.ofReal_one]
    have hk_pos : 0 < k := by omega
    have hj_mem : N - k ∈ Finset.range d := Finset.mem_range.mpr hdk
    have hzero : ∏ j ∈ Finset.range d, (1 - (k : ℂ) / ((N : ℂ) - (j : ℂ))) = 0 := by
      refine Finset.prod_eq_zero hj_mem ?_
      have hsub : (N : ℂ) - ((N - k : ℕ) : ℂ) = (k : ℂ) := by
        rw [Nat.cast_sub hkN]; ring
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [hsub, div_self hk_ne, sub_self]
    rw [hzero, sub_zero]

/-- At any integer `k ∈ [1, N]` (`1 ≤ d ≤ N`),
`keepAllPhi N d (k : ℂ) = (N.choose d) / (N.choose d - (N - k).choose d)`. -/
theorem keepAllPhi_natCast_eq {N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hk1 : 1 ≤ k)
    (hkN : k ≤ N) :
    keepAllPhi N d (k : ℂ) =
      (N.choose d : ℂ) / ((N.choose d : ℂ) - ((N - k).choose d : ℂ)) := by
  have hcho_pos : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  have hp_pos : 0 < phaseSuccessProb N d k := phaseSuccessProb_pos hd hdN hk1 hkN
  have hcho_ne : (N.choose d : ℂ) ≠ 0 := by exact_mod_cast hcho_pos.ne'
  have hsub_pos : 0 < (N.choose d : ℝ) - ((N - k).choose d : ℝ) := by
    rw [phaseSuccessProb_def] at hp_pos
    have hdiv : 0 < ((N.choose d : ℝ) - ((N - k).choose d : ℝ)) / (N.choose d : ℝ) := by
      rwa [← one_sub_div hcho_pos.ne']
    exact (div_pos_iff_of_pos_right hcho_pos).mp hdiv
  have hsub_ne : (N.choose d : ℂ) - ((N - k).choose d : ℂ) ≠ 0 := by
    exact_mod_cast hsub_pos.ne'
  rw [keepAllPhi_def, keepAllQ_natCast_eq_phaseSuccessProb hdN hkN, phaseSuccessProb_def]
  push_cast
  field_simp [hcho_ne, hsub_ne]

/-- Complex alternating-sum representation of `∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d)`
in terms of `keepAllPhi N d`. -/
theorem ofReal_integral_keepAllTime_eq_sum_keepAllPhi {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ((∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc 1 N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * keepAllPhi N d (k : ℂ) := by
  rw [integral_keepAllTime hd hdN]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  rw [keepAllPhi_natCast_eq hd hdN hk1 hkN]
  ring

private lemma hasSum_two_mul_add_one_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun t : ℕ ↦ (2 * (t : ℝ) + 1) * q ^ t)
      (2 / (1 - q) ^ 2 - 1 / (1 - q)) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1 : HasSum (fun t : ℕ ↦ 2 * ((t : ℝ) * q ^ t)) (2 * (q / (1 - q) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left 2
  have h2 : HasSum (fun t : ℕ ↦ q ^ t) ((1 - q)⁻¹) := hasSum_geometric_of_lt_one hq0 hq1
  have hsub_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hval : 2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹ = 2 / (1 - q) ^ 2 - 1 / (1 - q) := by
    field_simp [hsub_ne]
    ring
  have heq_fn : (fun t : ℕ ↦ (2 * (t : ℝ) + 1) * q ^ t) =
      fun t : ℕ ↦ 2 * ((t : ℝ) * q ^ t) + q ^ t := funext fun _ ↦ by ring
  rw [heq_fn, ← hval]
  exact h1.add h2

/-- **Exact second moment of Problem I**: for `1 ≤ d` and `d ≤ N`,
$$\mathbb{E}[T_{N,d}^2] = \sum_{m=1}^N (-1)^{m+1} \binom{N}{m}
  \left(\frac{2}{(1 - q_m)^2} - \frac{1}{1 - q_m}\right), \qquad
  q_m = \frac{\binom{N - m}{d}}{\binom{N}{d}}.$$ -/
theorem integral_keepAllTime_sq {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∫ ω, (keepAllTime N ω : ℝ) ^ 2 ∂(drawProcessMeasure N d) =
      ∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) *
        (2 / (1 - ((N - m).choose d : ℝ) / (N.choose d : ℝ)) ^ 2 -
          1 / (1 - ((N - m).choose d : ℝ) / (N.choose d : ℝ))) := by
  rw [(integrable_and_integral_keepAllTime_sq_aux hd hdN).2]
  have htail : (fun t : ℕ ↦ (2 * (t : ℝ) + 1) *
        (drawProcessMeasure N d).real {ω | t + 1 ≤ keepAllTime N ω}) =
      fun t : ℕ ↦ ∑ m ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ)) *
          ((2 * (t : ℝ) + 1) * (((N - m).choose d : ℝ) / (N.choose d : ℝ)) ^ t) := by
    ext t
    rw [measureReal_le_keepAllTime hd hdN (Nat.le_add_left 1 t), Nat.add_sub_cancel,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [htail, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hq_lt : ((N - m).choose d : ℝ) / (N.choose d : ℝ) < 1 := by
      have hp := phaseSuccessProb_pos hd hdN hm1 hmN
      rw [phaseSuccessProb_def] at hp
      linarith
    rw [tsum_mul_left, (hasSum_two_mul_add_one_mul_geom (by positivity) hq_lt).tsum_eq]
  · intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hq_lt : ((N - m).choose d : ℝ) / (N.choose d : ℝ) < 1 := by
      have hp := phaseSuccessProb_pos hd hdN hm1 hmN
      rw [phaseSuccessProb_def] at hp
      linarith
    exact (hasSum_two_mul_add_one_mul_geom (by positivity) hq_lt).summable.mul_left _

/-- Complex representation of the second moment $\mathbb{E}[T_{N,d}^2]$ in terms of
`keepAllPhi N d ^ 2` and $\mathbb{E}[T_{N,d}]$. -/
theorem ofReal_integral_keepAllTime_sq_eq_sum_keepAllPhi {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ((∫ ω, (keepAllTime N ω : ℝ) ^ 2 ∂(drawProcessMeasure N d) : ℝ) : ℂ) =
      2 * (∑ m ∈ Finset.Icc 1 N,
          (N.choose m : ℂ) * (-1 : ℂ) ^ (m + 1) * (keepAllPhi N d (m : ℂ)) ^ 2) -
        ((∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) : ℝ) : ℂ) := by
  have hcho_pos : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  have hcho_ne : (N.choose d : ℂ) ≠ 0 := by exact_mod_cast hcho_pos.ne'
  rw [integral_keepAllTime_sq hd hdN, ofReal_integral_keepAllTime_eq_sum_keepAllPhi hd hdN]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hp_pos : 0 < phaseSuccessProb N d m := phaseSuccessProb_pos hd hdN hm1 hmN
  have h1q_ne : (1 : ℂ) - ((N - m).choose d : ℂ) / (N.choose d : ℂ) ≠ 0 := by
    have hcast : ((phaseSuccessProb N d m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    rw [phaseSuccessProb_def] at hcast
    push_cast at hcast
    exact hcast
  have hphi_inv : keepAllPhi N d (m : ℂ) =
      ((1 : ℂ) - ((N - m).choose d : ℂ) / (N.choose d : ℂ))⁻¹ := by
    rw [keepAllPhi_def, keepAllQ_natCast_eq_phaseSuccessProb hdN hmN, phaseSuccessProb_def]
    push_cast
    rfl
  rw [hphi_inv]
  field_simp [h1q_ne]

/-! ### 4. Contour Integral and Residue Decomposition -/

/-- **Nørlund–Rice contour integral formula for Problem I**: for `1 ≤ d ≤ N` and any valid
Nørlund–Rice cycle `C` in an open set `U ⊆ {s : ℂ | keepAllQ N d s ≠ 0}`,
$$\mathbb{E}[T_{N,d}] = \frac{1}{2\pi i} \int_C G_N(s)\,ds.$$ -/
theorem ofReal_integral_keepAllTime_eq_norlundRice_integral {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {U : Set ℂ} {C : TauCeti.Contour.Cycle} (hU : IsOpen U)
    (hUQ : ∀ s ∈ U, keepAllQ N d s ≠ 0) (hCU : C.IsIn U) (hCnull : C.IsNullHomologous U)
    (htrace : ∀ m ≤ N, (m : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (hzero : TauCeti.Contour.Cycle.windingNumber (0 : ℂ) C = 0)
    (hhigh : ∀ k ∈ Finset.Icc 1 N, TauCeti.Contour.Cycle.windingNumber (k : ℂ) C = 1) :
    ((∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) : ℝ) : ℂ) =
      1 / (2 * (Real.pi : ℂ) * Complex.I) *
        TauCeti.Contour.Cycle.integral (keepAllIntegrand N d) C := by
  have hphi_diff : DifferentiableOn ℂ (keepAllPhi N d) U :=
    (differentiableOn_keepAllPhi N d).mono hUQ
  have hlow : ∀ m < 1, m ≤ N → TauCeti.Contour.Cycle.windingNumber (m : ℂ) C = 0 := by
    intro m hm _
    have hm0 : m = 0 := by omega
    subst hm0
    simpa using hzero
  rw [ofReal_integral_keepAllTime_eq_sum_keepAllPhi hd hdN,
    Complex.sum_Icc_choose_mul_eq_norlundRice_integral hU hphi_diff hCU hCnull htrace hlow hhigh]
  have hint : keepAllIntegrand N d =
      fun s ↦ (-1 : ℂ) ^ (N + 1) • (keepAllPhi N d s * Complex.riceKernel N s) := by
    ext s
    rw [keepAllIntegrand_def, smul_eq_mul]
    ring
  rw [hint, TauCeti.Contour.Cycle.integral_smul, smul_eq_mul]
  ring

/-- Existence of a null-homologous Nørlund–Rice contour cycle in `{s : ℂ | keepAllQ N d s ≠ 0}`
realizing the contour integral representation of $\mathbb{E}[T_{N,d}]$ (`1 ≤ d ≤ N`). -/
theorem exists_cycle_integral_keepAllTime_eq_norlundRice {N d : ℕ} (hd : 1 ≤ d)
    (hdN : d ≤ N) :
    ∃ C : TauCeti.Contour.Cycle,
      C.IsIn {s : ℂ | keepAllQ N d s ≠ 0} ∧
      C.IsNullHomologous {s : ℂ | keepAllQ N d s ≠ 0} ∧
      ((∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) : ℝ) : ℂ) =
        1 / (2 * (Real.pi : ℂ) * Complex.I) *
          TauCeti.Contour.Cycle.integral (keepAllIntegrand N d) C := by
  let U : Set ℂ := {s : ℂ | keepAllQ N d s ≠ 0}
  have hQ_cont : Continuous (keepAllQ N d) :=
    continuous_iff_continuousAt.mpr fun s ↦ (analyticAt_keepAllQ N d s).continuousAt
  have hU : IsOpen U := isOpen_compl_singleton.preimage hQ_cont
  have hseg : {s : ℂ | s.im = 0 ∧ ((1 : ℕ) : ℝ) ≤ s.re ∧ s.re ≤ (N : ℝ)} ⊆ U := by
    rintro s ⟨him, h1, hN⟩
    have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [Set.mem_ofPred_eq, hs_eq]
    intro h0
    have hd_le : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    simp only [Nat.cast_one] at h1
    rcases (keepAllQ_ofReal_eq_zero_iff hd hdN s.re).mp h0 with hre0 | ⟨_, hre2⟩ <;> linarith
  obtain ⟨C, hCU, hCnull, htr, hlow, hhigh⟩ := Complex.exists_cycle_norlundRice hU hseg
  refine ⟨C, hCU, hCnull, ?_⟩
  exact ofReal_integral_keepAllTime_eq_norlundRice_integral hd hdN hU (fun _ hs ↦ hs) hCU hCnull
    htr (by simpa using hlow 0 zero_lt_one (Nat.zero_le N)) hhigh

private lemma keepAllPhi_isBigO_one {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    keepAllPhi N d =O[Filter.cocompact ℂ] fun _ ↦ (1 : ℝ) := by
  have hN1 : 1 ≤ N := hd.trans hdN
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  let R₀ : ℝ := 3 * (N : ℝ)
  filter_upwards [(isCompact_closedBall (0 : ℂ) R₀).compl_mem_cocompact] with s hs
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, R₀] at hs
  have hs_pos : 0 < ‖s‖ := by
    have : (0 : ℝ) < 3 * (N : ℝ) := by positivity
    exact this.trans hs
  have hfac_ge : ∀ j ∈ Finset.range d, 2 ≤ ‖1 - s / ((N : ℂ) - (j : ℂ))‖ := by
    intro j hj
    have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hdN
    have hden_pos : 0 < (N : ℝ) - (j : ℝ) := by linarith
    have hden_le : (N : ℝ) - (j : ℝ) ≤ (N : ℝ) := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hnorm_den : ‖(N : ℂ) - (j : ℂ)‖ = (N : ℝ) - (j : ℝ) := by
      have hcast : (N : ℂ) - (j : ℂ) = (((N : ℝ) - (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    have hquot_ge : 3 ≤ ‖s / ((N : ℂ) - (j : ℂ))‖ := by
      rw [norm_div, hnorm_den]
      calc (3 : ℝ)
          ≤ ‖s‖ / (N : ℝ) := by
            have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
            rw [le_div_iff₀ hN_pos]
            exact hs.le
        _ ≤ ‖s‖ / ((N : ℝ) - (j : ℝ)) :=
            div_le_div_of_nonneg_left hs_pos.le hden_pos hden_le
    have htri := norm_sub_norm_le (s / ((N : ℂ) - (j : ℂ))) (1 : ℂ)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hprod_ge : 2 ≤ ‖∏ j ∈ Finset.range d, (1 - s / ((N : ℂ) - (j : ℂ)))‖ := by
    rw [norm_prod]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      _ = ∏ _j ∈ Finset.range d, (2 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range d, ‖1 - s / ((N : ℂ) - (j : ℂ))‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_ge
  have hQ_ge : 1 ≤ ‖keepAllQ N d s‖ := by
    rw [keepAllQ_def]
    have htri := norm_sub_norm_le
      (∏ j ∈ Finset.range d, (1 - s / ((N : ℂ) - (j : ℂ)))) (1 : ℂ)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  rw [keepAllPhi_def, norm_inv, norm_one, one_mul]
  exact inv_le_one_of_one_le₀ hQ_ge

private lemma sum_keepAllPhi_pow_eq_neg_residue_sub_sum {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 N,
        (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * (keepAllPhi N d (k : ℂ)) ^ r =
      -TauCeti.Contour.residue
          (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ r) 0 -
        ∑ z ∈ (keepAllQPoly N d).roots.toFinset.erase 0,
          TauCeti.Contour.residue
            (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ r) z := by
  classical
  have hN1 : 1 ≤ N := hd.trans hdN
  let P : Finset ℂ := (keepAllQPoly N d).roots.toFinset
  have hmemP : ∀ z : ℂ, z ∈ P ↔ keepAllQ N d z = 0 := by
    intro z
    simp only [P, Multiset.mem_toFinset, mem_roots_keepAllQPoly_iff hd hdN]
  have h0P : (0 : ℂ) ∈ P := (hmemP 0).mpr (keepAllQ_zero N d)
  have hdisj : Disjoint P ((Finset.Icc 1 N).image (Nat.cast : ℕ → ℂ)) := by
    rw [Finset.disjoint_left]
    intro z hzP hzI
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzI
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hQz := (hmemP (k : ℂ)).mp hzP
    rw [keepAllQ_natCast_eq_phaseSuccessProb hdN hkN] at hQz
    exact (phaseSuccessProb_pos hd hdN hk1 hkN).ne' (Complex.ofReal_eq_zero.mp hQz)
  have hdiff : DifferentiableOn ℂ (fun s ↦ (keepAllPhi N d s) ^ r) (Set.univ \ (P : Set ℂ)) := by
    intro z hz
    have hQz : keepAllQ N d z ≠ 0 := fun h0 ↦ hz.2 (Finset.mem_coe.mpr ((hmemP z).mpr h0))
    have hphi : DifferentiableAt ℂ (keepAllPhi N d) z := by
      rw [show keepAllPhi N d = fun s ↦ (keepAllQ N d s)⁻¹ from funext (keepAllPhi_def N d)]
      exact (analyticAt_keepAllQ N d z).differentiableAt.inv hQz
    exact (hphi.pow r).differentiableWithinAt
  have hmero : ∀ p ∈ P, MeromorphicAt (fun s ↦ (keepAllPhi N d s) ^ r) p := by
    intro p _
    have hphi : MeromorphicAt (keepAllPhi N d) p := by
      rw [show keepAllPhi N d = fun s ↦ (keepAllQ N d s)⁻¹ from funext (keepAllPhi_def N d)]
      exact (analyticAt_keepAllQ N d p).meromorphicAt.inv
    exact hphi.pow r
  have hbdd : (fun s ↦ (keepAllPhi N d s) ^ r) =O[Filter.cocompact ℂ] fun _ ↦ (1 : ℝ) := by
    clear hdiff hmero
    induction r with
    | zero => exact Asymptotics.isBigO_of_le _ fun _ ↦ by simp
    | succ r ih =>
      simpa [pow_succ, one_mul] using ih.mul (keepAllPhi_isBigO_one hd hdN)
  have hpush := Complex.sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one hN1 hdisj hdiff hmero
    hbdd
  have hunion : P ∪ (Finset.range 1).image (Nat.cast : ℕ → ℂ) = insert 0 (P.erase 0) := by
    simp only [Finset.range_one, Finset.image_singleton, Nat.cast_zero]
    have hP0 : P ∪ {0} = P := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h0P)
    rw [hP0, Finset.insert_erase h0P]
  rw [hpush, hunion, Finset.sum_insert (Finset.notMem_erase 0 P)]
  ring

/-- **Residue decomposition of $\mathbb{E}[T_{N,d}]$**: for `1 ≤ d` and `d ≤ N`,
$$\mathbb{E}[T_{N,d}] = -\mathrm{Res}_{s=0} G_N(s)
  - \sum_{\omega \in Z(Q_N) \setminus \{0\}} \mathrm{Res}_{s=\omega} G_N(s).$$ -/
theorem ofReal_integral_keepAllTime_eq_neg_residue_sub_sum {N d : ℕ} (hd : 1 ≤ d)
    (hdN : d ≤ N) :
    ((∫ ω, (keepAllTime N ω : ℝ) ∂(drawProcessMeasure N d) : ℝ) : ℂ) =
      -TauCeti.Contour.residue (keepAllIntegrand N d) 0 -
        ∑ z ∈ (keepAllQPoly N d).roots.toFinset.erase 0,
          TauCeti.Contour.residue (keepAllIntegrand N d) z := by
  have h1 := sum_keepAllPhi_pow_eq_neg_residue_sub_sum hd hdN 1
  simp only [pow_one] at h1
  have hint_eq : (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * keepAllPhi N d s) =
      keepAllIntegrand N d := (funext (keepAllIntegrand_def N d)).symm
  rw [ofReal_integral_keepAllTime_eq_sum_keepAllPhi hd hdN, h1, hint_eq]

/-- **Residue decomposition for the quadratic Nørlund–Rice sum** (`keepAllPhi N d ^ 2`) needed for
the Problem I variance analysis (`1 ≤ d ≤ N`). -/
theorem sum_keepAllPhi_sq_eq_neg_residue_sub_sum {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∑ k ∈ Finset.Icc 1 N,
        (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * (keepAllPhi N d (k : ℂ)) ^ 2 =
      -TauCeti.Contour.residue
          (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2) 0 -
        ∑ z ∈ (keepAllQPoly N d).roots.toFinset.erase 0,
          TauCeti.Contour.residue
            (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2) z :=
  sum_keepAllPhi_pow_eq_neg_residue_sub_sum hd hdN 2

/-! ### 5. Jet of $Q_N$ at $s = 0$ and Exact Simple/Double-Pole Residues -/

/-- The cubic elementary symmetric harmonic sum
$$C_N = \sum_{0 \le i < j < k \le d - 1} \frac{1}{(N - i)(N - j)(N - k)}$$
appearing in `iteratedDeriv 3 (keepAllQ N d) 0`. -/
def keepAllHarmSumC (N d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, ∑ k ∈ Finset.Ico (j + 1) d,
    (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (k : ℝ)))⁻¹

/-- Definitional unfolding of `keepAllHarmSumC`. -/
theorem keepAllHarmSumC_def (N d : ℕ) :
    keepAllHarmSumC N d =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d, ∑ k ∈ Finset.Ico (j + 1) d,
        (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (k : ℝ)))⁻¹ :=
  rfl

/-- At `d = 0`, `keepAllHarmSumC N 0 = 0`. -/
@[simp, grind =]
theorem keepAllHarmSumC_zero (N : ℕ) : keepAllHarmSumC N 0 = 0 := by
  simp [keepAllHarmSumC_def]

private lemma keepAllHarmSumB_succ (N d : ℕ) :
    keepAllHarmSumB N (d + 1) =
      keepAllHarmSumB N d + keepAllHarmSumA N d * ((N : ℝ) - (d : ℝ))⁻¹ := by
  rw [keepAllHarmSumB_def, keepAllHarmSumB_def, keepAllHarmSumA_def, Finset.sum_range_succ,
    Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_mul]
  have hstep : ∀ i ∈ Finset.range d,
      (∑ j ∈ Finset.Ico (i + 1) (d + 1), (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹) =
        (∑ j ∈ Finset.Ico (i + 1) d, (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹) +
          ((N : ℝ) - (i : ℝ))⁻¹ * ((N : ℝ) - (d : ℝ))⁻¹ := by
    intro i hi
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    rw [Finset.sum_Ico_succ_top hid, mul_inv]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]

private lemma keepAllHarmSumC_succ (N d : ℕ) :
    keepAllHarmSumC N (d + 1) =
      keepAllHarmSumC N d + keepAllHarmSumB N d * ((N : ℝ) - (d : ℝ))⁻¹ := by
  rw [keepAllHarmSumC_def, keepAllHarmSumC_def, keepAllHarmSumB_def, Finset.sum_range_succ,
    Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_mul]
  have hstep_i : ∀ i ∈ Finset.range d,
      (∑ j ∈ Finset.Ico (i + 1) (d + 1), ∑ k ∈ Finset.Ico (j + 1) (d + 1),
          (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (k : ℝ)))⁻¹) =
        (∑ j ∈ Finset.Ico (i + 1) d, ∑ k ∈ Finset.Ico (j + 1) d,
            (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (k : ℝ)))⁻¹) +
          (∑ j ∈ Finset.Ico (i + 1) d, (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹) *
            ((N : ℝ) - (d : ℝ))⁻¹ := by
    intro i hi
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    rw [Finset.sum_Ico_succ_top hid, Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_mul]
    have hstep_j : ∀ j ∈ Finset.Ico (i + 1) d,
        (∑ k ∈ Finset.Ico (j + 1) (d + 1),
            (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (k : ℝ)))⁻¹) =
          (∑ k ∈ Finset.Ico (j + 1) d,
              (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)) * ((N : ℝ) - (k : ℝ)))⁻¹) +
            (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹ * ((N : ℝ) - (d : ℝ))⁻¹ := by
      intro j hj
      have hjd : j + 1 ≤ d := (Finset.mem_Ico.mp hj).2
      rw [Finset.sum_Ico_succ_top hjd, mul_inv]
    rw [Finset.sum_congr rfl hstep_j, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hstep_i, Finset.sum_add_distrib]

private def keepAllProd (N d : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range d, (1 - s / ((N : ℂ) - (j : ℂ)))

private lemma analyticAt_keepAllProd (N d : ℕ) (s : ℂ) : AnalyticAt ℂ (keepAllProd N d) s := by
  have heq : keepAllProd N d =
      fun z ↦ ∏ j ∈ Finset.range d, (1 - z * (((N : ℂ) - (j : ℂ))⁻¹)) := by
    ext z; simp [keepAllProd, div_eq_mul_inv]
  rw [heq]
  exact Finset.analyticAt_fun_prod _ fun _ _ ↦
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)

private lemma keepAllProd_zero (N d : ℕ) : keepAllProd N d 0 = 1 := by
  simp [keepAllProd]

private lemma linearFactor_jet (c : ℂ) :
    deriv (fun s : ℂ ↦ 1 - c * s) 0 = -c ∧
      iteratedDeriv 2 (fun s : ℂ ↦ 1 - c * s) 0 = 0 ∧
      iteratedDeriv 3 (fun s : ℂ ↦ 1 - c * s) 0 = 0 := by
  have hd1 : deriv (fun s : ℂ ↦ 1 - c * s) = fun _ ↦ -c := by
    ext s
    have hd : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_sub (1 : ℂ)
    exact hd.deriv
  have hd2 : iteratedDeriv 2 (fun s : ℂ ↦ 1 - c * s) = fun _ ↦ 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext s
    exact deriv_const s (-c)
  have hd3 : iteratedDeriv 3 (fun s : ℂ ↦ 1 - c * s) 0 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
  exact ⟨by simp [hd1], by simp [hd2], hd3⟩

private lemma keepAllProd_jet_zero (N d : ℕ) :
    deriv (keepAllProd N d) 0 = -(keepAllHarmSumA N d : ℂ) ∧
      iteratedDeriv 2 (keepAllProd N d) 0 = 2 * (keepAllHarmSumB N d : ℂ) ∧
      iteratedDeriv 3 (keepAllProd N d) 0 = -6 * (keepAllHarmSumC N d : ℂ) := by
  induction d with
  | zero =>
    have h0 : keepAllProd N 0 = fun _ ↦ (1 : ℂ) := funext fun _ ↦ by simp [keepAllProd]
    rw [h0]
    simp [keepAllHarmSumA_def, keepAllHarmSumB_def, keepAllHarmSumC_def, iteratedDeriv_const]
  | succ d ih =>
    let c : ℂ := ((N : ℂ) - (d : ℂ))⁻¹
    let L : ℂ → ℂ := fun s ↦ 1 - c * s
    have hL_an : AnalyticAt ℂ L 0 := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hP_an : AnalyticAt ℂ (keepAllProd N d) 0 := analyticAt_keepAllProd N d 0
    have hP0 : keepAllProd N d 0 = 1 := keepAllProd_zero N d
    have hL0 : L 0 = 1 := by simp [L]
    have hL_jet := linearFactor_jet c
    have hsucc : keepAllProd N (d + 1) = keepAllProd N d * L := by
      ext s
      simp only [keepAllProd, Finset.prod_range_succ, Pi.mul_apply, L, c, div_eq_mul_inv]
      ring
    have hc_cast : c = (((N : ℝ) - (d : ℝ))⁻¹ : ℂ) := by
      simp [c]
    rw [hsucc]
    refine ⟨?_, ?_, ?_⟩
    · rw [deriv_mul hP_an.differentiableAt hL_an.differentiableAt, ih.1, hL_jet.1, hP0, hL0,
        keepAllHarmSumA_def N (d + 1), Finset.sum_range_succ, ← keepAllHarmSumA_def N d, hc_cast]
      push_cast
      ring
    · rw [iteratedDeriv_mul (n := 2) hP_an.contDiffAt hL_an.contDiffAt,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.choose_self,
        iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub]
      rw [ih.1, ih.2.1, hL_jet.1, hL_jet.2.1, hP0, hL0, keepAllHarmSumB_succ, hc_cast]
      push_cast
      ring
    · rw [iteratedDeriv_mul (n := 3) hP_an.contDiffAt hL_an.contDiffAt,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.choose_self,
        show (3 : ℕ).choose 2 = 3 by decide, iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub]
      rw [ih.1, ih.2.1, ih.2.2, hL_jet.1, hL_jet.2.1, hL_jet.2.2, hP0, hL0,
        keepAllHarmSumC_succ, hc_cast]
      push_cast
      ring

/-- Second derivative of `keepAllQ N d` at `s = 0`:
`iteratedDeriv 2 (keepAllQ N d) 0 = -2 * keepAllHarmSumB N d`. -/
theorem iteratedDeriv_two_keepAllQ_zero (N d : ℕ) :
    iteratedDeriv 2 (keepAllQ N d) 0 = -2 * (keepAllHarmSumB N d : ℂ) := by
  have heq : keepAllQ N d = fun s ↦ (1 : ℂ) + -(keepAllProd N d s) :=
    funext fun s ↦ by rw [keepAllQ_def, keepAllProd, sub_eq_add_neg]
  rw [heq, iteratedDeriv_const_add (by decide : 0 < 2),
    show (fun s ↦ -keepAllProd N d s) = -keepAllProd N d from rfl,
    iteratedDeriv_neg, (keepAllProd_jet_zero N d).2.1]
  ring

/-- Third derivative of `keepAllQ N d` at `s = 0`:
`iteratedDeriv 3 (keepAllQ N d) 0 = 6 * keepAllHarmSumC N d`. -/
theorem iteratedDeriv_three_keepAllQ_zero (N d : ℕ) :
    iteratedDeriv 3 (keepAllQ N d) 0 = 6 * (keepAllHarmSumC N d : ℂ) := by
  have heq : keepAllQ N d = fun s ↦ (1 : ℂ) + -(keepAllProd N d s) :=
    funext fun s ↦ by rw [keepAllQ_def, keepAllProd, sub_eq_add_neg]
  rw [heq, iteratedDeriv_const_add (by decide : 0 < 3),
    show (fun s ↦ -keepAllProd N d s) = -keepAllProd N d from rfl,
    iteratedDeriv_neg, (keepAllProd_jet_zero N d).2.2]
  ring

/-- **Exact simple-pole residue at $s = 0$** of `keepAllIntegrand N d` (`1 ≤ d ≤ N`):
$$-\mathrm{Res}_{s=0} G_N(s) = \frac{H_N}{A_N} + \frac{B_N}{A_N^2}.$$ -/
theorem neg_residue_keepAllIntegrand_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    -TauCeti.Contour.residue (keepAllIntegrand N d) 0 =
      (harmonic N : ℂ) / (keepAllHarmSumA N d : ℂ) +
        (keepAllHarmSumB N d : ℂ) / (keepAllHarmSumA N d : ℂ) ^ 2 := by
  have hA_ne : (keepAllHarmSumA N d : ℂ) ≠ 0 := by
    exact_mod_cast (keepAllHarmSumA_pos hd hdN).ne'
  have hQ' : deriv (keepAllQ N d) 0 ≠ 0 := by
    rwa [deriv_keepAllQ_zero]
  have hint : keepAllIntegrand N d =
      fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllQ N d s)⁻¹ := by
    ext s
    rw [keepAllIntegrand_def, keepAllPhi_def]
  rw [hint, Complex.neg_residue_riceKernel_mul_inv N (analyticAt_keepAllQ N d 0)
    (keepAllQ_zero N d) hQ', deriv_keepAllQ_zero, iteratedDeriv_two_keepAllQ_zero]
  field_simp [hA_ne]
  ring

/-- **Exact double-pole residue at $s = 0$** of
`(-1) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2` (`1 ≤ d ≤ N`), expressed via
`iteratedDeriv 3 (keepAllQ N d) 0`. -/
theorem neg_residue_riceKernel_mul_keepAllPhi_sq_zero_iteratedDeriv {N d : ℕ} (hd : 1 ≤ d)
    (hdN : d ≤ N) :
    -TauCeti.Contour.residue
        (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2) 0 =
      ((harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2) /
          (2 * (keepAllHarmSumA N d : ℂ) ^ 2) +
        2 * (harmonic N : ℂ) * (keepAllHarmSumB N d : ℂ) / (keepAllHarmSumA N d : ℂ) ^ 3 +
        (36 * (keepAllHarmSumB N d : ℂ) ^ 2 -
            4 * (keepAllHarmSumA N d : ℂ) * iteratedDeriv 3 (keepAllQ N d) 0) /
          (12 * (keepAllHarmSumA N d : ℂ) ^ 4) := by
  have hA_ne : (keepAllHarmSumA N d : ℂ) ≠ 0 := by
    exact_mod_cast (keepAllHarmSumA_pos hd hdN).ne'
  have hQ' : deriv (keepAllQ N d) 0 ≠ 0 := by
    rwa [deriv_keepAllQ_zero]
  have hrew : (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2) =
      fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * ((keepAllQ N d s) ^ 2)⁻¹ := by
    ext s
    rw [keepAllPhi_def, inv_pow]
  rw [hrew, Complex.neg_residue_riceKernel_mul_sq_inv N (analyticAt_keepAllQ N d 0)
    (keepAllQ_zero N d) hQ', deriv_keepAllQ_zero, iteratedDeriv_two_keepAllQ_zero]
  field_simp [hA_ne]
  ring

/-- **Exact double-pole residue at $s = 0$** of
`(-1) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2` (`1 ≤ d ≤ N`), expressed in
terms of `keepAllHarmSumA`, `keepAllHarmSumB`, and `keepAllHarmSumC`. -/
theorem neg_residue_riceKernel_mul_keepAllPhi_sq_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    -TauCeti.Contour.residue
        (fun s ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * (keepAllPhi N d s) ^ 2) 0 =
      ((harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2) /
          (2 * (keepAllHarmSumA N d : ℂ) ^ 2) +
        2 * (harmonic N : ℂ) * (keepAllHarmSumB N d : ℂ) / (keepAllHarmSumA N d : ℂ) ^ 3 +
        (3 * (keepAllHarmSumB N d : ℂ) ^ 2 -
            2 * (keepAllHarmSumA N d : ℂ) * (keepAllHarmSumC N d : ℂ)) /
          (keepAllHarmSumA N d : ℂ) ^ 4 := by
  have hA_ne : (keepAllHarmSumA N d : ℂ) ≠ 0 := by
    exact_mod_cast (keepAllHarmSumA_pos hd hdN).ne'
  rw [neg_residue_riceKernel_mul_keepAllPhi_sq_zero_iteratedDeriv hd hdN,
    iteratedDeriv_three_keepAllQ_zero]
  field_simp [hA_ne]
  ring

end Papers.arxiv_2607_01463
