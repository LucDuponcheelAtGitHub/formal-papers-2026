module

public import Mathlib.Probability.CDF
public import Papers.arxiv_2607_01463.GumbelLimit
public import Papers.arxiv_2607_01463.ProblemIExact
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Papers.arxiv_2607_01463.ProblemIIGumbel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gumbel.Transforms

/-!
# Problem I Quantitative Kolmogorov Rate and DNA Data Storage Coverage

Formalization of the quantitative Kolmogorov convergence rate (`\label{rem:rate}`) for Problem I
and the Section 6 DNA motif data storage coverage expectations (`Table \label{tab:dna}`) from
Doumas and Spektor (*Two Multi--Draw Coupon Collector models with different retention rules*,
`arXiv:2607.01463`):

1. **Quantitative Kolmogorov rate for Problem I (`\label{rem:rate}`)**: uniform $O(\log N / N)$
   Kolmogorov distance bound for the normalized keep-all completion time, proved via the $d = 1$
   identification with Problem II and stochastic domination couplings.
2. **DNA data storage motif coverage (`Section 6`, `Table \label{tab:dna}`)**: exact rational
   expectations $\mathbb{E}[T_{8,d}]$ for $d = 1, 2, 3, 4, 5, 6$ and the $> 4$-fold coverage
   reduction at $d = 4$ compared to $d = 1$.

## Main declarations

- **Problem I quantitative Kolmogorov rate**:
  `Papers.«arxiv-2607.01463».kolmogorov_dist_keepAllNormalizedLaw_isBigO`.
- **DNA data storage expectations ($N = 8$)**:
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_one`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_two`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_three`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_four`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_five`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_six`,
  `Papers.«arxiv-2607.01463».integral_keepAllTime_eight_four_lt_quarter_one`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 4 (`\label{rem:rate}`, lines 1680–1737): $O(\log N / N)$ Kolmogorov distance rate
    for the normalized Problem I completion time.
  - Section 6 (`Table \label{tab:dna}`, lines 1847–1857): exact expected read counts at $N = 8$
    for $d = 1, \dots, 6$.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2607_01463

private lemma one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < N))]
  have h3 : (3 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN)
  linarith [Real.exp_one_lt_d9]

private lemma preimage_keepAllNormalized_Iic {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (x : ℝ) :
    (fun ω ↦ ((keepAllTime N ω : ℝ) - (N : ℝ) / d * Real.log N) / ((N : ℝ) / d)) ⁻¹'
      Set.Iic x = {ω | (keepAllTime N ω : ℝ) ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x)} := by
  have hscale : (0 : ℝ) < (N : ℝ) / (d : ℝ) :=
    div_pos (by exact_mod_cast (hd.trans hdN)) (by exact_mod_cast hd)
  ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, div_le_iff₀ hscale]
  constructor <;> intro h <;> linarith

private lemma cdf_keepAllNormalizedLaw_eq_of_nonneg {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {x : ℝ} (hx : 0 ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x)) :
    ProbabilityTheory.cdf (keepAllNormalizedLaw N d) x =
      (drawProcessMeasure N d).real
        {ω | keepAllTime N ω ≤ ⌊(N : ℝ) / (d : ℝ) * (Real.log N + x)⌋₊} := by
  have := isProbabilityMeasure_keepAllNormalizedLaw hdN
  rw [cdf_eq_real, keepAllNormalizedLaw_def, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic, preimage_keepAllNormalized_Iic hd hdN x]
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, Nat.le_floor_iff hx]

private lemma cdf_keepAllNormalizedLaw_eq_zero_of_neg {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    {x : ℝ} (hx : (N : ℝ) / (d : ℝ) * (Real.log N + x) < 0) :
    ProbabilityTheory.cdf (keepAllNormalizedLaw N d) x = 0 := by
  have := isProbabilityMeasure_keepAllNormalizedLaw hdN
  rw [cdf_eq_real, keepAllNormalizedLaw_def, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic, preimage_keepAllNormalized_Iic hd hdN x]
  have hemp : {ω : ℕ → Finset (Fin N) |
      (keepAllTime N ω : ℝ) ≤ (N : ℝ) / (d : ℝ) * (Real.log N + x)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [Nat.cast_nonneg (α := ℝ) (keepAllTime N ω)]
  simp [hemp]

/-! ### 1. Quantitative Kolmogorov Rate for Problem I (`\label{rem:rate}`) -/

private lemma finset_prod_one_sub {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, (1 - g i) = ∑ S ∈ s.powerset, (-1 : ℝ) ^ S.card * ∏ i ∈ S, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))),
      Finset.sum_image (fun T1 hT1 T2 hT2 heq ↦ by
        ext x; by_cases hxa : x = a
        · subst hxa
          exact iff_of_false (fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hT1) h))
            (fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hT2) h))
        · simpa [hxa] using Finset.ext_iff.mp heq x),
      sub_mul, one_mul, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun T hT ↦ ?_
    have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
    rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, pow_succ]; ring

private lemma sum_piFinset_prod_dep {α : Type*} (A : Finset α) (t : ℕ) (f : Fin t → α → ℝ) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin t ↦ A), ∏ k : Fin t, f k (σ k) =
      ∏ k : Fin t, ∑ B ∈ A, f k B := by
  induction t with
  | zero =>
    have h0 : Fintype.piFinset (fun _ : Fin 0 ↦ A) = {Fin.elim0} := by
      ext σ; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
    simp
  | succ t ih =>
    have hbij :
        ∑ σ ∈ Fintype.piFinset (fun _ : Fin (t + 1) ↦ A), ∏ k : Fin (t + 1), f k (σ k) =
          ∑ p ∈ A ×ˢ Fintype.piFinset (fun _ : Fin t ↦ A),
            f 0 p.1 * ∏ k : Fin t, f k.succ (p.2 k) :=
      Finset.sum_bij (M := ℝ) (fun σ _ ↦ (σ 0, fun k ↦ σ k.succ))
        (fun σ hσ ↦ Finset.mem_product.mpr ⟨(Fintype.mem_piFinset.mp hσ) 0,
          Fintype.mem_piFinset.mpr fun k ↦ (Fintype.mem_piFinset.mp hσ) k.succ⟩)
        (fun _ _ _ _ h ↦ funext fun k ↦
          Fin.cases (Prod.mk.inj h).1 (fun j ↦ congrFun (Prod.mk.inj h).2 j) k)
        (fun p hp ↦ ⟨Fin.cons (α := fun _ : Fin (t + 1) ↦ α) p.1 p.2,
          Fintype.mem_piFinset.mpr fun k ↦ Fin.cases (Finset.mem_product.mp hp).1
            ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) ·) k, by ext <;> simp⟩)
        (fun _ _ ↦ by simp [Fin.prod_univ_succ])
    rw [hbij, Finset.sum_product]; dsimp only; simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih (fun k ↦ f k.succ), Fin.prod_univ_succ]

private lemma card_drawFinset_superset {N d : ℕ} {J : Finset (Fin N)} (hJd : J.card ≤ d) :
    ((drawFinset N d).filter (fun B ↦ J ⊆ B)).card = (N - J.card).choose (d - J.card) := by
  have hbij : ((Finset.univ \ J).powersetCard (d - J.card)).card =
      ((drawFinset N d).filter (fun B ↦ J ⊆ B)).card := by
    refine Finset.card_bij (fun A _ ↦ J ∪ A) (fun A hA ↦ ?_) (fun A1 hA1 A2 hA2 heq ↦ ?_)
      (fun B hB ↦ ?_)
    · obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hdisj : Disjoint J A := Finset.disjoint_left.mpr fun x hxJ hxA ↦
        (Finset.mem_sdiff.mp (hAsub hxA)).2 hxJ
      rw [Finset.mem_filter, mem_drawFinset_iff, Finset.card_union_of_disjoint hdisj, hAcard]
      exact ⟨by omega, Finset.subset_union_left⟩
    · have hd1 : Disjoint J A1 := Finset.disjoint_left.mpr fun x hxJ hxA ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hA1).1 hxA)).2 hxJ
      have hd2 : Disjoint J A2 := Finset.disjoint_left.mpr fun x hxJ hxA ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hA2).1 hxA)).2 hxJ
      rw [← Finset.union_sdiff_cancel_left hd1, heq, Finset.union_sdiff_cancel_left hd2]
    · obtain ⟨hBd, hJB⟩ := Finset.mem_filter.mp hB; rw [mem_drawFinset_iff] at hBd
      exact ⟨B \ J, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
        by rw [Finset.card_sdiff_of_subset hJB, hBd]⟩, Finset.union_sdiff_of_subset hJB⟩
  rw [← hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ J),
    Finset.card_univ, Fintype.card_fin]

private lemma procSum_ind_biUnion_eq {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (t : ℕ) :
    ((N.choose d : ℝ) ^ t)⁻¹ * ∑ σ ∈ Fintype.piFinset (fun _ : Fin t ↦ drawFinset N d),
        (if Finset.univ.biUnion σ = Finset.univ then (1 : ℝ) else 0) =
      (drawProcessMeasure N d).real {ω | keepAllTime N ω ≤ t} := by
  rw [measureReal_keepAllTime_le hd hdN t]; have hind : ∀ σ : Fin t → Finset (Fin N),
      (if Finset.univ.biUnion σ = Finset.univ then (1 : ℝ) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          (-1 : ℝ) ^ S.card * ∏ k : Fin t, (if Disjoint S (σ k) then (1 : ℝ) else 0) := fun σ ↦ by
    have hprod : (if Finset.univ.biUnion σ = Finset.univ then (1 : ℝ) else 0) =
        ∏ i ∈ (Finset.univ : Finset (Fin N)),
          (1 - ∏ k : Fin t, (if i ∈ σ k then (0 : ℝ) else 1)) := by
      have hfac : ∀ i : Fin N, 1 - ∏ k : Fin t, (if i ∈ σ k then (0 : ℝ) else 1) =
          if i ∈ Finset.univ.biUnion σ then (1 : ℝ) else 0 := fun i ↦ by
        by_cases hi : i ∈ Finset.univ.biUnion σ
        · obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp hi
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, (Finset.prod_eq_zero_iff (M₀ := ℝ)).mpr
            ⟨k, Finset.mem_univ k, ite_eq_left_iff.mpr fun h ↦ absurd hik h⟩, sub_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, Finset.prod_eq_one fun k _ ↦
            ite_eq_right_iff.mpr fun hik ↦
              absurd (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hik⟩) hi, sub_self]
      simp_rw [hfac]; by_cases hu : Finset.univ.biUnion σ = Finset.univ
      · simp [hu]
      · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, i ∉ Finset.univ.biUnion σ := by
          by_contra hall; push Not at hall; apply hu; ext x; simp [hall x]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, (Finset.prod_eq_zero_iff (M₀ := ℝ)).mpr
          ⟨i₀, Finset.mem_univ i₀, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀⟩]
    rw [hprod, finset_prod_one_sub]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hdisj : Disjoint S (σ k)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdisj h, Finset.prod_eq_one fun i hi ↦
        ite_eq_right_iff.mpr fun hik ↦ absurd hik (Finset.disjoint_left.mp hdisj hi)]
    · obtain ⟨i₀, hi₀S, hi₀σ⟩ := Finset.not_disjoint_iff.mp hdisj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdisj, (Finset.prod_eq_zero_iff (M₀ := ℝ)).mpr
        ⟨i₀, hi₀S, ite_eq_left_iff.mpr fun h ↦ absurd hi₀σ h⟩]
  simp_rw [hind]; rw [Finset.sum_comm]
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset,
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin t ↦ drawFinset N d),
          (-1 : ℝ) ^ S.card * ∏ k : Fin t, (if Disjoint S (σ k) then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ S.card * ((N - S.card).choose d : ℝ) ^ t := fun S _ ↦ by
    rw [← Finset.mul_sum,
      sum_piFinset_prod_dep (A := drawFinset N d)
        (f := fun _ B ↦ if Disjoint S B then (1 : ℝ) else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 2
    have heq : (drawFinset N d).filter (Disjoint S) = (Finset.univ \ S).powersetCard d := by
      ext B; simp only [Finset.mem_filter, mem_drawFinset_iff, Finset.mem_powersetCard,
        Finset.subset_sdiff, Finset.subset_univ, true_and, and_comm, disjoint_comm]
    simp [Finset.sum_boole, heq, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  have hpart : (Finset.univ : Finset (Fin N)).powerset =
      (Finset.range (N + 1)).biUnion (fun r ↦ (Finset.univ : Finset (Fin N)).powersetCard r) := by
    ext S; exact ⟨fun _ ↦ Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin N))),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
      fun _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  rw [Finset.sum_congr rfl hinner, hpart, Finset.sum_biUnion (fun r1 _ r2 _ hne ↦
    Finset.disjoint_left.mpr fun S h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow]; ring

private lemma markov_kernel_dom_le {α β : Type*}
    (A : Finset α) (B : Finset β) (t : ℕ) (K : α → β → ℝ) (r c : ℝ)
    (hK_nn : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ K a b) (hK_row : ∀ a ∈ A, ∑ b ∈ B, K a b = r)
    (hK_col : ∀ b ∈ B, ∑ a ∈ A, K a b = c)
    (P : (Fin t → α) → Prop) (Q : (Fin t → β) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ σ ∈ Fintype.piFinset (fun _ : Fin t ↦ A),
      ∀ τ ∈ Fintype.piFinset (fun _ : Fin t ↦ B), (∀ k, K (σ k) (τ k) ≠ 0) → P σ → Q τ) :
    r ^ t * ∑ σ ∈ Fintype.piFinset (fun _ : Fin t ↦ A), (if P σ then (1 : ℝ) else 0) ≤
      c ^ t * ∑ τ ∈ Fintype.piFinset (fun _ : Fin t ↦ B), (if Q τ then (1 : ℝ) else 0) := by
  classical
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum
    (g := fun σ ↦ ∑ τ ∈ Fintype.piFinset (fun _ : Fin t ↦ B),
      (if Q τ then (1 : ℝ) else 0) * ∏ k : Fin t, K (σ k) (τ k)) fun σ hσ ↦ ?_).trans ?_
  · by_cases hP : P σ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h, mul_one,
        show r ^ t = ∑ τ ∈ Fintype.piFinset (fun _ : Fin t ↦ B), ∏ k : Fin t, K (σ k) (τ k) by
          rw [sum_piFinset_prod_dep, Finset.prod_congr rfl fun k _ ↦
            hK_row (σ k) (Fintype.mem_piFinset.mp hσ k), Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]]
      refine Finset.sum_le_sum fun τ hτ ↦ ?_
      by_cases h0 : ∏ k : Fin t, K (σ k) (τ k) = 0
      · simp [h0]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hPQ σ hσ τ hτ (fun k hk ↦
          h0 ((Finset.prod_eq_zero_iff (M₀ := ℝ)).mpr ⟨k, Finset.mem_univ k, hk⟩)) hP) h, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP, mul_zero]
      exact Finset.sum_nonneg fun τ hτ ↦ mul_nonneg (by split_ifs <;> norm_num)
        (Finset.prod_nonneg fun k _ ↦ hK_nn (σ k) (Fintype.mem_piFinset.mp hσ k)
          (τ k) (Fintype.mem_piFinset.mp hτ k))
  · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun τ hτ ↦ ?_
    rw [← Finset.mul_sum, sum_piFinset_prod_dep (f := fun k a ↦ K a (τ k)),
      Finset.prod_congr rfl fun k _ ↦ hK_col (τ k) (Fintype.mem_piFinset.mp hτ k),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private noncomputable def coverProb (N d t r : ℕ) : ℝ :=
  ((N.choose d : ℝ) ^ t)⁻¹ * ∑ σ ∈ Fintype.piFinset (fun _ : Fin t ↦ drawFinset N d),
    if (Finset.univ.filter (fun i : Fin N ↦ i.1 < r)) ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0

private lemma coverProb_zero {N d : ℕ} (hdN : d ≤ N) (t : ℕ) : coverProb N d t 0 = 1 := by
  simp only [coverProb, Nat.not_lt_zero, Finset.filter_false, Finset.empty_subset, ↓reduceIte]
  rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, card_drawFinset,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
    inv_mul_cancel₀ (pow_ne_zero t (Nat.cast_ne_zero.mpr (Nat.choose_pos hdN).ne'))]

private lemma coverProb_self {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (t : ℕ) :
    coverProb N d t N = (drawProcessMeasure N d).real {ω | keepAllTime N ω ≤ t} := by
  rw [← procSum_ind_biUnion_eq hd hdN t]; simp only [coverProb]
  have huniv : Finset.univ.filter (fun i : Fin N ↦ i.1 < N) = Finset.univ := by ext i; simp
  simp only [huniv, Finset.univ_subset_iff]

private lemma choose_succ_div_eq {M d : ℕ} (hdM : d ≤ M) :
    (M.choose d : ℝ) / ((M + 1).choose d : ℝ) = 1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ) := by
  have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := (by exact_mod_cast Nat.succ_pos M)
  have hch_ne : ((M + 1).choose d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hdM.trans (Nat.le_succ M))).ne'
  have hnat : (M + 1) * M.choose d = (M + 1 - d) * (M + 1).choose d := by
    have h1 := Nat.choose_succ_right_eq (M + 1) d; have h2 := Nat.choose_succ_right_eq M d
    rw [Nat.choose_succ_succ M d] at h1; nlinarith [show d + 1 + (M - d) = M + 1 by omega]
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hcast
  rw [Nat.cast_sub (by omega : d ≤ M + 1)] at hcast; push_cast at hcast
  rw [div_eq_iff hch_ne]; push_cast; field_simp [hM1_pos.ne']; linarith

private lemma coverProb_succ_eq {M d t r : ℕ} (hdM : d ≤ M) (hr : r ≤ M) :
    coverProb (M + 1) d t r = coverProb (M + 1) d t (r + 1) +
      (1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ t * coverProb M d t r := by
  classical
  have hch1_pos : (0 : ℝ) < (M + 1).choose d :=
    (by exact_mod_cast Nat.choose_pos (hdM.trans (Nat.le_succ M)))
  have hch0_pos : (0 : ℝ) < M.choose d := (by exact_mod_cast Nat.choose_pos hdM)
  let p : Fin (M + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  let emb : Fin M ↪ Fin (M + 1) := ⟨p.succAbove, fun _ _ h ↦ Fin.succAbove_right_injective h⟩
  have hemb_lt : ∀ j : Fin M, (emb j).1 < r ↔ j.1 < r := fun j ↦ by
    change (p.succAbove j).1 < r ↔ j.1 < r; by_cases hjp : j.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt p j hjp]; exact iff_of_true hjp hjp
    · rw [Fin.succAbove_of_le_castSucc p j (le_of_not_gt hjp), Fin.val_succ]
      simp only [Fin.lt_def, Fin.val_castSucc, p] at hjp
      exact iff_of_false (by omega) (by omega)
  let P := Fintype.piFinset (fun _ : Fin t ↦ drawFinset (M + 1) d)
  let Sr := Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 < r)
  let Sr1 := Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 < r + 1)
  have hSr1_eq : Sr1 = insert p Sr := by
    ext i; simp only [Sr1, Sr, p, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hsplit : ∑ σ ∈ P, (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) =
      ∑ σ ∈ P, (if Sr1 ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) +
        ∑ σ ∈ P.filter (fun σ ↦ p ∉ Finset.univ.biUnion σ),
          (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) := by
    calc ∑ σ ∈ P, (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0)
        = ∑ σ ∈ P.filter (fun σ ↦ p ∈ Finset.univ.biUnion σ),
            (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) +
          ∑ σ ∈ P.filter (fun σ ↦ p ∉ Finset.univ.biUnion σ),
            (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) :=
          (Finset.sum_filter_add_sum_filter_not P (fun σ ↦ p ∈ Finset.univ.biUnion σ) _).symm
      _ = ∑ σ ∈ P.filter (fun σ ↦ p ∈ Finset.univ.biUnion σ),
            (if Sr1 ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) +
          ∑ σ ∈ P.filter (fun σ ↦ p ∉ Finset.univ.biUnion σ),
            (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) := by
          congr 1; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          simp only [hSr1_eq, Finset.insert_subset_iff, (Finset.mem_filter.mp hσ).2, true_and]
      _ = ∑ σ ∈ P, (if Sr1 ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) +
          ∑ σ ∈ P.filter (fun σ ↦ p ∉ Finset.univ.biUnion σ),
            (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) := by
          congr 1
          have hzero : ∑ σ ∈ P.filter (fun σ ↦ p ∉ Finset.univ.biUnion σ),
              (if Sr1 ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun σ hσ ↦ by
              simp only [hSr1_eq, Finset.insert_subset_iff, (Finset.mem_filter.mp hσ).2, false_and,
                ↓reduceIte]
          rw [← Finset.sum_filter_add_sum_filter_not P (fun σ ↦ p ∈ Finset.univ.biUnion σ) _,
            hzero, add_zero]
  have hbij : ∑ σ ∈ P.filter (fun σ ↦ p ∉ Finset.univ.biUnion σ),
        (if Sr ⊆ Finset.univ.biUnion σ then (1 : ℝ) else 0) =
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin t ↦ drawFinset M d),
        (if (Finset.univ.filter (fun j : Fin M ↦ j.1 < r)) ⊆ Finset.univ.biUnion τ
          then (1 : ℝ) else 0) := by
    refine (Finset.sum_bij (M := ℝ)
      (fun (τ : Fin t → Finset (Fin M)) _ (k : Fin t) ↦ (τ k).map emb) ?_ ?_ ?_ ?_).symm
    · intro τ hτ; rw [Fintype.mem_piFinset] at hτ
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, fun h ↦ ?_⟩
      · rw [mem_drawFinset_iff, Finset.card_map]; exact (mem_drawFinset_iff M d _).mp (hτ k)
      · obtain ⟨k, _, hm⟩ := Finset.mem_biUnion.mp h; obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hm
        exact Fin.succAbove_ne p x hx
    · intro _ _ _ _ h; ext k j
      simpa using (Finset.mem_map' emb).symm.trans
        ((Finset.ext_iff.mp (congrFun h k) (emb j)).trans (Finset.mem_map' emb))
    · intro σ hσ; obtain ⟨hσP, hnp⟩ := Finset.mem_filter.mp hσ; rw [Fintype.mem_piFinset] at hσP
      have hmap : ∀ k : Fin t, ((σ k).preimage emb emb.injective.injOn).map emb = σ k := fun k ↦ by
        ext x; simp only [Finset.mem_map]
        exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ (Finset.mem_preimage.mp hj), fun hx ↦ by
          obtain ⟨j, hj⟩ : ∃ j, p.succAbove j = x := Fin.exists_succAbove_eq
            (fun hxp ↦ hnp (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxp ▸ hx⟩))
          exact ⟨j, Finset.mem_preimage.mpr (by change p.succAbove j ∈ σ k; rwa [hj]), hj⟩⟩
      refine ⟨fun k ↦ (σ k).preimage emb emb.injective.injOn,
        Fintype.mem_piFinset.mpr fun k ↦ ?_, funext hmap⟩
      rw [mem_drawFinset_iff, ← Finset.card_map emb, hmap k]
      exact (mem_drawFinset_iff (M + 1) d _).mp (hσP k)
    · intro τ _; refine if_congr ?_ rfl rfl
      exact ⟨fun h x hx ↦ by
        have hxp : x ≠ p := fun hxp ↦ by
          have := (Finset.mem_filter.mp hx).2; have := congrArg Fin.val hxp
          simp [p] at this; omega
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxp
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (hemb_lt j).mp (Finset.mem_filter.mp hx).2⟩))
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_map_of_mem emb hk⟩,
        fun h j hj ↦ by
        obtain ⟨k, _, hm⟩ := Finset.mem_biUnion.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (emb j), (hemb_lt j).mpr (Finset.mem_filter.mp hj).2⟩))
        obtain ⟨i, hi, hieq⟩ := Finset.mem_map.mp hm
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (emb.injective hieq) ▸ hi⟩⟩
  simp only [coverProb]; rw [hsplit, hbij, mul_add]; congr 1
  rw [← choose_succ_div_eq hdM, div_pow]; field_simp [hch1_pos.ne', hch0_pos.ne']

private lemma coverProb_le_pred {M d t r : ℕ} (_hd : 1 ≤ d) (hdM : d ≤ M) (_hr : r ≤ M) :
    coverProb (M + 1) d t r ≤ coverProb M d t r := by
  classical
  have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := (by exact_mod_cast Nat.succ_pos M)
  let emb : Fin M ↪ Fin (M + 1) := ⟨Fin.castSucc, fun _ _ h ↦ @Fin.castSucc_injective M _ _ h⟩
  have hnlast_map : ∀ S : Finset (Fin M), Fin.last M ∉ S.map emb := fun S h ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h; have := x.2
    change Fin.castSucc x = Fin.last M at hx; simp [Fin.ext_iff] at hx; omega
  let K : Finset (Fin M) → Finset (Fin (M + 1)) → ℝ := fun B' B ↦
    if B = B'.map emb then 1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ)
    else if Fin.last M ∈ B ∧ B.erase (Fin.last M) ⊆ B'.map emb
      then 1 / ((M + 1 : ℕ) : ℝ) else 0
  have hK_row : ∀ B' ∈ drawFinset M d, ∑ B ∈ drawFinset (M + 1) d, K B' B = 1 := fun B' hB' ↦ by
    have hB'c : B'.card = d := (mem_drawFinset_iff M d B').mp hB'
    have hmap_mem : B'.map emb ∈ drawFinset (M + 1) d :=
      (mem_drawFinset_iff (M + 1) d _).mpr ((Finset.card_map emb).trans hB'c)
    let insSet := B'.image (fun x : Fin M ↦ insert (Fin.last M) ((B'.erase x).map emb))
    have hins_sub : insSet ⊆ drawFinset (M + 1) d := fun B hB ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
      rw [mem_drawFinset_iff, Finset.card_insert_of_notMem (hnlast_map _), Finset.card_map,
        Finset.card_erase_of_mem hx, hB'c]; omega
    have hins_card : insSet.card = d := by
      rw [Finset.card_image_of_injOn, hB'c]; intro x1 _ x2 hx2 heq
      have h1 := congrArg (fun S : Finset (Fin (M + 1)) ↦ S.erase (Fin.last M)) heq
      simp only [Finset.erase_insert (hnlast_map _)] at h1; by_contra hne
      have : x2 ∈ B'.erase x1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hx2⟩
      rw [Finset.map_injective emb h1] at this; exact (Finset.mem_erase.mp this).1 rfl
    have hsub' : insSet ⊆ (drawFinset (M + 1) d).erase (B'.map emb) := fun B hB ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
        exact hnlast_map B' (heq ▸ Finset.mem_insert_self _ _), hins_sub hB⟩
    have hrest :
        ∑ B ∈ (drawFinset (M + 1) d).erase (B'.map emb), K B' B = ∑ B ∈ insSet, K B' B := by
      rw [← Finset.sum_subset hsub']; intro B hB hnins
      obtain ⟨hne_map, hBd⟩ := Finset.mem_erase.mp hB
      simp only [K, hne_map, ↓reduceIte, ite_eq_right_iff]
      rintro ⟨hlast, hsub⟩; exfalso; apply hnins
      let A := B'.filter (fun x ↦ emb x ∈ B.erase (Fin.last M))
      have hAmap : A.map emb = B.erase (Fin.last M) := by
        ext y; simp only [A, Finset.mem_map, Finset.mem_filter]
        exact ⟨fun ⟨x, ⟨_, hxB⟩, hxy⟩ ↦ hxy ▸ hxB, fun hy ↦ by
          obtain ⟨x, hxB', hxy⟩ := Finset.mem_map.mp (hsub hy); exact ⟨x, ⟨hxB', hxy ▸ hy⟩, hxy⟩⟩
      have hAc : A.card = d - 1 := by
        rw [← Finset.card_map emb, hAmap, Finset.card_erase_of_mem hlast,
          (mem_drawFinset_iff (M + 1) d B).mp hBd]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hB'c, hAc]; omega :
          (B' \ A).card = 1)
      have hAer : B'.erase x = A := by
        rw [← Finset.sdiff_singleton_eq_erase, ← hx,
          Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)]
      exact Finset.mem_image.mpr ⟨x, (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1,
        by rw [hAer, hAmap, Finset.insert_erase hlast]⟩
    have hK_ins : ∑ B ∈ insSet, K B' B = (d : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1 / ((M + 1 : ℕ) : ℝ)) (fun B hB ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
        have hne : insert (Fin.last M) ((B'.erase x).map emb) ≠ B'.map emb := fun h ↦
          hnlast_map B' (h ▸ Finset.mem_insert_self _ _)
        simp only [K, hne, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert (hnlast_map _),
          true_and, Finset.map_subset_map, Finset.erase_subset]),
        Finset.sum_const, hins_card, nsmul_eq_mul]; ring
    rw [← Finset.add_sum_erase _ _ hmap_mem, hrest, hK_ins,
      show K B' (B'.map emb) = 1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ) by simp [K]]; ring
  have hK_col : ∀ B ∈ drawFinset (M + 1) d,
      ∑ B' ∈ drawFinset M d, K B' B = 1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ) := fun B hB ↦ by
    have hBc : B.card = d := (mem_drawFinset_iff (M + 1) d B).mp hB
    by_cases hlast : Fin.last M ∈ B
    · have hsubM : ∀ x ∈ B.erase (Fin.last M), x.1 < M := fun x hx ↦ by
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hx; have := x.2; simp [Fin.ext_iff] at hne; omega
      let A0 : Finset (Fin M) := (B.erase (Fin.last M)).preimage Fin.castSucc
        (fun _ _ _ _ h ↦ @Fin.castSucc_injective M _ _ h)
      have hA0_map : A0.map emb = B.erase (Fin.last M) := by
        ext y; simp only [A0, emb, Finset.mem_map]
        exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ (Finset.mem_preimage.mp hj),
          fun hy ↦ ⟨⟨y.1, hsubM y hy⟩, Finset.mem_preimage.mpr hy, rfl⟩⟩
      have hA0c : A0.card = d - 1 := by
        rw [← Finset.card_map emb, hA0_map, Finset.card_erase_of_mem hlast, hBc]
      let supSet := (Finset.univ \ A0).image (fun y : Fin M ↦ insert y A0)
      have hsup_sub : supSet ⊆ drawFinset M d := fun B' hB' ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB'
        rw [mem_drawFinset_iff, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy).2, hA0c]
        omega
      have hsup_card : supSet.card = M + 1 - d := by
        rw [Finset.card_image_of_injOn, Finset.card_sdiff_of_subset (Finset.subset_univ A0),
          Finset.card_univ, Fintype.card_fin, hA0c]
        · omega
        · intro y1 hy1 y2 _ heq; dsimp only at heq
          exact (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self y1 A0)).resolve_right
            (fun h ↦ absurd h (Finset.mem_sdiff.mp hy1).2)
      rw [← Finset.sum_subset hsup_sub]
      · rw [Finset.sum_congr rfl (g := fun _ ↦ 1 / ((M + 1 : ℕ) : ℝ)) (fun B' hB' ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB'
          have hne : B ≠ (insert y A0).map emb := fun h ↦ hnlast_map _ (h ▸ hlast)
          simp only [K, hne, ↓reduceIte, hlast, ← hA0_map, Finset.map_subset_map,
            Finset.subset_insert, and_self]), Finset.sum_const, hsup_card, nsmul_eq_mul,
          Nat.cast_sub (by omega : d ≤ M + 1)]; push_cast; field_simp [hM1_pos.ne']
      · intro B' hB' hnsup; have hne : B ≠ B'.map emb := fun h ↦ hnlast_map _ (h ▸ hlast)
        simp only [K, hne, ↓reduceIte, hlast, ← hA0_map, Finset.map_subset_map, true_and,
          ite_eq_right_iff]; intro hA0B'; exfalso; apply hnsup
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset hA0B', (mem_drawFinset_iff M d B').mp hB', hA0c]; omega :
            (B' \ A0).card = 1)
        refine Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2⟩, ?_⟩
        ext z; simp only [Finset.mem_insert]
        exact ⟨fun hz ↦ hz.elim (fun h ↦ h ▸ (Finset.mem_sdiff.mp
          (hy ▸ Finset.mem_singleton_self y)).1) (fun h ↦ hA0B' h), fun hz ↦ by
          by_cases hzy : z = y
          · exact Or.inl hzy
          · right; by_contra hzA0; have : z ∈ B' \ A0 := Finset.mem_sdiff.mpr ⟨hz, hzA0⟩
            rw [hy, Finset.mem_singleton] at this; exact hzy this⟩
    · have hsubM : ∀ x ∈ B, x.1 < M := fun x hx ↦ by
        have hne : x ≠ Fin.last M := fun h ↦ hlast (h ▸ hx)
        have := x.2; simp [Fin.ext_iff] at hne; omega
      let B0 : Finset (Fin M) := B.preimage Fin.castSucc
        (fun _ _ _ _ h ↦ @Fin.castSucc_injective M _ _ h)
      have hB0_map : B0.map emb = B := by
        ext y; simp only [B0, emb, Finset.mem_map]
        exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ (Finset.mem_preimage.mp hj),
          fun hy ↦ ⟨⟨y.1, hsubM y hy⟩, Finset.mem_preimage.mpr hy, rfl⟩⟩
      have hB0_mem : B0 ∈ drawFinset M d :=
        (mem_drawFinset_iff M d B0).mpr (by rw [← Finset.card_map emb, hB0_map, hBc])
      rw [← Finset.add_sum_erase _ _ hB0_mem, Finset.sum_eq_zero (fun B' hB' ↦ by
        have hne : B ≠ B'.map emb := fun h ↦ (Finset.mem_erase.mp hB').1
          (Finset.map_injective emb (hB0_map.trans h)).symm
        simp [K, hne, hlast]), add_zero]; simp [K, hB0_map]
  have hstep := markov_kernel_dom_le (drawFinset (M + 1) d) (drawFinset M d) t
    (fun B B' ↦ K B' B) (1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ)) 1
    (fun _ _ _ _ ↦ by
      simp only [K]; split_ifs
      · exact sub_nonneg.mpr
          ((div_le_one hM1_pos).mpr (by exact_mod_cast hdM.trans (Nat.le_succ M)))
      · positivity
      · exact le_rfl) hK_col hK_row
    (fun σ ↦ (Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 < r)) ⊆ Finset.univ.biUnion σ)
    (fun τ ↦ (Finset.univ.filter (fun j : Fin M ↦ j.1 < r)) ⊆ Finset.univ.biUnion τ)
    fun σ _ τ _ hne hsub j hj ↦ by
      have hsub_k : ∀ k : Fin t, σ k ⊆ insert (Fin.last M) ((τ k).map emb) := fun k ↦ by
        have hk := hne k; simp only [K] at hk; split_ifs at hk with heq hcond
        · rw [heq]; exact Finset.subset_insert _ _
        · intro x hx; by_cases hxl : x = Fin.last M
          · simp [hxl]
          · exact Finset.mem_insert_of_mem (hcond.2 (Finset.mem_erase.mpr ⟨hxl, hx⟩))
        · exact absurd rfl hk
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (emb j), (Finset.mem_filter.mp hj).2⟩))
      have hne_last : emb j ≠ Fin.last M := fun h ↦
        hnlast_map {j} (h ▸ Finset.mem_map_of_mem emb (Finset.mem_singleton_self j))
      obtain ⟨j', hj', heq'⟩ :=
        Finset.mem_map.mp ((Finset.mem_insert.mp (hsub_k k hk)).resolve_left hne_last)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (emb.injective heq') ▸ hj'⟩
  simp only [one_pow, one_mul] at hstep
  have hch1_pos : (0 : ℝ) < (M + 1).choose d :=
    (by exact_mod_cast Nat.choose_pos (hdM.trans (Nat.le_succ M)))
  have hch0_pos : (0 : ℝ) < M.choose d := (by exact_mod_cast Nat.choose_pos hdM)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hstep (by positivity))
  simp only [coverProb]; rw [← choose_succ_div_eq hdM, div_pow]
  field_simp [hch1_pos.ne', hch0_pos.ne']

private lemma measureReal_keepAllTime_le_one_sub_pow {N d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ N)
    (t : ℕ) :
    (drawProcessMeasure N d).real {ω | keepAllTime N ω ≤ t} ≤
      (1 - (1 - (d : ℝ) / (N : ℝ)) ^ t) ^ N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hdM : d ≤ M := (by omega)
  have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := (by exact_mod_cast Nat.succ_pos M)
  have hq_nn : 0 ≤ 1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ) :=
    sub_nonneg.mpr ((div_le_one hM1_pos).mpr (by exact_mod_cast (by omega : d ≤ M + 1)))
  have hq_le1 : 1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  rw [← coverProb_self hd (by omega) t]
  suffices h : ∀ r ≤ M + 1, coverProb (M + 1) d t r ≤
      (1 - (1 - (d : ℝ) / ((M + 1 : ℕ) : ℝ)) ^ t) ^ r from h (M + 1) le_rfl
  intro r hr; induction r with
  | zero => simp [coverProb_zero (by omega : d ≤ M + 1) t]
  | succ r ih =>
    have hrM : r ≤ M := Nat.lt_succ_iff.mp hr
    have heq := coverProb_succ_eq (t := t) hdM hrM
    have h1 := mul_le_mul_of_nonneg_left
      (coverProb_le_pred hd hdM hrM (t := t)) (pow_nonneg hq_nn t)
    have h2 := mul_le_mul_of_nonneg_left (ih (by omega))
      (sub_nonneg.mpr (pow_le_one₀ (n := t) hq_nn hq_le1))
    rw [pow_succ']; linarith

private lemma measureReal_keepAllTime_one_mul_le {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (t : ℕ) :
    (drawProcessMeasure N 1).real {ω | keepAllTime N ω ≤ d * t} ≤
      (drawProcessMeasure N d).real {ω | keepAllTime N ω ≤ t} := by
  classical
  have hN1 : 1 ≤ N := hd.trans hdN
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  have hch_pos : (0 : ℝ) < N.choose d := (by exact_mod_cast Nat.choose_pos hdN)
  rw [← procSum_ind_biUnion_eq le_rfl hN1 (d * t), ← procSum_ind_biUnion_eq hd hdN t,
    Nat.choose_one_right]
  let e : Fin t × Fin d ≃ Fin (d * t) := (Equiv.prodComm (Fin t) (Fin d)).trans finProdFinEquiv
  have hreindex : ∑ τ ∈ Fintype.piFinset (fun _ : Fin (d * t) ↦ drawFinset N 1),
        (if Finset.univ.biUnion τ = Finset.univ then (1 : ℝ) else 0) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin t ↦ (Finset.univ : Finset (Fin d → Fin N))),
        (if Finset.univ.biUnion (fun k ↦ Finset.univ.image (w k)) = Finset.univ
          then (1 : ℝ) else 0) :=
    (Finset.sum_bij (M := ℝ) (fun (w : Fin t → Fin d → Fin N) _ (m : Fin (d * t)) ↦
      ({w (e.symm m).1 (e.symm m).2} : Finset (Fin N)))
      (fun w _ ↦ Fintype.mem_piFinset.mpr fun m ↦ by simp)
      (fun w1 _ w2 _ h ↦ funext fun k ↦ funext fun j ↦ Finset.singleton_inj.mp
        (by simpa only [Equiv.symm_apply_apply] using congrFun h (e (k, j))))
      (fun τ hτ ↦ by
        rw [Fintype.mem_piFinset] at hτ; choose u hu using fun m : Fin (d * t) ↦
          Finset.card_eq_one.mp ((mem_drawFinset_iff N 1 _).mp (hτ m))
        exact ⟨fun k j ↦ u (e (k, j)), Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _,
          by ext m; simp [hu m]⟩)
      (fun w _ ↦ by
        congr 2; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.mem_image]
        exact ⟨fun ⟨k, j, h⟩ ↦ ⟨e (k, j), by simpa using h.symm⟩,
          fun ⟨m, h⟩ ↦ ⟨(e.symm m).1, (e.symm m).2, h.symm⟩⟩)).symm
  let K : (Fin d → Fin N) → Finset (Fin N) → ℝ := fun v B ↦
    if Finset.univ.image v ⊆ B then
      (((N - (Finset.univ.image v).card).choose (d - (Finset.univ.image v).card) : ℝ))⁻¹ else 0
  have hK_row : ∀ v ∈ (Finset.univ : Finset (Fin d → Fin N)), ∑ B ∈ drawFinset N d, K v B = 1 :=
    fun v _ ↦ by
      have hcard_le : (Finset.univ.image v).card ≤ d :=
        Finset.card_image_le.trans_eq (Fintype.card_fin d)
      have hpos : (0 : ℝ) <
          ((N - (Finset.univ.image v).card).choose (d - (Finset.univ.image v).card) : ℝ) :=
        (by exact_mod_cast Nat.choose_pos (by omega : d - (Finset.univ.image v).card ≤
          N - (Finset.univ.image v).card))
      simp only [K]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_drawFinset_superset hcard_le, mul_inv_cancel₀ hpos.ne']
  have hK_col : ∀ B ∈ drawFinset N d,
      ∑ v ∈ (Finset.univ : Finset (Fin d → Fin N)), K v B = (N : ℝ) ^ d / (N.choose d : ℝ) := by
    obtain ⟨B₀, hB₀⟩ := (drawFinset_nonempty_iff N d).mpr hdN
    have hsym : ∀ B ∈ drawFinset N d,
        ∑ v : Fin d → Fin N, K v B = ∑ v : Fin d → Fin N, K v B₀ := fun B hB ↦ by
      have hBc : B.card = B₀.card := ((mem_drawFinset_iff N d B).mp hB).trans
        ((mem_drawFinset_iff N d B₀).mp hB₀).symm
      let pB : Fin N → Prop := fun x ↦ x ∈ B; let pB₀ : Fin N → Prop := fun x ↦ x ∈ B₀
      let eB : {x // pB x} ≃ {x // pB₀ x} := Fintype.equivOfCardEq (by simp [pB, pB₀, hBc])
      let eC : {x // ¬pB x} ≃ {x // ¬pB₀ x} := Fintype.equivOfCardEq (by simp [pB, pB₀, hBc])
      let perm : Equiv.Perm (Fin N) :=
        (Equiv.sumCompl pB).symm.trans ((Equiv.sumCongr eB eC).trans (Equiv.sumCompl pB₀))
      have hperm : ∀ x : Fin N, perm x ∈ B₀ ↔ x ∈ B := fun x ↦ by
        by_cases hx : x ∈ B
        · have hx' : pB x := hx
          have h1 : perm x = (eB ⟨x, hx'⟩ : Fin N) := by
            simp only [perm, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx',
              Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
          rw [h1]; exact iff_of_true (eB ⟨x, hx'⟩).2 hx
        · have hx' : ¬pB x := hx
          have h1 : perm x = (eC ⟨x, hx'⟩ : Fin N) := by
            simp only [perm, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx',
              Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
          rw [h1]; exact iff_of_false (eC ⟨x, hx'⟩).2 hx
      refine Fintype.sum_bijective (fun v : Fin d → Fin N ↦ perm ∘ v)
        ((Equiv.piCongrRight fun _ ↦ perm).bijective) _ _ fun v ↦ ?_
      have himg : (Finset.univ.image (perm ∘ v)).card = (Finset.univ.image v).card := by
        rw [← Finset.image_image, Finset.card_image_of_injective _ perm.injective]
      simp only [K, himg, Finset.image_subset_iff, Function.comp_apply, hperm]
    have htot : (N.choose d : ℝ) * ∑ v : Fin d → Fin N, K v B₀ = (N : ℝ) ^ d := by
      calc (N.choose d : ℝ) * ∑ v : Fin d → Fin N, K v B₀
          = ∑ B ∈ drawFinset N d, ∑ v : Fin d → Fin N, K v B := by
              rw [Finset.sum_congr rfl hsym, Finset.sum_const, card_drawFinset, nsmul_eq_mul]
        _ = ∑ v : Fin d → Fin N, ∑ B ∈ drawFinset N d, K v B := Finset.sum_comm
        _ = (N : ℝ) ^ d := by simp [fun v ↦ hK_row v (Finset.mem_univ v)]
    intro B hB; rw [hsym B hB, eq_div_iff hch_pos.ne', mul_comm]; exact htot
  rw [hreindex]
  have hstep := markov_kernel_dom_le (Finset.univ : Finset (Fin d → Fin N)) (drawFinset N d) t
    K 1 ((N : ℝ) ^ d / (N.choose d : ℝ))
    (fun _ _ _ _ ↦ by simp only [K]; split_ifs <;> positivity) hK_row hK_col
    (fun w ↦ Finset.univ.biUnion (fun k ↦ Finset.univ.image (w k)) = Finset.univ)
    (fun σ ↦ Finset.univ.biUnion σ = Finset.univ)
    fun w _ σ _ hne hw ↦ Finset.Subset.antisymm (Finset.subset_univ _)
      (hw ▸ Finset.biUnion_subset.mpr fun k _ ↦
        (by have hk := hne k; by_contra hns; simp [K, hns] at hk :
          Finset.univ.image (w k) ⊆ σ k).trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ k)))
  simp only [one_pow, one_mul] at hstep
  refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_
  rw [div_pow, ← pow_mul]; field_simp [hN_pos.ne', hch_pos.ne']

private lemma cdf_keepAllNormalizedLaw_one_eq {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ProbabilityTheory.cdf (keepAllNormalizedLaw N 1) x =
      ProbabilityTheory.cdf (leastCollectedNormalizedLaw N 1 (minLeastCollectedPicker N)) x := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (uniformDrawMeasure N 1) := fun _ ↦
    isProbabilityMeasure_uniformDrawMeasure hN
  have hae_card : ∀ᵐ ω ∂(drawProcessMeasure N 1), ∀ k : ℕ, (ω k).card = 1 := by
    rw [ae_all_iff]; intro k; have hemp : (drawFinset N 1).filter (fun S ↦ S.card ≠ 1) = ∅ := by
      ext S; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hS; simp [(mem_drawFinset_iff N 1 S).mp hS]
    have h0 : uniformDrawMeasure N 1 {S : Finset (Fin N) | S.card ≠ 1} = 0 := by
      rw [uniformDrawMeasure_def, Measure.uniformOfFinset_apply]; simp [hemp]
    rw [ae_iff, drawProcessMeasure_def]
    change (Measure.infinitePi fun _ ↦ uniformDrawMeasure N 1)
      ((fun ω : ℕ → Finset (Fin N) ↦ ω k) ⁻¹' {S | S.card ≠ 1}) = 0
    rw [← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformDrawMeasure N 1) (hμ := hprob) k, h0]
  have hae_eq : keepAllTime N =ᵐ[drawProcessMeasure N 1]
      leastCollectedTime N (minLeastCollectedPicker N) := by
    filter_upwards [hae_card] with ω hω
    have hset : ∀ k : ℕ, leastCollectedSet N (minLeastCollectedPicker N) ω k = collectedSet ω k :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hω k)
          have hS : (ω k).Nonempty := ⟨y, hy ▸ Finset.mem_singleton_self y⟩
          have hpick : minLeastCollectedPicker N
              (leastCollectedCounts N (minLeastCollectedPicker N) ω k) (ω k) hS = y :=
            Finset.mem_singleton.mp (hy ▸ (instIsLeastCollectedPickerMin N).mem _ _ hS)
          ext z; simp only [leastCollectedSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
            leastCollectedCounts_succ, leastCollectedStep_def, dite_eq_left hS, hpick,
            collectedSet_succ, Finset.mem_union]
          rw [hy, Finset.mem_singleton]; by_cases hzy : z = y
          · subst hzy; simp
          · simp only [Function.update_of_ne hzy _ _, hzy, or_false]
            simpa [leastCollectedSet_def] using Finset.ext_iff.mp ih z
    rw [keepAllTime_def, leastCollectedTime_def]; congr 1
    simp only [keepAllTimeENat_def, leastCollectedTimeENat_def, hset]
  rw [keepAllNormalizedLaw_def, leastCollectedNormalizedLaw_def]
  refine congrArg (ProbabilityTheory.cdf · x) (Measure.map_congr ?_)
  filter_upwards [hae_eq] with ω hω; simp [hω, cdConst_one]

/-- **Quantitative Kolmogorov rate for Problem I (`\label{rem:rate}`)**: for fixed `1 ≤ d`,
$$\sup_{x \in \mathbb{R}} \bigl|F_{\widetilde{T}_{N,d}}(x) - e^{-e^{-x}}\bigr|
  = O\Bigl(\frac{\log N}{N}\Bigr) \qquad (N \to \infty).$$ -/
theorem kolmogorov_dist_keepAllNormalizedLaw_isBigO {d : ℕ} (hd : 1 ≤ d) :
    (fun N : ℕ ↦ ⨆ x : ℝ, |ProbabilityTheory.cdf (keepAllNormalizedLaw N d) x -
      ProbabilityTheory.cdf (TauCeti.Probability.gumbelMeasure 0 1) x|) =O[atTop]
      fun N : ℕ ↦ Real.log N / (N : ℝ) := by
  obtain ⟨C1, hC1⟩ := Asymptotics.isBigO_iff.mp (kolmogorov_dist_leastCollectedNormalizedLaw_isBigO
    (d := 1) le_rfl (fun N ↦ minLeastCollectedPicker N))
  rw [Filter.eventually_atTop] at hC1; obtain ⟨N1, hN1⟩ := hC1
  let C1' := max C1 0; set CK : ℝ := max (4 * (d : ℝ) + 1) ((d : ℝ) + C1' + 1)
  rw [Asymptotics.isBigO_iff]; refine ⟨CK, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max 3 (2 * d ^ 2)) N1)] with N hN
  have hN3 : 3 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNd2 : 2 * d ^ 2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNN1 : N1 ≤ N := (le_max_right _ _).trans hN; have hd_le_d2 : d ≤ d ^ 2 := (by nlinarith)
  have hdN : d ≤ N := (by omega); have h2dN : 2 * d ≤ N := (by omega)
  have hN1_le : 1 ≤ N := (by omega)
  have hN_pos : (0 : ℝ) < N := (by exact_mod_cast (by omega : 0 < N))
  have hd_pos : (0 : ℝ) < d := (by exact_mod_cast hd)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
  have hlog_div_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _), Real.norm_of_nonneg hlog_div_nn]
  refine ciSup_le fun x ↦ ?_
  let μ := keepAllNormalizedLaw N d; let ν := TauCeti.Probability.gumbelMeasure 0 1
  have := isProbabilityMeasure_keepAllNormalizedLaw hdN
  have := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  by_cases hx_low : x ≤ -Real.log (N : ℝ)
  · have hF_zero : ProbabilityTheory.cdf μ x = 0 := by
      rcases lt_or_eq_of_le hx_low with hlt | rfl
      · exact cdf_keepAllNormalizedLaw_eq_zero_of_neg hd hdN
          (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      · rw [cdf_keepAllNormalizedLaw_eq_of_nonneg hd hdN (by simp), add_neg_cancel, mul_zero,
          Nat.floor_zero, measureReal_keepAllTime_le hd hdN 0]
        simp only [pow_zero, mul_one,
          show ∑ r ∈ Finset.range (N + 1), (-1 : ℝ) ^ r * (N.choose r : ℝ) = ((-1 : ℝ) + 1) ^ N by
            rw [add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm],
          neg_add_cancel, zero_pow (by omega : N ≠ 0)]
    have hG_low : ProbabilityTheory.cdf ν x ≤ Real.log (N : ℝ) / (N : ℝ) := by
      rw [cdf_gumbelMeasure_zero_one]
      have hN_le1 : (N : ℝ) ≤ Real.exp (-x) := by
        rw [← Real.exp_log hN_pos]; exact Real.exp_le_exp.mpr (by linarith)
      have hN_le : (N : ℝ) ≤ Real.exp (Real.exp (-x)) :=
        hN_le1.trans (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (-x)]))
      have hexp_le : Real.exp (-Real.exp (-x)) ≤ 1 / (N : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le hN_pos hN_le
      exact hexp_le.trans (div_le_div_of_nonneg_right hlog_ge1 hN_pos.le)
    rw [hF_zero, zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg ν x)]
    exact hG_low.trans (le_mul_of_one_le_left hlog_div_nn
      ((by linarith [hd_pos] : (1 : ℝ) ≤ 4 * (d : ℝ) + 1).trans (le_max_left _ _)))
  · push Not at hx_low
    have hscale_pos : 0 < (N : ℝ) / (d : ℝ) * (Real.log (N : ℝ) + x) :=
      mul_pos (by positivity) (by linarith)
    set t : ℕ := ⌊(N : ℝ) / (d : ℝ) * (Real.log (N : ℝ) + x)⌋₊
    have hF_eq : ProbabilityTheory.cdf μ x =
        (drawProcessMeasure N d).real {ω | keepAllTime N ω ≤ t} :=
      cdf_keepAllNormalizedLaw_eq_of_nonneg hd hdN hscale_pos.le
    have hlow_bound : ProbabilityTheory.cdf ν x - ProbabilityTheory.cdf μ x ≤
        ((d : ℝ) + C1' + 1) * (Real.log (N : ℝ) / (N : ℝ)) := by
      set x' : ℝ := x - (d : ℝ) / (N : ℝ)
      have hfloor_le : ⌊(N : ℝ) * (Real.log (N : ℝ) + x')⌋₊ ≤ d * t := by
        by_cases hneg : (N : ℝ) * (Real.log (N : ℝ) + x') < 0
        · rw [Nat.floor_of_nonpos hneg.le]; exact Nat.zero_le _
        · push Not at hneg
          have hmul := mul_lt_mul_of_pos_left
            (Nat.sub_one_lt_floor ((N : ℝ) / (d : ℝ) * (Real.log (N : ℝ) + x))) hd_pos
          have heq1 : (d : ℝ) * ((N : ℝ) / (d : ℝ) * (Real.log (N : ℝ) + x) - 1) =
              (N : ℝ) * (Real.log (N : ℝ) + x') := by
            simp only [x']; field_simp [hd_pos.ne', hN_pos.ne']; ring
          exact Nat.lt_succ_iff.mp ((Nat.floor_lt hneg).mpr (by push_cast; linarith))
      have hF1_le : ProbabilityTheory.cdf (keepAllNormalizedLaw N 1) x' ≤
          ProbabilityTheory.cdf μ x := by
        by_cases hneg : (N : ℝ) * (Real.log (N : ℝ) + x') < 0
        · rw [cdf_keepAllNormalizedLaw_eq_zero_of_neg le_rfl hN1_le (by simpa using hneg)]
          exact cdf_nonneg μ x
        · push Not at hneg
          have := isProbabilityMeasure_drawProcessMeasure (N := N) (d := 1) (by omega)
          rw [cdf_keepAllNormalizedLaw_eq_of_nonneg le_rfl hN1_le (by simpa using hneg),
            Nat.cast_one, div_one, hF_eq]
          exact (measureReal_mono (fun ω hω ↦ le_trans hω hfloor_le)
            (measure_ne_top _ _)).trans (measureReal_keepAllTime_one_mul_le hd hdN t)
      have hraw := hN1 N hNN1; rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _),
        Real.norm_of_nonneg hlog_div_nn] at hraw
      have hC1' := abs_le.mp ((by
        rw [cdf_keepAllNormalizedLaw_one_eq hN1_le x']; refine (le_ciSup (f := fun y : ℝ ↦
          |ProbabilityTheory.cdf (leastCollectedNormalizedLaw N 1 (minLeastCollectedPicker N)) y -
            ProbabilityTheory.cdf ν y|) ⟨2, ?_⟩ x').trans
          (hraw.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) hlog_div_nn))
        rintro _ ⟨y, rfl⟩
        exact abs_le.mpr ⟨by linarith [cdf_nonneg (leastCollectedNormalizedLaw N 1
          (minLeastCollectedPicker N)) y, cdf_le_one ν y],
          by linarith [cdf_le_one (leastCollectedNormalizedLaw N 1
            (minLeastCollectedPicker N)) y, cdf_nonneg ν y]⟩ :
        |ProbabilityTheory.cdf (keepAllNormalizedLaw N 1) x' - ProbabilityTheory.cdf ν x'| ≤
          C1' * (Real.log (N : ℝ) / (N : ℝ))))
      have hLip := abs_le.mp (abs_cdf_gumbelMeasure_sub_le x x')
      have hd_div : (d : ℝ) / (N : ℝ) ≤ (d : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) := by
        rw [div_le_iff₀ hN_pos, mul_div_assoc', div_mul_cancel₀ _ hN_pos.ne']
        exact le_mul_of_one_le_right hd_pos.le hlog_ge1
      simp only [x', sub_sub_cancel, abs_of_pos (div_pos hd_pos hN_pos)] at hLip hC1' hF1_le
      dsimp only [ν] at hC1' ⊢; linarith [hLip.2, hC1'.1, hF1_le, hd_div, hlog_div_nn]
    have hup_bound : ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x ≤
        (4 * (d : ℝ) + 1) * (Real.log (N : ℝ) / (N : ℝ)) := by
      by_cases hx_hi : Real.log (N : ℝ) ≤ x
      · have hexp_x : Real.exp (-x) ≤ 1 / (N : ℝ) := by
          rw [one_div, ← Real.exp_log hN_pos, ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by linarith)
        have hG_hi : 1 - Real.log (N : ℝ) / (N : ℝ) ≤ ProbabilityTheory.cdf ν x := by
          rw [cdf_gumbelMeasure_zero_one]
          linarith [Real.add_one_le_exp (-Real.exp (-x)),
            div_le_div_of_nonneg_right hlog_ge1 hN_pos.le]
        linarith [cdf_le_one μ x, show 0 ≤ 4 * (d : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) by positivity]
      · push Not at hx_hi
        set y : ℝ := (d : ℝ) / (N : ℝ); have hy_pos : 0 < y := (by positivity)
        have hy_half : y ≤ 1 / 2 := by
          have : 2 * (d : ℝ) ≤ (N : ℝ) := (by exact_mod_cast h2dN)
          rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith
        have hlog1y : -y - 2 * y ^ 2 ≤ Real.log (1 - y) := by
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - y))
          rw [Real.log_inv] at hinv; have hdiv : y / (1 - y) ≤ y + 2 * y ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]
          have heq : (1 - y)⁻¹ - 1 = y / (1 - y) := by
            field_simp [(by linarith : 1 - y ≠ 0)]; ring
          linarith
        set ε : ℝ := 2 * (d : ℝ) * (Real.log (N : ℝ) + x) / (N : ℝ)
        have hε_nn : 0 ≤ ε := div_nonneg (mul_nonneg (by positivity) (by linarith)) hN_pos.le
        have hε_le : ε ≤ 4 * (d : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) := by
          simp only [ε, ← mul_div_assoc]; rw [div_le_div_iff₀ hN_pos hN_pos]
          nlinarith [mul_pos hd_pos hN_pos]
        have hpow_ge : (N : ℝ)⁻¹ * Real.exp (-x - ε) ≤ (1 - y) ^ t := by
          rw [show (1 - y) ^ t = Real.exp ((t : ℝ) * Real.log (1 - y)) by
            rw [Real.exp_nat_mul, Real.exp_log (by linarith)],
            show (N : ℝ)⁻¹ * Real.exp (-x - ε) = Real.exp (-Real.log (N : ℝ) - x - ε) by
            rw [show -Real.log (N : ℝ) - x - ε = (-Real.log (N : ℝ)) + (-x - ε) by ring,
              Real.exp_add, Real.exp_neg, Real.exp_log hN_pos], Real.exp_le_exp]
          have hty : (t : ℝ) * y ≤ Real.log (N : ℝ) + x :=
            (mul_le_mul_of_nonneg_right (Nat.floor_le hscale_pos.le) hy_pos.le).trans_eq
              (by simp only [y]; field_simp [hd_pos.ne', hN_pos.ne'])
          have hty2 : 2 * (t : ℝ) * y ^ 2 ≤ ε := by
            rw [show 2 * (t : ℝ) * y ^ 2 = 2 * y * ((t : ℝ) * y) by ring,
              show ε = 2 * y * (Real.log (N : ℝ) + x) by simp only [ε, y]; ring]
            exact mul_le_mul_of_nonneg_left hty (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) t]
        have hF_le_G : ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf ν (x + ε) := by
          rw [hF_eq, cdf_gumbelMeasure_zero_one]
          refine (measureReal_keepAllTime_le_one_sub_pow hd h2dN t).trans ?_
          have hN_pow_ge : Real.exp (-(x + ε)) ≤ (N : ℝ) * (1 - y) ^ t := by
            rw [show -(x + ε) = -x - ε by ring]
            have := mul_le_mul_of_nonneg_left hpow_ge hN_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at this
          calc (1 - (1 - y) ^ t) ^ N ≤ (Real.exp (-(1 - y) ^ t)) ^ N :=
                pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
                  (by linarith [Real.add_one_le_exp (-(1 - y) ^ t)]) N
            _ = Real.exp (-((N : ℝ) * (1 - y) ^ t)) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-Real.exp (-(x + ε))) := Real.exp_le_exp.mpr (by linarith)
        have hLip := abs_le.mp (abs_cdf_gumbelMeasure_sub_le (x + ε) x)
        simp only [add_sub_cancel_left] at hLip; rw [abs_of_nonneg hε_nn] at hLip
        linarith [hLip.2, hlog_div_nn]
    rw [abs_le]; exact ⟨by nlinarith [le_max_right (4 * (d : ℝ) + 1) ((d : ℝ) + C1' + 1)],
      by nlinarith [le_max_left (4 * (d : ℝ) + 1) ((d : ℝ) + C1' + 1)]⟩

/-! ### 2. DNA Data Storage Motif Coverage (`Section 6`, `Table \label{tab:dna}`) -/

private lemma integral_keepAllTime_eight_aux {d : ℕ} (hd : 1 ≤ d) (hd8 : d ≤ 8) :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 d) = (Nat.choose 8 d : ℝ) *
      (Nat.choose 8 1 / ((Nat.choose 8 d : ℝ) - Nat.choose 7 d) -
       Nat.choose 8 2 / ((Nat.choose 8 d : ℝ) - Nat.choose 6 d) +
       Nat.choose 8 3 / ((Nat.choose 8 d : ℝ) - Nat.choose 5 d) -
       Nat.choose 8 4 / ((Nat.choose 8 d : ℝ) - Nat.choose 4 d) +
       Nat.choose 8 5 / ((Nat.choose 8 d : ℝ) - Nat.choose 3 d) -
       Nat.choose 8 6 / ((Nat.choose 8 d : ℝ) - Nat.choose 2 d) +
       Nat.choose 8 7 / ((Nat.choose 8 d : ℝ) - Nat.choose 1 d) -
       Nat.choose 8 8 / ((Nat.choose 8 d : ℝ) - Nat.choose 0 d)) := by
  rw [integral_keepAllTime hd hd8, Finset.sum_Icc_succ_top (by decide : 1 ≤ 8),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 7), Finset.sum_Icc_succ_top (by decide : 1 ≤ 6),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 5), Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  push_cast; ring

/-- Exact expected number of reads $\mathbb{E}[T_{8,1}] = 8 H_8 = \frac{761}{35}$ for a library of
$N = 8$ motifs with $d = 1$ motif per symbol (`Section 6`, `Table \label{tab:dna}`). -/
theorem integral_keepAllTime_eight_one :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 1) = 761 / 35 := by
  rw [integral_keepAllTime_eight_aux (by omega) (by omega)]; norm_num [Nat.choose]

/-- Exact expected number of reads $\mathbb{E}[T_{8,2}] = \frac{1003423}{96525}$ for a library of
$N = 8$ motifs with $d = 2$ motifs per symbol (`Table \label{tab:dna}`). -/
theorem integral_keepAllTime_eight_two :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 2) = 1003423 / 96525 := by
  rw [integral_keepAllTime_eight_aux (by omega) (by omega)]; norm_num [Nat.choose]

/-- Exact expected number of reads $\mathbb{E}[T_{8,3}] = \frac{974651}{148005}$ for a library of
$N = 8$ motifs with $d = 3$ motifs per symbol (`Table \label{tab:dna}`). -/
theorem integral_keepAllTime_eight_three :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 3) = 974651 / 148005 := by
  rw [integral_keepAllTime_eight_aux (by omega) (by omega)]; norm_num [Nat.choose]

/-- Exact expected number of reads $\mathbb{E}[T_{8,4}] = \frac{45949}{9867}$ for the HelixWorks
motif library ($N = 8$, $d = 4$, `Section 6`, `Table \label{tab:dna}`). -/
theorem integral_keepAllTime_eight_four :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 4) = 45949 / 9867 := by
  rw [integral_keepAllTime_eight_aux (by omega) (by omega)]; norm_num [Nat.choose]

/-- Exact expected number of reads $\mathbb{E}[T_{8,5}] = \frac{951}{275}$ for a library of
$N = 8$ motifs with $d = 5$ motifs per symbol (`Table \label{tab:dna}`). -/
theorem integral_keepAllTime_eight_five :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 5) = 951 / 275 := by
  rw [integral_keepAllTime_eight_aux (by omega) (by omega)]; norm_num [Nat.choose]

/-- Exact expected number of reads $\mathbb{E}[T_{8,6}] = \frac{71}{27}$ for a library of
$N = 8$ motifs with $d = 6$ motifs per symbol (`Table \label{tab:dna}`). -/
theorem integral_keepAllTime_eight_six :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 6) = 71 / 27 := by
  rw [integral_keepAllTime_eight_aux (by omega) (by omega)]; norm_num [Nat.choose]

/-- At $N = 8$, using $d = 4$ motifs per symbol achieves a greater than $4$-fold reduction in
expected sequencing reads compared to the single-motif ($d = 1$) regime (`Section 6`). -/
theorem integral_keepAllTime_eight_four_lt_quarter_one :
    ∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 4) <
      (∫ ω, (keepAllTime 8 ω : ℝ) ∂(drawProcessMeasure 8 1)) / 4 := by
  rw [integral_keepAllTime_eight_four, integral_keepAllTime_eight_one]; norm_num

end Papers.arxiv_2607_01463
