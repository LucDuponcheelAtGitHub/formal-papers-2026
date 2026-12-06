module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30382.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Growth-Rate Proxy $\psi_f(n)$ and Level-Set Asymptotics

Formalization of Example 2.3, Proposition 2.4, and Lemma 2.8 of Borga and Dubach, *The longest
increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382`):
- Example 2.3: Mallows-like weights (`mallowsLike_growthSum_asymp_*`);
- Proposition 2.4: growth-rate proxy $\psi_f(n)$ (`growthSum_canonicalWeights_asymp_psiFn`,
  `convex_neg_log_imp_antitone_levelMeasure`, and tail bound `growthSum_canonicalWeights_tail_le`);
- Lemma 2.8: summability criterion for the $\sqrt{n}$ regime
  (`psiFn_isBigO_sqrt_iff_summable_sqrt`).
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

/-! ### Private General Helpers -/

private noncomputable def bucketSupp {n : ℕ} (θ : Fin n → ℝ) : Finset ℤ :=
  Finset.univ.image fun i : Fin n ↦ ⌊-Real.log (θ i)⌋

private lemma bucketCard_eq_zero_of_notMem_supp {n : ℕ} {θ : Fin n → ℝ} {k : ℤ}
    (hk : k ∉ bucketSupp θ) : bucketCard θ k = 0 := by
  rw [bucketCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun i hi ↦
    hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, mem_weightBucket_iff_floor.mp hi⟩)

private lemma sum_bucketSupp_eq_activeBuckets {n : ℕ} (θ : Fin n → ℝ) {α : Type*} [AddCommMonoid α]
    (g : ℕ → α) (hg0 : g 0 = 0) :
    ∑ k ∈ bucketSupp θ, g (bucketCard θ k) = ∑ k ∈ activeBuckets θ, g (bucketCard θ k) := by
  classical
  have h1 := Finset.sum_subset (f := fun k ↦ g (bucketCard θ k))
    (Finset.subset_union_left (s₁ := activeBuckets θ) (s₂ := bucketSupp θ))
    fun k _ hk ↦ by rw [bucketCard_eq_zero_of_notMem_activeBuckets hk, hg0]
  have h2 := Finset.sum_subset (f := fun k ↦ g (bucketCard θ k))
    (Finset.subset_union_right (s₁ := activeBuckets θ) (s₂ := bucketSupp θ))
    fun k _ hk ↦ by rw [bucketCard_eq_zero_of_notMem_supp hk, hg0]
  exact h2.trans h1.symm

private lemma growthSum_eq_sum_bucketSupp {n : ℕ} (θ : Fin n → ℝ) :
    growthSum θ = ∑ k ∈ bucketSupp θ, Real.sqrt (bucketCard θ k : ℝ) := by
  rw [growthSum_eq_sum_activeBuckets]
  exact (sum_bucketSupp_eq_activeBuckets θ (fun m ↦ Real.sqrt (m : ℝ)) (by simp)).symm

private lemma sum_bucketCard_bucketSupp {n : ℕ} (θ : Fin n → ℝ) :
    ∑ k ∈ bucketSupp θ, bucketCard θ k = n :=
  (sum_bucketSupp_eq_activeBuckets θ (fun m ↦ m) rfl).trans (sum_bucketCard_eq θ)

private lemma growthSum_eq_tsum_nat_of_nonneg {n : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 ≤ -Real.log (θ i)) :
    growthSum θ = ∑' k : ℕ, Real.sqrt (bucketCard θ (k : ℤ) : ℝ) := by
  classical
  have hnn : ∀ z ∈ bucketSupp θ, 0 ≤ z := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨i, -, rfl⟩; exact Int.floor_nonneg.mpr (hθ i)
  let A : Finset ℕ := (bucketSupp θ).image Int.toNat
  rw [growthSum_eq_sum_bucketSupp, tsum_eq_sum (s := A)]
  · exact (Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
      (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩; rwa [Int.toNat_of_nonneg (hnn z hz)])
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ ⟨z.toNat, Finset.mem_image.mpr ⟨z, hz, rfl⟩, Int.toNat_of_nonneg (hnn z hz)⟩)
      (fun _ _ ↦ rfl)).symm
  · intro k hk
    have hnot : (k : ℤ) ∉ bucketSupp θ := fun hm ↦
      hk (Finset.mem_image.mpr ⟨(k : ℤ), hm, Int.toNat_natCast k⟩)
    rw [bucketCard_eq_zero_of_notMem_supp hnot, Nat.cast_zero, Real.sqrt_zero]

private lemma sqrt_nat_le_self (m : ℕ) : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
    exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)

private lemma summable_ite_ge {g : ℕ → ℝ} (hg : Summable g) (N : ℕ) :
    Summable (fun k : ℕ ↦ if N ≤ k then g k else 0) :=
  (hg.indicator {k | N ≤ k}).congr fun k ↦ by simp [Set.indicator]

private lemma tsum_split_range {g : ℕ → ℝ} (hg : Summable g) (N : ℕ) :
    ∑' k : ℕ, g k = (∑ k ∈ Finset.range N, g k) + ∑' k : ℕ, if N ≤ k then g k else 0 := by
  have h1 : Summable (fun k : ℕ ↦ if k < N then g k else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
      simp [show ¬k < N from fun h ↦ hk (Finset.mem_range.mpr h)]
  have hpt : ∀ k, g k = (if k < N then g k else 0) + (if N ≤ k then g k else 0) := fun k ↦ by
    by_cases hk : k < N <;> simp [hk, show ¬k < N → N ≤ k by omega, show k < N → ¬N ≤ k by omega]
  rw [tsum_congr hpt, h1.tsum_add (summable_ite_ge hg N)]
  congr 1; rw [tsum_eq_sum (s := Finset.range N)]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  · intro k hk; simp [show ¬k < N from fun h ↦ hk (Finset.mem_range.mpr h)]

private lemma tsum_ite_split {g : ℕ → ℝ} (hg : Summable g) {a b : ℕ} (hab : a ≤ b) :
    (∑' k : ℕ, if a ≤ k then g k else 0) =
      (∑ k ∈ Finset.Ico a b, g k) + ∑' k : ℕ, if b ≤ k then g k else 0 := by
  have h1 := tsum_split_range hg a; have h2 := tsum_split_range hg b
  have h3 : ∑ k ∈ Finset.range b, g k =
      (∑ k ∈ Finset.range a, g k) + ∑ k ∈ Finset.Ico a b, g k := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive g (Nat.zero_le a) hab]
  linarith

/-! ### Section 1: Example 2.3 (Mallows-like Weights) -/

/-- Mallows-like weight vector $\theta_i^{(n)} = e^{-(i+1) u_n}$ indexed by $i \in \mathrm{Fin}\, n$
(corresponding to $1$-based $k \in \{1, \dots, n\}$ in Example 2.3). -/
noncomputable def mallowsLikeWeights (u : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i ↦ Real.exp (-((i : ℕ) + 1 : ℝ) * u n)

@[simp]
lemma mallowsLikeWeights_apply (u : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    mallowsLikeWeights u n i = Real.exp (-((i : ℕ) + 1 : ℝ) * u n) := by rfl

private lemma growthSum_le_card {n : ℕ} (θ : Fin n → ℝ) : growthSum θ ≤ (n : ℝ) := by
  rw [growthSum_eq_sum_bucketSupp]
  exact (Finset.sum_le_sum fun k _ ↦ sqrt_nat_le_self (bucketCard θ k)).trans_eq
    (by exact_mod_cast sum_bucketCard_bucketSupp θ)

private lemma finset_fin_card_le_max_sub_min {n : ℕ} {S : Finset (Fin n)} (hne : S.Nonempty) :
    (S.card : ℝ) ≤ ((S.max' hne : ℕ) : ℝ) - ((S.min' hne : ℕ) : ℝ) + 1 := by
  have hsub : S.image Fin.val ⊆ Finset.Icc (S.min' hne).val (S.max' hne).val := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S i hi, Finset.le_max' S i hi⟩
  have hcard : S.card ≤ (S.max' hne).val + 1 - (S.min' hne).val :=
    (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq (Nat.card_Icc _ _))
  have hle : (S.min' hne).val ≤ (S.max' hne).val := Finset.min'_le S _ (Finset.max'_mem S hne)
  have h1 : (S.card : ℝ) ≤ (((S.max' hne).val + 1 - (S.min' hne).val : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1; linarith

private lemma mallowsLike_bucketCard_le {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (n : ℕ) (k : ℤ) :
    (bucketCard (mallowsLikeWeights u n) k : ℝ) ≤ 1 / u n + 1 := by
  classical
  have hun : 0 < u n := hu n
  rw [bucketCard_def]; set S := weightBucket (mallowsLikeWeights u n) k
  rcases S.eq_empty_or_nonempty with hne | hne
  · rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
  · have hha := mem_weightBucket_iff.mp (Finset.min'_mem S hne)
    have hhb := mem_weightBucket_iff.mp (Finset.max'_mem S hne)
    simp only [mallowsLikeWeights_apply, Real.log_exp, neg_mul, neg_neg] at hha hhb
    have hdiff : (((S.max' hne : ℕ) : ℝ) - ((S.min' hne : ℕ) : ℝ)) < 1 / u n :=
      (lt_div_iff₀ hun).mpr (by nlinarith [hha.1, hhb.2])
    linarith [finset_fin_card_le_max_sub_min hne]

private lemma growthSum_ge_of_bucketCard_le {n : ℕ} {θ : Fin n → ℝ} {B : ℝ} (hB : 0 < B)
    (hcard : ∀ k ∈ bucketSupp θ, (bucketCard θ k : ℝ) ≤ B) :
    (n : ℝ) / Real.sqrt B ≤ growthSum θ := by
  rw [growthSum_eq_sum_bucketSupp, div_le_iff₀ (Real.sqrt_pos.mpr hB), Finset.sum_mul]
  have hn_eq : (n : ℝ) = ∑ k ∈ bucketSupp θ, (bucketCard θ k : ℝ) := by
    exact_mod_cast (sum_bucketCard_bucketSupp θ).symm
  rw [hn_eq]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  calc (bucketCard θ k : ℝ)
      = Real.sqrt (bucketCard θ k : ℝ) * Real.sqrt (bucketCard θ k : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (bucketCard θ k : ℝ) * Real.sqrt B :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcard k hk)) (Real.sqrt_nonneg _)

/-- Example 2.3 (first bullet): if $u_n \ge c > 0$ for all $n \ge 1$, then the Mallows-like
growth-rate sum satisfies $\sum_k \sqrt{m_k^{(n)}} \asymp n$. -/
theorem mallowsLike_growthSum_asymp_linear {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ u n) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ growthSum (mallowsLikeWeights u n.1))
      (fun n ↦ (n.1 : ℝ)) := by
  rw [asympEq_def]; obtain ⟨c, hc_pos, hc_le⟩ := hc
  let B : ℝ := 1 / c + 1
  have hB_ge : 1 ≤ B := by linarith [div_pos one_pos hc_pos]
  have hC_ge : 1 ≤ Real.sqrt B := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hB_ge
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr (by linarith), fun n ↦ ⟨?_, ?_⟩⟩
  · have hlow := growthSum_ge_of_bucketCard_le (by linarith : 0 < B)
      (θ := mallowsLikeWeights u n.1) fun k _ ↦ by
        linarith [mallowsLike_bucketCard_le hu n.1 k,
          one_div_le_one_div_of_le hc_pos (hc_le n.1 n.2)]
    rwa [div_eq_inv_mul] at hlow
  · exact (growthSum_le_card _).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n.1])

/-- Example 2.3 (second bullet, exact eventually): if $n u_n \to 0$, then for all sufficiently
large $n$, all weights fall in bucket $0$ and $\sum_k \sqrt{m_k^{(n)}} = \sqrt{n}$. -/
theorem mallowsLike_growthSum_eq_sqrt_eventually {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → growthSum (mallowsLikeWeights u n) = Real.sqrt (n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 1 one_pos)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [growthSum_eq_sum_bucketSupp]; simp [bucketSupp]
  · have hfloor : ∀ i : Fin n, ⌊-Real.log (mallowsLikeWeights u n i)⌋ = 0 := fun i ↦ by
      simp only [mallowsLikeWeights_apply, Real.log_exp, neg_mul, neg_neg, Int.floor_eq_iff,
        Int.cast_zero, zero_add]
      exact ⟨mul_nonneg (by positivity) (hu n).le,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (hu n).le).trans_lt (hN₀ n hn)⟩
    have hact : bucketSupp (mallowsLikeWeights u n) = {0} := by
      ext k
      simp only [bucketSupp, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfloor i, fun hk ↦ ⟨⟨0, hn_pos⟩, hk ▸ hfloor ⟨0, hn_pos⟩⟩⟩
    have hcard : bucketCard (mallowsLikeWeights u n) 0 = n := by
      simpa [hact] using sum_bucketCard_bucketSupp (mallowsLikeWeights u n)
    rw [growthSum_eq_sum_bucketSupp, hact, Finset.sum_singleton, hcard]

/-- Example 2.3 (second bullet): if $n u_n \to 0$, then the Mallows-like growth-rate sum satisfies
$\sum_k \sqrt{m_k^{(n)}} \asymp \sqrt{n}$. -/
theorem mallowsLike_growthSum_asymp_sqrt {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop (𝓝 0)) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ growthSum (mallowsLikeWeights u n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ)) := by
  rw [asympEq_def]; obtain ⟨N₀, hN₀⟩ := mallowsLike_growthSum_eq_sqrt_eventually hu hlim
  let C : ℝ := max 1 (N₀ : ℝ); have hC_ge : 1 ≤ C := le_max_left 1 (N₀ : ℝ)
  refine ⟨C, by linarith, fun n ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hC_ge) (Real.sqrt_nonneg _)).trans
      (by rw [one_mul]; exact sqrt_le_growthSum _)
  · by_cases hge : N₀ ≤ n.1
    · rw [hN₀ n.1 hge]; nlinarith [Real.sqrt_nonneg (n.1 : ℝ)]
    · have hlt : (n.1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_not_ge hge
      have h1 : (1 : ℝ) ≤ Real.sqrt (n.1 : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast n.2)
      exact (growthSum_le_card _).trans (by nlinarith [le_max_right (1 : ℝ) (N₀ : ℝ)])

/-- Example 2.3 (third bullet): if $u_n \to 0$ and $\liminf n u_n > 0$ (uniformly $n u_n \ge c > 0$
for $n \ge 1$), then $\sum_k \sqrt{m_k^{(n)}} \asymp n \sqrt{u_n}$. -/
theorem mallowsLike_growthSum_asymp_intermediate {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hu0 : Tendsto u atTop (𝓝 0))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c ≤ (n : ℝ) * u n) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ growthSum (mallowsLikeWeights u n.1))
      (fun n ↦ (n.1 : ℝ) * Real.sqrt (u n.1)) := by
  rw [asympEq_def]; obtain ⟨c, hc_pos, hc_le⟩ := hc
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hu0).2 1 one_pos)
  obtain ⟨M, hM_pos, hM_le⟩ : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, u n ≤ M := by
    by_cases hN0 : N = 0
    · exact ⟨1, one_pos, fun n ↦ (hN n (by omega)).le⟩
    · refine ⟨max 1 ((Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN0) u),
        lt_of_lt_of_le one_pos (le_max_left _ _), fun n ↦ ?_⟩
      by_cases hn : n < N
      · exact (Finset.le_sup' u (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · exact (hN n (le_of_not_gt hn)).le.trans (le_max_left _ _)
  let C : ℝ := max (Real.sqrt (1 + M)) (Real.sqrt (1 + c⁻¹))
  have hC1 : Real.sqrt (1 + M) ≤ C := le_max_left _ _
  have hC2 : Real.sqrt (1 + c⁻¹) ≤ C := le_max_right _ _
  refine ⟨C, lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hC1, fun n ↦ ⟨?_, ?_⟩⟩
  · have hun := hu n.1
    have hlow := growthSum_ge_of_bucketCard_le (div_pos (by linarith : 0 < 1 + M) hun)
      (θ := mallowsLikeWeights u n.1) fun k _ ↦ by
        have h1 := mallowsLike_bucketCard_le hu n.1 k
        rw [show 1 / u n.1 + 1 = (1 + u n.1) / u n.1 by field_simp] at h1
        exact h1.trans (div_le_div_of_nonneg_right (by linarith [hM_le n.1]) hun.le)
    rw [Real.sqrt_div (by linarith), div_div_eq_mul_div, mul_div_right_comm] at hlow
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) hC1)
      (by positivity)).trans (by convert hlow using 1; ring)
  · have hun := hu n.1
    have hact_sub : bucketSupp (mallowsLikeWeights u n.1) ⊆
        Finset.Icc (0 : ℤ) ⌊(n.1 : ℝ) * u n.1⌋ := fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨i, -, rfl⟩
      simp only [mallowsLikeWeights_apply, Real.log_exp, neg_mul, neg_neg, Finset.mem_Icc]
      exact ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) hun.le),
        Int.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hun.le)⟩
    have hact_card :
        ((bucketSupp (mallowsLikeWeights u n.1)).card : ℝ) ≤ (n.1 : ℝ) * u n.1 + 1 := by
      have hnn : (0 : ℤ) ≤ ⌊(n.1 : ℝ) * u n.1⌋ := Int.floor_nonneg.mpr (by positivity)
      have hicc : ((Finset.Icc (0 : ℤ) ⌊(n.1 : ℝ) * u n.1⌋).card : ℝ) =
          (⌊(n.1 : ℝ) * u n.1⌋ : ℝ) + 1 := by
        rw [Int.card_Icc, sub_zero, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      exact ((Nat.cast_le.mpr (Finset.card_le_card hact_sub)).trans_eq hicc).trans
        (by linarith [Int.floor_le ((n.1 : ℝ) * u n.1)])
    have hcs : (growthSum (mallowsLikeWeights u n.1)) ^ 2 ≤
        ((bucketSupp (mallowsLikeWeights u n.1)).card : ℝ) * (n.1 : ℝ) := by
      rw [growthSum_eq_sum_bucketSupp]
      have h := Finset.sum_mul_sq_le_sq_mul_sq (bucketSupp (mallowsLikeWeights u n.1))
        (fun _ ↦ (1 : ℝ)) (fun k ↦ Real.sqrt (bucketCard (mallowsLikeWeights u n.1) k : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      have hsum_sq : ∑ k ∈ bucketSupp (mallowsLikeWeights u n.1),
          (Real.sqrt (bucketCard (mallowsLikeWeights u n.1) k : ℝ)) ^ 2 = (n.1 : ℝ) :=
        (Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)).trans
          (by exact_mod_cast sum_bucketCard_bucketSupp (mallowsLikeWeights u n.1))
      rwa [hsum_sq] at h
    have h1_le : 1 ≤ c⁻¹ * ((n.1 : ℝ) * u n.1) := by
      rw [inv_mul_eq_div, one_le_div hc_pos]; exact hc_le n.1 n.2
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (growthSum (mallowsLikeWeights u n.1)) ^ 2
        ≤ ((1 + c⁻¹) * ((n.1 : ℝ) * u n.1)) * (n.1 : ℝ) :=
          hcs.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      _ = (Real.sqrt (1 + c⁻¹)) ^ 2 * ((n.1 : ℝ) * Real.sqrt (u n.1)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hun.le]; ring
      _ ≤ C ^ 2 * ((n.1 : ℝ) * Real.sqrt (u n.1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hC2 2) (sq_nonneg _)
      _ = (C * ((n.1 : ℝ) * Real.sqrt (u n.1))) ^ 2 := by ring

/-! ### Section 2: Proposition 2.4 (Canonical Weights, Convexity, and Tail Bound) -/

private lemma volume_ne_top_of_subset_Icc {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 1) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hS)

private lemma volume_real_mono_Icc {S T : Set ℝ} (hST : S ⊆ T) (hT : T ⊆ Icc (0 : ℝ) 1) :
    volume.real S ≤ volume.real T := measureReal_mono hST (volume_ne_top_of_subset_Icc hT)

private lemma volume_levelSet_ne_top (f : ℝ → ℝ) (k : ℕ) : volume (levelSet f k) ≠ ⊤ :=
  volume_ne_top_of_subset_Icc fun _ hx ↦ Ioo_subset_Icc_self (mem_levelSet_iff.mp hx).1

private lemma volume_real_eq_of_Ioo_subset_Icc {S : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : Ioo a b ⊆ S) (h2 : S ⊆ Icc a b) : volume.real S = b - a := by
  have hne : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact le_antisymm ((measureReal_mono h2 hne).trans_eq
      (by rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)]))
    ((by rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)] :
      b - a = volume.real (Ioo a b)).trans_le
      (measureReal_mono h1 (ne_top_of_le_ne_top hne (measure_mono h2))))

private lemma volume_real_eq_of_diff_zero {S T : Set ℝ} (h1 : T ⊆ S) (h2 : S ⊆ T ∪ {0})
    (hS : S ⊆ Icc (0 : ℝ) 1) : volume.real S = volume.real T := by
  have hne : volume (T ∪ ({0} : Set ℝ)) ≠ ⊤ := volume_ne_top_of_subset_Icc fun _ hx ↦
    hx.elim (fun h ↦ hS (h1 h)) fun h ↦ by
      rw [Set.mem_singleton_iff.mp h]; exact left_mem_Icc.mpr zero_le_one
  have hz : volume.real ({0} : Set ℝ) = 0 := by simp [Measure.real]
  exact le_antisymm
    (((measureReal_mono h2 hne).trans (measureReal_union_le _ _)).trans_eq (by rw [hz, add_zero]))
    (volume_real_mono_Icc h1 hS)

private lemma ordConnected_volume_real_eq {S : Set ℝ} (hS : S.OrdConnected)
    (hsub : S ⊆ Icc (0 : ℝ) 1) (hne : S.Nonempty) :
    volume.real S = sSup S - sInf S ∧ Ioo (sInf S) (sSup S) ⊆ S ∧ S ⊆ Icc (sInf S) (sSup S) := by
  have hb : BddBelow S := ⟨0, fun _ hx ↦ (hsub hx).1⟩
  have ha : BddAbove S := ⟨1, fun _ hx ↦ (hsub hx).2⟩
  have hIoo : Ioo (sInf S) (sSup S) ⊆ S := fun _ hx ↦ by
    obtain ⟨_, huS, hux⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨_, hvS, hxv⟩ := exists_lt_of_lt_csSup hne hx.2
    exact hS.out huS hvS ⟨hux.le, hxv.le⟩
  have hIcc : S ⊆ Icc (sInf S) (sSup S) := fun _ hx ↦ ⟨csInf_le hb hx, le_csSup ha hx⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨volume_real_eq_of_Ioo_subset_Icc ((csInf_le hb hx).trans (le_csSup ha hx)) hIoo hIcc,
    hIoo, hIcc⟩

private lemma ordConnected_measurableSet {S : Set ℝ} (hS : S.OrdConnected)
    (hsub : S ⊆ Icc (0 : ℝ) 1) : MeasurableSet S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty
  · obtain ⟨_, hIoo, hIcc⟩ := ordConnected_volume_real_eq hS hsub hne
    have heq : S = Ioo (sInf S) (sSup S) ∪ (S ∩ {sInf S, sSup S}) := by
      ext x; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h1 ↦ hIoo h1) (fun h2 ↦ h2.1)⟩
      by_cases h1 : x = sInf S
      · exact Or.inr ⟨hx, Or.inl h1⟩
      · by_cases h2 : x = sSup S
        · exact Or.inr ⟨hx, Or.inr h2⟩
        · exact Or.inl ⟨lt_of_le_of_ne (hIcc hx).1 (Ne.symm h1), lt_of_le_of_ne (hIcc hx).2 h2⟩
    rw [heq]; exact measurableSet_Ioo.union
      ((Set.toFinite {sInf S, sSup S}).subset Set.inter_subset_right).measurableSet

private lemma ordConnected_lattice_count_bounds {S : Set ℝ} (hS : S.OrdConnected)
    (hsub : S ⊆ Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    [DecidablePred (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ S)] :
    (n : ℝ) * volume.real S - 1 ≤
        ((Finset.univ.filter (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ S)).card : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ S)).card : ℝ) ≤
        (n : ℝ) * volume.real S + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ S)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hT0 : T = ∅ := by ext i; simp [T]
    simp [hT0]
  · obtain ⟨hvol, hIoo, hIcc⟩ :=
      ordConnected_volume_real_eq hS (hsub.trans Ico_subset_Icc_self) hne
    set a := sInf S; set b := sSup S
    have ha0 : 0 ≤ a := le_csInf hne fun _ hx ↦ (hsub hx).1
    have hb1 : b ≤ 1 := csSup_le hne fun _ hx ↦ (hsub hx).2.le
    obtain ⟨x₀, hx₀⟩ := hne
    have hab : a ≤ b := (csInf_le ⟨0, fun _ hy ↦ (hsub hy).1⟩ hx₀).trans
      (le_csSup ⟨1, fun _ hy ↦ (hsub hy).2.le⟩ hx₀)
    rw [hvol]; constructor
    · by_cases hlen : (n : ℝ) * (b - a) ≤ 1
      · linarith [Nat.cast_nonneg (α := ℝ) T.card]
      · push Not at hlen
        let l : ℕ := ⌊(n : ℝ) * a⌋₊ + 1; let r : ℕ := ⌈(n : ℝ) * b⌉₊
        have hl_gt : (n : ℝ) * a < (l : ℝ) := by
          simp only [l, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have hl_le : (l : ℝ) ≤ (n : ℝ) * a + 1 := by
          simp only [l, Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (mul_nonneg hn_pos.le ha0)]
        have hr_ge : (n : ℝ) * b ≤ (r : ℝ) := Nat.le_ceil _
        have hlr : l ≤ r := by exact_mod_cast (by linarith : (l : ℝ) ≤ (r : ℝ))
        have hsub_img : Finset.Ico l r ⊆ T.image Fin.val := fun j hj ↦ by
          rcases Finset.mem_Ico.mp hj with ⟨hlj, hjr⟩
          have hj_lt_nb : (j : ℝ) < (n : ℝ) * b := Nat.lt_ceil.mp hjr
          have hj_lt_n : j < n := by
            exact_mod_cast lt_of_lt_of_le hj_lt_nb (by nlinarith : (n : ℝ) * b ≤ (n : ℝ))
          have hlj' : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlj
          exact Finset.mem_image.mpr ⟨⟨j, hj_lt_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hIoo ⟨(lt_div_iff₀ hn_pos).mpr (by linarith),
              (div_lt_iff₀ hn_pos).mpr (by linarith)⟩⟩, rfl⟩
        have hcard : r - l ≤ T.card := (Nat.card_Ico l r).symm.trans_le
          ((Finset.card_le_card hsub_img).trans_eq
            (Finset.card_image_of_injective T Fin.val_injective))
        have h1 : ((r - l : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_sub hlr] at h1; linarith
    · rcases T.eq_empty_or_nonempty with hTe | hTne
      · rw [hTe, Finset.card_empty, Nat.cast_zero]; nlinarith
      · have hmin_ge := (le_div_iff₀ hn_pos).mp
          (hIcc (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2).1
        have hmax_le := (div_le_iff₀ hn_pos).mp
          (hIcc (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2).2
        linarith [finset_fin_card_le_max_sub_min hTne]

private lemma monotoneOn_neg_log {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) :
    MonotoneOn (fun x ↦ -Real.log (f x)) (Ico (0 : ℝ) 1) :=
  fun _ hx _ hy hxy ↦ neg_le_neg (Real.log_le_log (hf_pos _ hy) (hf_anti hx hy hxy))

private lemma neg_log_nonneg {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ -Real.log (f x) := by
  linarith [Real.log_nonpos (hf_pos x hx).le (hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) hx hx.1)]

private lemma levelSet_ordConnected {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (k : ℕ) : (levelSet f k).OrdConnected := by
  have hmono := monotoneOn_neg_log hf_pos hf_anti
  refine ⟨fun _ hx _ hy z hz ↦ ?_⟩
  have hx' := mem_levelSet_iff.mp hx; have hy' := mem_levelSet_iff.mp hy
  have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx'.1.1 hz.1, lt_of_le_of_lt hz.2 hy'.1.2⟩
  exact mem_levelSet_iff.mpr ⟨hz_Ioo,
    hx'.2.1.trans (hmono (Ioo_subset_Ico_self hx'.1) (Ioo_subset_Ico_self hz_Ioo) hz.1),
    lt_of_le_of_lt (hmono (Ioo_subset_Ico_self hz_Ioo) (Ioo_subset_Ico_self hy'.1) hz.2) hy'.2.2⟩

private lemma tail_levelMeasure_props {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1) (N : ℕ) :
    Summable (fun k : ℕ ↦ if N ≤ k then levelMeasure f k else 0) ∧
      volume.real {x ∈ Ico (0 : ℝ) 1 | (N : ℝ) ≤ -Real.log (f x)} =
        ∑' k : ℕ, if N ≤ k then levelMeasure f k else 0 := by
  let T : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | (N : ℝ) ≤ -Real.log (f x)}
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun k : ℕ ↦ if N ≤ k then levelSet f k else ∅)) := fun j k hjk ↦ by
    rw [Function.onFun]; split_ifs
    · rw [Set.disjoint_left]; intro x hxj hxk
      have hj' := mem_levelSet_iff.mp hxj; have hk' := mem_levelSet_iff.mp hxk
      have h1 := (Nat.floor_eq_iff
        (neg_log_nonneg hf_pos hf_anti hf0 (Ioo_subset_Ico_self hj'.1))).mpr hj'.2
      have h2 := (Nat.floor_eq_iff
        (neg_log_nonneg hf_pos hf_anti hf0 (Ioo_subset_Ico_self hk'.1))).mpr hk'.2
      exact hjk (h1.symm.trans h2)
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hmeas : ∀ k : ℕ, MeasurableSet (if N ≤ k then levelSet f k else ∅) := fun k ↦ by
    split_ifs
    · exact ordConnected_measurableSet (levelSet_ordConnected hf_pos hf_anti k)
        (fun _ hx ↦ Ioo_subset_Icc_self (mem_levelSet_iff.mp hx).1)
    · exact MeasurableSet.empty
  have hunion : (⋃ k : ℕ, if N ≤ k then levelSet f k else ∅) = T ∩ Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, T, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨⟨hxIco, hNx⟩, hxIoo⟩ ↦ ?_⟩
    · rintro ⟨k, hkx⟩; split_ifs at hkx with hk
      · have hkx' := mem_levelSet_iff.mp hkx
        exact ⟨⟨Ioo_subset_Ico_self hkx'.1, (Nat.cast_le.mpr hk).trans hkx'.2.1⟩, hkx'.1⟩
      · exact hkx.elim
    · have hnn := neg_log_nonneg hf_pos hf_anti hf0 hxIco
      refine ⟨⌊-Real.log (f x)⌋₊, ?_⟩
      simp only [Nat.le_floor hNx, ite_true]
      exact mem_levelSet_iff.mpr ⟨hxIoo, Nat.floor_le hnn, Nat.lt_floor_add_one _⟩
  have hvol_T : volume.real T = volume.real (T ∩ Ioo (0 : ℝ) 1) :=
    volume_real_eq_of_diff_zero Set.inter_subset_left
      (fun _ hx ↦ (eq_or_lt_of_le hx.1.1).elim (fun h0 ↦ Or.inr h0.symm)
        (fun hpos ↦ Or.inl ⟨hx, ⟨hpos, hx.1.2⟩⟩)) (fun _ hx ↦ Ico_subset_Icc_self hx.1)
  have hne_top : ∀ k : ℕ, volume (if N ≤ k then levelSet f k else ∅) ≠ ⊤ := fun k ↦ by
    split_ifs <;> [exact volume_levelSet_ne_top f k; simp]
  have hsum_ne : ∑' k : ℕ, volume (if N ≤ k then levelSet f k else ∅) ≠ ⊤ := by
    rw [← measure_iUnion hdisj hmeas, hunion]
    exact volume_ne_top_of_subset_Icc fun _ hx ↦ Ioo_subset_Icc_self hx.2
  have hfn : (fun k : ℕ ↦ if N ≤ k then levelMeasure f k else 0) =
      fun k ↦ (volume (if N ≤ k then levelSet f k else ∅)).toReal :=
    funext fun k ↦ by split_ifs <;> simp [levelMeasure_def, Measure.real]
  refine ⟨hfn ▸ ENNReal.summable_toReal hsum_ne, ?_⟩
  change volume.real T = _
  rw [hvol_T, ← hunion, Measure.real, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq hne_top, hfn]

/-- For any positive antitone $f$ on $[0,1)$ with $f(0) = 1$, the level measures $p_k$ are
summable and sum to $1$. -/
theorem tsum_levelMeasure_eq_one {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1) :
    Summable (levelMeasure f) ∧ ∑' k : ℕ, levelMeasure f k = 1 := by
  obtain ⟨hsum, hvol⟩ := tail_levelMeasure_props hf_pos hf_anti hf0 0
  have hset : {x ∈ Ico (0 : ℝ) 1 | ((0 : ℕ) : ℝ) ≤ -Real.log (f x)} = Ico (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Nat.cast_zero]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, neg_log_nonneg hf_pos hf_anti hf0 hx⟩⟩
  simp only [Nat.zero_le, ite_true, hset, Real.volume_real_Ico, sub_zero,
    max_eq_left zero_le_one] at hsum hvol
  exact ⟨hsum, hvol.symm⟩

/-- Proposition 2.4 (convexity remark): if $f$ is positive and non-increasing on $[0, 1)$ with
$f(0) = 1$ and $-\log f$ is convex on $[0, 1)$, then the level-set measures $p_k$ form a
non-increasing sequence. -/
theorem convex_neg_log_imp_antitone_levelMeasure {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hconv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun x ↦ -Real.log (f x))) :
    Antitone (levelMeasure f) := by
  let H : ℝ → ℝ := fun x ↦ -Real.log (f x)
  have hH_mono : MonotoneOn H (Ico (0 : ℝ) 1) := monotoneOn_neg_log hf_pos hf_anti
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set S := levelSet f (k + 1)
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [levelMeasure_def, show levelSet f (k + 1) = ∅ from hSe, measureReal_empty]
    exact levelMeasure_nonneg f k
  · obtain ⟨hvol, hIoo, _⟩ := ordConnected_volume_real_eq
      (levelSet_ordConnected hf_pos hf_anti (k + 1))
      (fun _ hx ↦ Ioo_subset_Icc_self (mem_levelSet_iff.mp hx).1) hSne
    set a := sInf S; set b := sSup S; rw [levelMeasure_def, hvol]
    rcases le_or_gt b a with hba | hab
    · exact (sub_nonpos.mpr hba).trans (levelMeasure_nonneg f k)
    · have hSb : BddBelow S := ⟨0, fun _ hx ↦ (mem_levelSet_iff.mp hx).1.1.le⟩
      have hb1 : b ≤ 1 := csSup_le hSne fun _ hx ↦ (mem_levelSet_iff.mp hx).1.2.le
      let E : Set ℝ := {t ∈ Ico (0 : ℝ) 1 | (k : ℝ) ≤ H t}
      have hSE : S ⊆ E := fun _ hx ↦ let hx' := mem_levelSet_iff.mp hx
        ⟨Ioo_subset_Ico_self hx'.1, by have := hx'.2.1; push_cast at this; linarith⟩
      have hEb : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩
      set c := sInf E
      have hc0 : 0 ≤ c := le_csInf (hSne.mono hSE) fun _ ht ↦ ht.1.1
      have hca : c ≤ a := le_csInf hSne fun t ht ↦ csInf_le hEb (hSE ht)
      have hac_le : a - c ≤ levelMeasure f k := by
        have hsub : Ioo c a ⊆ levelSet f k := fun z hz ↦ by
          have hz_Ioo : z ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt hc0 hz.1, lt_of_lt_of_le hz.2 (hab.le.trans hb1)⟩
          obtain ⟨w, hwE, hwz⟩ := exists_lt_of_csInf_lt (hSne.mono hSE) hz.1
          have hkz : (k : ℝ) ≤ H z :=
            hwE.2.trans (hH_mono hwE.1 (Ioo_subset_Ico_self hz_Ioo) hwz.le)
          have hz_lt : H z < (k : ℝ) + 1 := by
            by_contra hge; push Not at hge
            obtain ⟨t, htS⟩ := hSne; have ht' := mem_levelSet_iff.mp htS
            have hzt : z ≤ t := hz.2.le.trans (csInf_le hSb htS)
            have hzS : z ∈ S := mem_levelSet_iff.mpr ⟨hz_Ioo, by push_cast; exact hge,
              lt_of_le_of_lt (hH_mono (Ioo_subset_Ico_self hz_Ioo)
                (Ioo_subset_Ico_self ht'.1) hzt) ht'.2.2⟩
            exact not_lt_of_ge (csInf_le hSb hzS) hz.2
          exact mem_levelSet_iff.mpr ⟨hz_Ioo, hkz, hz_lt⟩
        rw [levelMeasure_def]
        exact (by rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hca)] :
          a - c = volume.real (Ioo c a)).trans_le
          (measureReal_mono hsub (volume_levelSet_ne_top f k))
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let y := max ((a + b) / 2) (b - ε / 5)
      have hy_Ioo : y ∈ Ioo a b :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
      let v := min ((a + y) / 2) (a + ε / 5)
      have hv_Ioo : v ∈ Ioo a b := ⟨lt_min (by linarith [hy_Ioo.1]) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hy_Ioo.1, hy_Ioo.2])⟩
      have hvy : v < y := lt_of_le_of_lt (min_le_left _ _) (by linarith [hy_Ioo.1])
      have hyS := mem_levelSet_iff.mp (hIoo hy_Ioo); have hvS := mem_levelSet_iff.mp (hIoo hv_Ioo)
      obtain ⟨u, hu_mem, huc, hcu, hHu⟩ :
          ∃ u ∈ Ico (0 : ℝ) 1, u ≤ c ∧ c - u ≤ ε / 5 ∧ H u ≤ (k : ℝ) := by
        rcases eq_or_lt_of_le hc0 with h0 | hc_pos
        · exact ⟨0, left_mem_Ico.mpr zero_lt_one, h0.le, by linarith, by simp [H, hf0]⟩
        · let u := max 0 (c - ε / 5); have hu_lt : u < c := max_lt hc_pos (by linarith)
          have hu_mem : u ∈ Ico (0 : ℝ) 1 :=
            ⟨le_max_left _ _, lt_of_lt_of_le hu_lt (hca.trans (hab.le.trans hb1))⟩
          have hHu : H u ≤ (k : ℝ) := by
            by_contra hgt; push Not at hgt; exact not_lt_of_ge (csInf_le hEb ⟨hu_mem, hgt.le⟩) hu_lt
          exact ⟨u, hu_mem, hu_lt.le, by linarith [le_max_right (0 : ℝ) (c - ε / 5)], hHu⟩
      have huv : u < v := by linarith [hv_Ioo.1]
      have hsl := hconv.slope_mono (Ioo_subset_Ico_self hvS.1) ⟨hu_mem, huv.ne⟩
        ⟨Ioo_subset_Ico_self hyS.1, hvy.ne'⟩ (by linarith)
      rw [slope_def_field, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub,
        div_le_div_iff₀ (sub_pos.mpr huv) (sub_pos.mpr hvy)] at hsl
      have hHv : (k : ℝ) + 1 ≤ -Real.log (f v) := by simpa using hvS.2.1
      have hHy : -Real.log (f y) < (k : ℝ) + 2 := by have := hyS.2.2; push_cast at this; linarith
      dsimp only [H] at hHu
      have hvy_le : y - v ≤ v - u := by nlinarith
      linarith [le_max_right ((a + b) / 2) (b - ε / 5), min_le_right ((a + y) / 2) (a + ε / 5)]

private lemma div_n_mem_Ico {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((i : ℝ) / (n : ℝ)) ∈ Ico (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
    (div_lt_one hn_pos).mpr (by exact_mod_cast i.isLt)⟩

private lemma bucketCard_canonicalWeights_bounds {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) * levelMeasure f k - 1 ≤ (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) ∧
      (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) ≤ (n : ℝ) * levelMeasure f k + 1 := by
  classical
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | (k : ℝ) ≤ -Real.log (f x) ∧ -Real.log (f x) < (k : ℝ) + 1}
  have hS_ord : S.OrdConnected := ⟨fun _ hx _ hy z hz ↦ by
    have hmono := monotoneOn_neg_log hf_pos hf_anti
    have hzI : z ∈ Ico (0 : ℝ) 1 := ⟨le_trans hx.1.1 hz.1, lt_of_le_of_lt hz.2 hy.1.2⟩
    exact ⟨hzI, hx.2.1.trans (hmono hx.1 hzI hz.1), lt_of_le_of_lt (hmono hzI hy.1 hz.2) hy.2.2⟩⟩
  have hS_vol : volume.real S = levelMeasure f k := (levelMeasure_def f k).symm ▸
    volume_real_eq_of_diff_zero
      (fun _ hx ↦ ⟨Ioo_subset_Ico_self (mem_levelSet_iff.mp hx).1, (mem_levelSet_iff.mp hx).2⟩)
      (fun _ hx ↦ (eq_or_lt_of_le hx.1.1).elim (fun h0 ↦ Or.inr h0.symm)
        (fun hpos ↦ Or.inl (mem_levelSet_iff.mpr ⟨⟨hpos, hx.1.2⟩, hx.2⟩)))
      (fun _ hx ↦ Ico_subset_Icc_self hx.1)
  have hcard : bucketCard (canonicalWeights f n) (k : ℤ) =
      (Finset.univ.filter (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ S)).card := by
    rw [bucketCard_def]; congr 1; ext i
    simp only [mem_weightBucket_iff, canonicalWeights_apply, Int.cast_natCast, Finset.mem_filter,
      Finset.mem_univ, true_and, S, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨div_n_mem_Ico hn i, h⟩, fun h ↦ h.2⟩
  rw [hcard, ← hS_vol]; exact ordConnected_lattice_count_bounds hS_ord (fun _ hx ↦ hx.1) hn

private lemma canonicalWeights_neg_log_nonneg {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    0 ≤ -Real.log (canonicalWeights f n i) := by
  rw [canonicalWeights_apply]; exact neg_log_nonneg hf_pos hf_anti hf0 (div_n_mem_Ico hn i)

private lemma canonicalWeights_tail_sum_bounds {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (∑' k : ℕ, if N ≤ k then (n : ℝ) * levelMeasure f k else 0) - 1 ≤
        (∑' k : ℕ, if N ≤ k then (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) else 0) ∧
      (∑' k : ℕ, if N ≤ k then (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) else 0) ≤
        (∑' k : ℕ, if N ≤ k then (n : ℝ) * levelMeasure f k else 0) + 1 := by
  classical
  let T : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | (N : ℝ) ≤ -Real.log (f x)}
  have hT_ord : T.OrdConnected := ⟨fun _ hx _ hy z hz ↦ by
    have hzI : z ∈ Ico (0 : ℝ) 1 := ⟨le_trans hx.1.1 hz.1, lt_of_le_of_lt hz.2 hy.1.2⟩
    exact ⟨hzI, hx.2.trans (monotoneOn_neg_log hf_pos hf_anti hx.1 hzI hz.1)⟩⟩
  have hL_eq : (∑' k : ℕ, if N ≤ k then (n : ℝ) * levelMeasure f k else 0) =
      (n : ℝ) * volume.real T := by
    rw [(tail_levelMeasure_props hf_pos hf_anti hf0 N).2, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by split_ifs <;> simp
  let A : Finset ℕ := (bucketSupp (canonicalWeights f n)).image Int.toNat
  have hM_eq : (∑' k : ℕ, if N ≤ k then (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) else 0) =
      ((Finset.univ.filter (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ T)).card : ℝ) := by
    rw [tsum_eq_sum (s := A) fun k hk ↦ by
      simp [bucketCard_eq_zero_of_notMem_supp fun hm ↦
        hk (Finset.mem_image.mpr ⟨(k : ℤ), hm, Int.toNat_natCast k⟩)], ← Finset.sum_filter]
    exact_mod_cast show ∑ k ∈ A.filter (fun k ↦ N ≤ k),
        bucketCard (canonicalWeights f n) (k : ℤ) =
        (Finset.univ.filter (fun i : Fin n ↦ ((i : ℝ) / (n : ℝ)) ∈ T)).card by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun i : Fin n ↦ ⌊-Real.log (f ((i : ℝ) / (n : ℝ)))⌋₊)
        (t := A.filter (fun k ↦ N ≤ k))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [bucketCard_def]; congr 1; ext i
        simp only [mem_weightBucket_iff_floor, canonicalWeights_apply, Finset.mem_filter,
          Finset.mem_univ, true_and, T, Set.mem_ofPred_eq]
        have hiI := div_n_mem_Ico hn i; have hnn := neg_log_nonneg hf_pos hf_anti hf0 hiI
        rw [← Int.natCast_floor_eq_floor hnn, Int.ofNat_inj]
        exact ⟨fun h ↦ ⟨⟨hiI, (Nat.cast_le.mpr (Finset.mem_filter.mp hk).2).trans
          (h ▸ Nat.floor_le hnn)⟩, h⟩, fun h ↦ h.2⟩
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hiI, hNle⟩
        have hnn := neg_log_nonneg hf_pos hf_anti hf0 hiI
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⌊-Real.log (f ((i : ℝ) / (n : ℝ)))⌋,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [canonicalWeights_apply]⟩,
          by rw [← Int.natCast_floor_eq_floor hnn, Int.toNat_natCast]⟩, Nat.le_floor hNle⟩
  rw [hL_eq, hM_eq]; exact ordConnected_lattice_count_bounds hT_ord (fun _ hx ↦ hx.1) hn

private lemma summable_psiTerm {p : ℕ → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : Summable p) (n : ℕ) :
    Summable (fun k : ℕ ↦ min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k))) :=
  Summable.of_nonneg_of_le (fun k ↦ le_min (mul_nonneg (Nat.cast_nonneg n) (hp_nn k))
    (Real.sqrt_nonneg _)) (fun _ ↦ min_le_left _ _) (hp_sum.mul_left (n : ℝ))

private lemma one_le_psiFn {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ psiFn f n := by
  obtain ⟨hp_sum, hp_one⟩ := tsum_levelMeasure_eq_one hf_pos hf_anti hf0
  rw [← hp_one, psiFn_def]
  refine hp_sum.tsum_le_tsum (fun k ↦ ?_) (summable_psiTerm (levelMeasure_nonneg f) hp_sum n)
  have hpk_le1 : levelMeasure f k ≤ 1 := (levelMeasure_def f k).trans_le <|
    (volume_real_mono_Icc (fun _ hx ↦ (mem_levelSet_iff.mp hx).1) Ioo_subset_Icc_self).trans_eq
      (by simp)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpk_nn := levelMeasure_nonneg f k
  exact le_min (by nlinarith) ((Real.le_sqrt hpk_nn (by positivity)).mpr (by nlinarith))

private lemma summable_bucketCard_nat {n : ℕ} (θ : Fin n → ℝ) :
    Summable (fun k : ℕ ↦ (bucketCard θ (k : ℤ) : ℝ)) ∧
      Summable (fun k : ℕ ↦ Real.sqrt (bucketCard θ (k : ℤ) : ℝ)) := by
  classical
  let A : Finset ℕ := (bucketSupp θ).image Int.toNat
  have h0 : ∀ k ∉ A, bucketCard θ (k : ℤ) = 0 := fun k hk ↦
    bucketCard_eq_zero_of_notMem_supp fun hm ↦
      hk (Finset.mem_image.mpr ⟨(k : ℤ), hm, Int.toNat_natCast k⟩)
  exact ⟨summable_of_ne_finset_zero (s := A) fun k hk ↦ by simp [h0 k hk],
    summable_of_ne_finset_zero (s := A) fun k hk ↦ by simp [h0 k hk]⟩

private lemma sqrt_bucketCard_two_le {f : ℝ → ℝ} (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hnp : 2 ≤ (n : ℝ) * levelMeasure f k) :
    (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * levelMeasure f k) ≤
        Real.sqrt (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) ∧
      Real.sqrt (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) ≤
        2 * Real.sqrt ((n : ℝ) * levelMeasure f k) := by
  obtain ⟨hml, hmu⟩ := bucketCard_canonicalWeights_bounds hf_pos hf_anti hn k
  refine ⟨?_, ?_⟩
  · rw [show (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * levelMeasure f k) =
      Real.sqrt ((1 / 2 : ℝ) ^ 2 * ((n : ℝ) * levelMeasure f k)) by
        symm; rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  · have hle : (bucketCard (canonicalWeights f n) (k : ℤ) : ℝ) ≤
        (2 : ℝ) ^ 2 * ((n : ℝ) * levelMeasure f k) := by linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])

/-- Proposition 2.4 (`prop: growth rate with phi`): for a positive non-increasing function $f$ on
$[0, 1)$ with $f(0) = 1$ and non-increasing level-set measures $p_k = \mathrm{Leb}(A_k)$, the
growth-rate sum for the canonical weights $\theta_i^{(n)}(f) = f((i-1)/n)$ satisfies
$\sum_k \sqrt{m_k^{(n)}} \asymp \psi_f(n)$. -/
theorem growthSum_canonicalWeights_asymp_psiFn {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hp_anti : Antitone (levelMeasure f)) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ growthSum (canonicalWeights f n.1))
      (fun n ↦ psiFn f n.1) := by
  classical
  rw [asympEq_def]
  obtain ⟨hp_sum, _⟩ := tsum_levelMeasure_eq_one hf_pos hf_anti hf0
  refine ⟨3, by norm_num, fun ⟨n, hn⟩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h_ex : ∃ K : ℕ, levelMeasure f K < 2 / (n : ℝ) := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hp_sum.tendsto_atTop_zero).2 (2 / (n : ℝ)) (by positivity))
    exact ⟨K, hK K le_rfl⟩
  let N : ℕ := Nat.find h_ex
  let m : ℕ → ℕ := fun k ↦ bucketCard (canonicalWeights f n) (k : ℤ)
  let p : ℕ → ℝ := levelMeasure f
  obtain ⟨hm_sum, hmsq_sum⟩ := summable_bucketCard_nat (canonicalWeights f n)
  have hpsi_sum := summable_psiTerm (levelMeasure_nonneg f) hp_sum n
  have hsmall : ∀ k, N ≤ k → (n : ℝ) * p k < 2 := fun k hk ↦ by
    have := (lt_div_iff₀ hn_pos).mp (lt_of_le_of_lt (hp_anti hk) (Nat.find_spec h_ex)); linarith
  have hG_eq : growthSum (canonicalWeights f n) = (∑ k ∈ Finset.range N, Real.sqrt (m k : ℝ)) +
      ∑' k : ℕ, if N ≤ k then Real.sqrt (m k : ℝ) else 0 := by
    rw [growthSum_eq_tsum_nat_of_nonneg (canonicalWeights_neg_log_nonneg hf_pos hf_anti hf0 hn)]
    exact tsum_split_range hmsq_sum N
  have hP_eq : psiFn f n =
      (∑ k ∈ Finset.range N, min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k))) +
      ∑' k : ℕ, if N ≤ k then min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k)) else 0 :=
    (psiFn_def f n).trans (tsum_split_range hpsi_sum N)
  have hbig_cmp : (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, min ((n : ℝ) * p k)
        (Real.sqrt ((n : ℝ) * p k))) ≤ (∑ k ∈ Finset.range N, Real.sqrt (m k : ℝ)) ∧
      (∑ k ∈ Finset.range N, Real.sqrt (m k : ℝ)) ≤
        2 * ∑ k ∈ Finset.range N, min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k)) := by
    have hpt : ∀ k ∈ Finset.range N,
        (1 / 2 : ℝ) * min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k)) ≤ Real.sqrt (m k : ℝ) ∧
        Real.sqrt (m k : ℝ) ≤ 2 * min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k)) := fun k hk ↦ by
      have hnp : 2 ≤ (n : ℝ) * p k := ((div_le_iff₀ hn_pos).mp
        (le_of_not_gt (Nat.find_min h_ex (Finset.mem_range.mp hk)))).trans_eq (mul_comm _ _)
      rw [min_eq_right ((Real.sqrt_le_left (by linarith)).mpr (by nlinarith))]
      exact sqrt_bucketCard_two_le hf_pos hf_anti hn hnp
    rw [Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun k hk ↦ (hpt k hk).1, Finset.sum_le_sum fun k hk ↦ (hpt k hk).2⟩
  have hPsmall_cmp : (1 / 2 : ℝ) * (∑' k : ℕ, if N ≤ k then (n : ℝ) * p k else 0) ≤
        (∑' k : ℕ, if N ≤ k then min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k)) else 0) ∧
      (∑' k : ℕ, if N ≤ k then min ((n : ℝ) * p k) (Real.sqrt ((n : ℝ) * p k)) else 0) ≤
        ∑' k : ℕ, if N ≤ k then (n : ℝ) * p k else 0 := by
    have hL := summable_ite_ge (hp_sum.mul_left (n : ℝ)) N
    have hPs := summable_ite_ge hpsi_sum N
    refine ⟨?_, hPs.tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact min_le_left _ _; exact le_rfl]) hL⟩
    rw [← tsum_mul_left]; refine (hL.mul_left (1 / 2 : ℝ)).tsum_le_tsum (fun k ↦ ?_) hPs
    split_ifs with hk
    · have := hsmall k hk
      have hnn : 0 ≤ (n : ℝ) * p k := mul_nonneg hn_pos.le (levelMeasure_nonneg f k)
      exact le_min (by linarith) ((Real.le_sqrt (by linarith) hnn).mpr (by nlinarith))
    · simp
  have hGsmall_cmp : (1 / 2 : ℝ) * (∑' k : ℕ, if N ≤ k then (m k : ℝ) else 0) ≤
        (∑' k : ℕ, if N ≤ k then Real.sqrt (m k : ℝ) else 0) ∧
      (∑' k : ℕ, if N ≤ k then Real.sqrt (m k : ℝ) else 0) ≤
        ∑' k : ℕ, if N ≤ k then (m k : ℝ) else 0 := by
    have hM := summable_ite_ge hm_sum N; have hGs := summable_ite_ge hmsq_sum N
    refine ⟨?_, hGs.tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact sqrt_nat_le_self _; exact le_rfl]) hM⟩
    rw [← tsum_mul_left]; refine (hM.mul_left (1 / 2 : ℝ)).tsum_le_tsum (fun k ↦ ?_) hGs
    split_ifs with hk
    · have := hsmall k hk; have := (bucketCard_canonicalWeights_bounds hf_pos hf_anti hn k).2
      exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by nlinarith)
    · simp
  have htail_diff := canonicalWeights_tail_sum_bounds hf_pos hf_anti hf0 hn N
  have h1_psi : 1 ≤ psiFn f n := one_le_psiFn hf_pos hf_anti hf0 hn
  have h1_gs : 1 ≤ growthSum (canonicalWeights f n) :=
    ((Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)) : (1 : ℝ) ≤ Real.sqrt n).trans
      (sqrt_le_growthSum _)
  exact ⟨by linarith, by linarith⟩

private lemma bucketCard_restrictTuple_eq {n : ℕ} (θ : Fin n → ℝ) (U : Finset (Fin n)) (k : ℤ) :
    bucketCard (restrictTuple θ U) k = (U.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = k)).card := by
  classical
  rw [bucketCard_def]; let e := U.orderEmbOfFin rfl
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem U rfl j,
      by simpa [restrictTuple_apply] using mem_weightBucket_iff_floor.mp hj⟩)
    (fun _ _ _ _ h ↦ e.injective h) (fun i hi ↦ ?_)
  rcases Finset.mem_filter.mp hi with ⟨hiU, hfl⟩
  let j := (U.orderIsoOfFin rfl).symm ⟨i, hiU⟩
  have hej : e j = i :=
    congrArg Subtype.val (OrderIso.apply_symm_apply (U.orderIsoOfFin rfl) ⟨i, hiU⟩)
  exact ⟨j, by rw [mem_weightBucket_iff_floor, restrictTuple_apply, hej]; exact hfl, hej⟩

private lemma growthSum_restrictTuple_subset_insert_le {n : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 ≤ -Real.log (θ i)) {S S' : Finset (Fin n)} {i₀ : Fin n}
    (hsub : S ⊆ insert i₀ S') :
    growthSum (restrictTuple θ S) ≤ growthSum (restrictTuple θ S') + 1 := by
  classical
  rw [growthSum_eq_tsum_nat_of_nonneg (fun j ↦ by rw [restrictTuple_apply]; exact hθ _),
      growthSum_eq_tsum_nat_of_nonneg (fun j ↦ by rw [restrictTuple_apply]; exact hθ _)]
  let k₀ : ℕ := ⌊-Real.log (θ i₀)⌋₊
  have hk0 : (k₀ : ℤ) = ⌊-Real.log (θ i₀)⌋ := Int.natCast_floor_eq_floor (hθ i₀)
  have h1 : Summable (fun k : ℕ ↦ if k = k₀ then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
  rw [← tsum_ite_eq k₀ (fun _ ↦ (1 : ℝ)),
    ← (summable_bucketCard_nat (restrictTuple θ S')).2.tsum_add h1]
  refine (summable_bucketCard_nat (restrictTuple θ S)).2.tsum_le_tsum (fun k ↦ ?_)
    ((summable_bucketCard_nat (restrictTuple θ S')).2.add h1)
  rw [bucketCard_restrictTuple_eq, bucketCard_restrictTuple_eq]
  by_cases hk : k = k₀
  · simp only [hk, ite_true]
    have hsub_k : S.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ)) ⊆
        insert i₀ (S'.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))) := fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨hiS, hfl⟩
      rcases Finset.mem_insert.mp (hsub hiS) with rfl | hiS'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hiS', hfl⟩)
    have hle : (S.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))).card ≤
        (S'.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))).card + 1 :=
      (Finset.card_le_card hsub_k).trans (Finset.card_insert_le _ _)
    have hle' : ((S.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))).card : ℝ) ≤
        ((S'.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))).card : ℝ) + 1 := by
      exact_mod_cast hle
    refine (Real.sqrt_le_sqrt hle').trans ((Real.sqrt_le_left (by positivity)).mpr ?_)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ)
      (S'.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))).card),
      Real.sqrt_nonneg ((S'.filter (fun i ↦ ⌊-Real.log (θ i)⌋ = (k₀ : ℤ))).card : ℝ)]
  · simp only [hk, ite_false, add_zero]
    refine Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_))
    rcases Finset.mem_filter.mp hi with ⟨hiS, hfl⟩
    rcases Finset.mem_insert.mp (hsub hiS) with rfl | hiS'
    · exact absurd (Int.ofNat.inj (hfl.symm.trans hk0.symm)) hk
    · exact Finset.mem_filter.mpr ⟨hiS', hfl⟩

/-- Tail-bucket bound from Proposition 2.4's proof (used in Theorem 3.13, Step 1): for
$\varepsilon \in (0, 1)$, $n \ge 1$, and $S_{n,\varepsilon} = \{i \in \mathrm{Fin}\, n :
\lfloor (1 - \varepsilon) n \rfloor \le i\}$, the restricted growth-rate sum satisfies
$$\sum_{k} \sqrt{m_k^{(n,\varepsilon)}} \le 3 + 2 \sum_{k \ge k_\varepsilon}
\sqrt{n \, \mathrm{Leb}(A_k \cap [1 - \varepsilon, 1))}$$
where $k_\varepsilon = \lfloor -\log f(1 - \varepsilon) \rfloor$. -/
theorem growthSum_canonicalWeights_tail_le {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hp_anti : Antitone (levelMeasure f))
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    let n_ε : ℕ := ⌊(1 - ε) * (n : ℝ)⌋₊
    let tailSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n_ε ≤ i.val)
    let k_ε : ℕ := ⌊-Real.log (f (1 - ε))⌋₊
    growthSum (restrictTuple (canonicalWeights f n) tailSet) ≤
      3 + 2 * ∑' k : ℕ, if k_ε ≤ k then
        Real.sqrt ((n : ℝ) * volume.real (levelSet f k ∩ Ico (1 - ε) 1)) else 0 := by
  classical
  intro n_ε tailSet k_ε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcw_nn := canonicalWeights_neg_log_nonneg hf_pos hf_anti hf0 hn
  let tailStrict : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ 1 - ε ≤ (i : ℝ) / (n : ℝ))
  have hstep1 : growthSum (restrictTuple (canonicalWeights f n) tailSet) ≤
      growthSum (restrictTuple (canonicalWeights f n) tailStrict) + 1 := by
    by_cases hlt : n_ε < n
    · refine growthSum_restrictTuple_subset_insert_le hcw_nn (i₀ := ⟨n_ε, hlt⟩) fun i hi ↦ ?_
      rcases eq_or_lt_of_le (Finset.mem_filter.mp hi).2 with heq | hgt
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq.symm))
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (le_div_iff₀ hn_pos).mpr ?_⟩)
        have : (n_ε + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
        linarith [Nat.lt_floor_add_one ((1 - ε) * (n : ℝ))]
    · exact growthSum_restrictTuple_subset_insert_le hcw_nn (i₀ := ⟨0, hn⟩)
        fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
  suffices hstrict : growthSum (restrictTuple (canonicalWeights f n) tailStrict) ≤
      2 + 2 * ∑' k : ℕ, if k_ε ≤ k then
        Real.sqrt ((n : ℝ) * volume.real (levelSet f k ∩ Ico (1 - ε) 1)) else 0 by linarith
  have hmono := monotoneOn_neg_log hf_pos hf_anti
  have h1e_mem : 1 - ε ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  let m' : ℕ → ℕ := fun k ↦ bucketCard (restrictTuple (canonicalWeights f n) tailStrict) (k : ℤ)
  let m : ℕ → ℕ := fun k ↦ bucketCard (canonicalWeights f n) (k : ℤ)
  let p' : ℕ → ℝ := fun k ↦ volume.real (levelSet f k ∩ Ico (1 - ε) 1)
  have hgt_sub : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → (k_ε : ℝ) + 1 ≤ -Real.log (f x) → 1 - ε ≤ x :=
    fun hx hge ↦ by
      by_contra hlt; push Not at hlt
      linarith [hmono hx h1e_mem hlt.le, Nat.lt_floor_add_one (-Real.log (f (1 - ε)))]
  have hp'_eq : ∀ k, k_ε < k → p' k = levelMeasure f k := fun k hk ↦ by
    have hsub : levelSet f k ⊆ Ico (1 - ε) 1 := fun _ hx ↦ let hx' := mem_levelSet_iff.mp hx
      ⟨hgt_sub (Ioo_subset_Ico_self hx'.1)
        ((by exact_mod_cast hk : (k_ε : ℝ) + 1 ≤ k).trans hx'.2.1), hx'.1.2⟩
    simp [p', levelMeasure_def, Set.inter_eq_left.mpr hsub]
  have hm'_zero : ∀ k, k < k_ε → m' k = 0 := fun k hk ↦ by
    change bucketCard _ _ = 0
    rw [bucketCard_restrictTuple_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; rcases Finset.mem_filter.mp hi with ⟨hit, hfl⟩
    have h1 := Int.floor_mono (hmono h1e_mem (div_n_mem_Ico hn i) (Finset.mem_filter.mp hit).2)
    dsimp only at h1
    rw [← Int.natCast_floor_eq_floor (neg_log_nonneg hf_pos hf_anti hf0 h1e_mem)] at h1
    rw [canonicalWeights_apply] at hfl; omega
  have hm'_eq : ∀ k, k_ε < k → m' k = m k := fun k hk ↦ by
    change bucketCard _ _ = bucketCard _ _
    rw [bucketCard_restrictTuple_eq, bucketCard_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_weightBucket_iff_floor, tailStrict]
    refine ⟨fun h ↦ h.2, fun hfl ↦ ⟨hgt_sub (div_n_mem_Ico hn i) ?_, hfl⟩⟩
    have hle := Int.floor_le (-Real.log (canonicalWeights f n i))
    rw [hfl, Int.cast_natCast, canonicalWeights_apply] at hle
    exact (by exact_mod_cast hk : (k_ε : ℝ) + 1 ≤ k).trans hle
  have hm'_ke_le : (m' k_ε : ℝ) ≤ (n : ℝ) * p' k_ε + 1 := by
    have heq : m' k_ε = (Finset.univ.filter (fun i : Fin n ↦
        ((i : ℝ) / (n : ℝ)) ∈ levelSet f k_ε ∩ Ico (1 - ε) 1)).card := by
      change bucketCard _ _ = _; rw [bucketCard_restrictTuple_eq]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tailStrict, Set.mem_inter_iff,
        mem_levelSet_iff, canonicalWeights_apply]
      have hlt1 := (div_n_mem_Ico hn i).2
      refine ⟨fun ⟨hge, hfl⟩ ↦ ?_, fun ⟨⟨_, hbd⟩, ⟨hge, _⟩⟩ ↦
        ⟨hge, Int.floor_eq_iff.mpr (by rwa [Int.cast_natCast])⟩⟩
      have hiff := Int.floor_eq_iff.mp hfl; rw [Int.cast_natCast] at hiff
      exact ⟨⟨⟨lt_of_lt_of_le (by linarith [hε.2]) hge, hlt1⟩, hiff⟩, ⟨hge, hlt1⟩⟩
    rw [heq]; exact (ordConnected_lattice_count_bounds
      ((levelSet_ordConnected hf_pos hf_anti k_ε).inter ordConnected_Ico)
      (fun _ hx ↦ ⟨le_trans (by linarith [hε.2]) hx.2.1, hx.2.2⟩) hn).2
  have hgs_eq : growthSum (restrictTuple (canonicalWeights f n) tailStrict) =
      ∑' k : ℕ, if k_ε ≤ k then Real.sqrt (m' k : ℝ) else 0 := by
    rw [growthSum_eq_tsum_nat_of_nonneg (fun j ↦ by rw [restrictTuple_apply]; exact hcw_nn _)]
    refine tsum_congr fun k ↦ ?_; split_ifs with hk
    · rfl
    · rw [show bucketCard _ (k : ℤ) = 0 from hm'_zero k (by omega), Nat.cast_zero, Real.sqrt_zero]
  obtain ⟨hp_sum, _⟩ := tsum_levelMeasure_eq_one hf_pos hf_anti hf0
  have h_ex : ∃ K : ℕ, k_ε + 1 ≤ K ∧ levelMeasure f K < 2 / (n : ℝ) := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hp_sum.tendsto_atTop_zero).2 (2 / (n : ℝ)) (by positivity))
    exact ⟨max (k_ε + 1) K, le_max_left _ _, hK _ (le_max_right _ _)⟩
  let N' : ℕ := Nat.find h_ex
  have hN'_ge : k_ε + 1 ≤ N' := (Nat.find_spec h_ex).1
  obtain ⟨_, hm'sq_sum⟩ := summable_bucketCard_nat (restrictTuple (canonicalWeights f n) tailStrict)
  obtain ⟨hm_sum, hmsq_sum⟩ := summable_bucketCard_nat (canonicalWeights f n)
  have hsum_rhs : Summable (fun k : ℕ ↦ Real.sqrt ((n : ℝ) * p' k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ by
      rw [Real.sqrt_mul hn_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        ((levelMeasure_def f k).symm ▸ measureReal_mono Set.inter_subset_left
          (volume_levelSet_ne_top f k))) (Real.sqrt_nonneg _))
      (hsumm.mul_left (Real.sqrt (n : ℝ)))
  rw [hgs_eq, tsum_ite_split hm'sq_sum (Nat.le_succ k_ε), Nat.Ico_succ_singleton,
    Finset.sum_singleton, tsum_ite_split hm'sq_sum hN'_ge,
    tsum_ite_split hsum_rhs (Nat.le_succ k_ε), Nat.Ico_succ_singleton,
    Finset.sum_singleton, tsum_ite_split hsum_rhs hN'_ge]
  have hpart1 : Real.sqrt (m' k_ε : ℝ) ≤ 1 + 2 * Real.sqrt ((n : ℝ) * p' k_ε) := by
    have hnn : 0 ≤ (n : ℝ) * p' k_ε := mul_nonneg hn_pos.le measureReal_nonneg
    have hsq1 : Real.sqrt ((n : ℝ) * p' k_ε + 1) ≤ 1 + Real.sqrt ((n : ℝ) * p' k_ε) :=
      (Real.sqrt_le_left (by positivity)).mpr
        (by nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg ((n : ℝ) * p' k_ε)])
    linarith [Real.sqrt_le_sqrt hm'_ke_le, Real.sqrt_nonneg ((n : ℝ) * p' k_ε)]
  have hpart2 : ∑ k ∈ Finset.Ico (k_ε + 1) N', Real.sqrt (m' k : ℝ) ≤
      2 * ∑ k ∈ Finset.Ico (k_ε + 1) N', Real.sqrt ((n : ℝ) * p' k) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    rw [hm'_eq k (by omega), hp'_eq k (by omega)]
    have hbig : 2 / (n : ℝ) ≤ levelMeasure f k := by
      by_contra hlt; push Not at hlt; exact Nat.find_min h_ex hk2 ⟨hk1, hlt⟩
    exact (sqrt_bucketCard_two_le hf_pos hf_anti hn
      (((div_le_iff₀ hn_pos).mp hbig).trans_eq (mul_comm _ _))).2
  have hpart3 : (∑' k : ℕ, if N' ≤ k then Real.sqrt (m' k : ℝ) else 0) ≤
      1 + 2 * ∑' k : ℕ, if N' ≤ k then Real.sqrt ((n : ℝ) * p' k) else 0 := by
    have hcongr : (∑' k : ℕ, if N' ≤ k then Real.sqrt (m' k : ℝ) else 0) =
        ∑' k : ℕ, if N' ≤ k then Real.sqrt (m k : ℝ) else 0 :=
      tsum_congr fun k ↦ by split_ifs with hk <;> [rw [hm'_eq k (by omega)]; rfl]
    rw [hcongr]
    have hGs_le_M : (∑' k : ℕ, if N' ≤ k then Real.sqrt (m k : ℝ) else 0) ≤
        ∑' k : ℕ, if N' ≤ k then (m k : ℝ) else 0 :=
      (summable_ite_ge hmsq_sum N').tsum_le_tsum
        (fun k ↦ by split_ifs <;> [exact sqrt_nat_le_self _; exact le_rfl])
        (summable_ite_ge hm_sum N')
    have hM_le_L : (∑' k : ℕ, if N' ≤ k then (m k : ℝ) else 0) ≤
        (∑' k : ℕ, if N' ≤ k then (n : ℝ) * levelMeasure f k else 0) + 1 :=
      (canonicalWeights_tail_sum_bounds hf_pos hf_anti hf0 hn N').2
    have hL_le : (∑' k : ℕ, if N' ≤ k then (n : ℝ) * levelMeasure f k else 0) ≤
        2 * ∑' k : ℕ, if N' ≤ k then Real.sqrt ((n : ℝ) * p' k) else 0 := by
      rw [← tsum_mul_left]
      refine (summable_ite_ge (hp_sum.mul_left (n : ℝ)) N').tsum_le_tsum (fun k ↦ ?_)
        ((summable_ite_ge hsum_rhs N').mul_left 2)
      split_ifs with hk
      · rw [hp'_eq k (by omega)]
        have hnp : (n : ℝ) * levelMeasure f k < 2 := by
          have := (lt_div_iff₀ hn_pos).mp
            (lt_of_le_of_lt (hp_anti hk) (Nat.find_spec h_ex).2)
          linarith
        have hnn : 0 ≤ (n : ℝ) * levelMeasure f k := mul_nonneg hn_pos.le (levelMeasure_nonneg f k)
        exact (Real.mul_self_sqrt hnn).symm.trans_le <| mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_left (by norm_num)).mpr (by linarith)) (Real.sqrt_nonneg _)
      · simp
    linarith
  linarith

/-! ### Section 3: Lemma 2.8 (Summability Criterion for the $\sqrt{n}$ Regime) -/

/-- Lemma 2.8 (`lem: summable condition for sqrt n regime`): assuming `Summable (levelMeasure f)`,
$\psi_f(n) = O(\sqrt{n})$ holds if and only if $\sum_{k \ge 0} \sqrt{p_k} < \infty$. -/
theorem psiFn_isBigO_sqrt_iff_summable_sqrt {f : ℝ → ℝ} (hp_sum : Summable (levelMeasure f)) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → psiFn f n ≤ C * Real.sqrt (n : ℝ)) ↔
      Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)) := by
  constructor
  · rintro ⟨C, _, hC⟩
    refine summable_of_sum_range_le (fun _ ↦ Real.sqrt_nonneg _) (c := C) fun K ↦ ?_
    let n : ℕ := max 1 ((Finset.range K).sup
      fun k ↦ if 0 < levelMeasure f k then ⌈(levelMeasure f k)⁻¹⌉₊ else 1)
    have hn : 1 ≤ n := le_max_left _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hterm : ∀ k ∈ Finset.range K, Real.sqrt (n : ℝ) * Real.sqrt (levelMeasure f k) =
        min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k)) := fun k hk ↦ by
      rw [← Real.sqrt_mul hn_pos.le]
      rcases eq_or_lt_of_le (levelMeasure_nonneg f k) with h0 | hpos
      · simp [← h0]
      · symm; refine min_eq_right ((Real.sqrt_le_left (by positivity)).mpr ?_)
        have hceil : ⌈(levelMeasure f k)⁻¹⌉₊ ≤ n := le_trans (by
          have := Finset.le_sup (f := fun j ↦
            if 0 < levelMeasure f j then ⌈(levelMeasure f j)⁻¹⌉₊ else 1) hk
          rwa [ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at this) (le_max_right _ _)
        have h1 : (levelMeasure f k)⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have hnp : 1 ≤ (n : ℝ) * levelMeasure f k := by
          have := mul_le_mul_of_nonneg_right h1 hpos.le; rwa [inv_mul_cancel₀ hpos.ne'] at this
        nlinarith
    have hsum_le : Real.sqrt (n : ℝ) * ∑ k ∈ Finset.range K, Real.sqrt (levelMeasure f k) ≤
        psiFn f n := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, psiFn_def]
      exact (summable_psiTerm (levelMeasure_nonneg f) hp_sum n).sum_le_tsum (Finset.range K)
        fun k _ ↦ le_min (mul_nonneg hn_pos.le (levelMeasure_nonneg f k)) (Real.sqrt_nonneg _)
    nlinarith [hsum_le.trans (hC n hn)]
  · intro hsq
    refine ⟨(∑' k : ℕ, Real.sqrt (levelMeasure f k)) + 1,
      add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _) one_pos, fun n _ ↦ ?_⟩
    rw [psiFn_def]
    have hle := (summable_psiTerm (levelMeasure_nonneg f) hp_sum n).tsum_le_tsum
      (fun k ↦ by rw [← Real.sqrt_mul (Nat.cast_nonneg n)]; exact min_le_right _ _) (hsq.mul_left _)
    rw [tsum_mul_left] at hle; nlinarith [Real.sqrt_nonneg (n : ℝ)]

end Papers.arxiv_2610_30382
