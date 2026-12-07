module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and
Dacheng Tao, "When Weak Submodularity Meets Matroids: How Does Standard Greedy
Behave?", arXiv:2610.26967 (v2), https://arxiv.org/abs/2610.26967v2. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2610_26967.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Universal Lower Bounds for Forward Greedy under Weak Submodularity

Universal rank-dependent and endpoint approximation guarantees for standard forward greedy
maximization of normalized monotone `γ`-weakly submodular functions under matroid constraints:

1. **Sequence quantities and basic identities (`greedyVal`, `greedyGain`, `weightedGain`,
   `prefixSum`)**: step values $F_t = f(S_t)$, marginal gains $d_t = F_t - F_{t-1}$, weighted
   gains $W_t = \sum_{i=1}^t i d_i$, prefix sums $K_t = \sum_{j < t} F_j$, the Abel identity
   $W_t = t F_t - K_t$, and $F_t \le W_t$.
2. **Optimal-base ordering and prefix recurrence**: inductive basis-exchange ordering
   `exists_optimal_base_ordering`, delayed marginal bound `delayed_marginal_le`, prefix OPT
   inequalities `prefix_opt_le` and `prefix_opt_terminal_le`, and `recurrence_aggregation`.
3. **Universal and endpoint lower bounds and comparison**: `universal_lower_of_seq`,
   `greedyApproxRatio_ge_universal`, `endpoint_lower_of_seq`, `greedyApproxRatio_ge_endpoint`,
   `greedyApproxRatio_ge_universal_max_endpoint`, and strict improvement over
   `0.4 * γ ^ 2 / (1 + √(γ * r))`.

## Main declarations

* `greedyVal`, `greedyGain`, `weightedGain`, `prefixSum`, `greedyGain_nonneg`,
  `weightedGain_eq_mul_sub_prefixSum`, `greedyVal_le_weightedGain`.
* `exists_optimal_base_ordering`, `ordering_mem_indep_prefix`, `delayed_marginal_le`,
  `prefix_opt_le`, `prefix_opt_terminal_le`, `recurrence_aggregation`.
* `universal_lower_of_seq`, `greedyApproxRatio_ge_universal`, `endpoint_lower_of_seq`,
  `greedyApproxRatio_ge_endpoint`, `greedyApproxRatio_ge_universal_max_endpoint`,
  `lower_strict_gt_gatmiry`, `greedyApproxRatio_gt_gatmiry`.

## Source correspondence

From `Zhang_Greedy_Weak_Submodularity_arXiv.tex`
(`arXiv:2610.26967v2`, Section 4.1 `\label{sec:lower-bounds}` and Appendix B.1–B.7):
`\label{lem:basic-identities}`, `\label{lem:delayed}`/`\label{eq:delayed}`,
`\label{lem:prefix}`/`\label{eq:prefix-main}`/`\label{eq:prefix-terminal}`,
`\label{lem:recurrence}`/`\label{eq:recurrence-conclusion}`,
`\label{thm:lower}`/`\label{eq:main-lower}`,
`\label{thm:endpoint}`/`\label{eq:endpoint-lower}`/`\label{add_1}`, and
`\label{lem:lower-comparison}`/`\label{eq:lower-comparison}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

/-! ### 1. Sequence Quantities and Basic Identities -/

section SequenceQuantities

variable {U : Type*}

/-- Objective value `F_t = f (S t)` at step `t` of a sequence `S : ℕ → Finset U`. -/
def greedyVal (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) : ℝ := f (S t)

/-- Definitional equality for `greedyVal`. -/
theorem greedyVal_def (f : Finset U → ℝ) (S : ℕ → Finset U) : greedyVal f S = fun t ↦ f (S t) :=
  rfl

/-- Pointwise evaluation of `greedyVal`. -/
@[simp, grind =] theorem greedyVal_apply (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    greedyVal f S t = f (S t) := rfl

/-- Stepwise marginal gain `d_t = f (S t) - f (S (t - 1))` at step `t`. -/
def greedyGain (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) : ℝ := f (S t) - f (S (t - 1))

/-- Definitional equality for `greedyGain`. -/
theorem greedyGain_def (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    greedyGain f S t = f (S t) - f (S (t - 1)) := rfl

/-- At index `0`, `greedyGain f S 0 = 0`. -/
@[simp, grind =] theorem greedyGain_zero (f : Finset U → ℝ) (S : ℕ → Finset U) :
    greedyGain f S 0 = 0 := sub_self _

/-- Step evaluation `greedyGain f S (t + 1) = f (S (t + 1)) - f (S t)`. -/
@[simp, grind =] theorem greedyGain_succ (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    greedyGain f S (t + 1) = f (S (t + 1)) - f (S t) := rfl

/-- Weighted gain sum `W_t = ∑ i ∈ Icc 1 t, i * d_i`. -/
def weightedGain (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * greedyGain f S i

/-- Definitional equality for `weightedGain`. -/
theorem weightedGain_def (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    weightedGain f S t = ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * greedyGain f S i := rfl

/-- At index `0`, `weightedGain f S 0 = 0`. -/
@[simp, grind =] theorem weightedGain_zero (f : Finset U → ℝ) (S : ℕ → Finset U) :
    weightedGain f S 0 = 0 := by simp [weightedGain_def]

private lemma sum_Icc_one_succ (g : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), g i = ∑ i ∈ Finset.Icc 1 t, g i + g (t + 1) := by
  have h : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- Recurrence for `weightedGain` at `t + 1`. -/
@[simp, grind =] theorem weightedGain_succ (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    weightedGain f S (t + 1) =
      weightedGain f S t + ((t + 1 : ℕ) : ℝ) * greedyGain f S (t + 1) := by
  rw [weightedGain_def, weightedGain_def, sum_Icc_one_succ]

/-- Prefix sum `K_t = ∑ j ∈ range t, F_j` of objective values strictly before step `t`. -/
def prefixSum (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, greedyVal f S j

/-- Definitional equality for `prefixSum`. -/
theorem prefixSum_def (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    prefixSum f S t = ∑ j ∈ Finset.range t, greedyVal f S j := rfl

/-- At index `0`, `prefixSum f S 0 = 0`. -/
@[simp, grind =] theorem prefixSum_zero (f : Finset U → ℝ) (S : ℕ → Finset U) :
    prefixSum f S 0 = 0 := by simp [prefixSum_def]

/-- Recurrence for `prefixSum` at `t + 1`. -/
@[simp, grind =] theorem prefixSum_succ (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    prefixSum f S (t + 1) = prefixSum f S t + greedyVal f S t := by
  rw [prefixSum_def, prefixSum_def, Finset.sum_range_succ]

/-- Abel summation identity `W_t = t * F_t - K_t` for any function `f` and sequence `S`. -/
theorem weightedGain_eq_mul_sub_prefixSum (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    weightedGain f S t = (t : ℝ) * greedyVal f S t - prefixSum f S t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [weightedGain_succ, ih, prefixSum_succ, greedyGain_succ]; simp only [greedyVal_apply]
    push_cast; ring

private lemma sum_range_mul_greedyGain_eq (f : Finset U → ℝ) (S : ℕ → Finset U) (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j + 1 : ℕ) : ℝ) * greedyGain f S (j + 1) = weightedGain f S t := by
  induction t with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, weightedGain_succ]

end SequenceQuantities

section BasicIdentities

variable {U : Type*} [DecidableEq U] {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
  {S : ℕ → Finset U}

/-- Along a standard forward greedy sequence for a monotone objective `f`, every step gain
`greedyGain f S t` (`t ≤ r`) is nonnegative. -/
theorem greedyGain_nonneg (hS : IsForwardGreedySeq M f r S) (hf_mono : Monotone f)
    {t : ℕ} (htr : t ≤ r) : 0 ≤ greedyGain f S t := by
  rw [greedyGain_def]; exact sub_nonneg.mpr (hf_mono (hS.mono (Nat.sub_le t 1) htr))

private lemma sum_range_greedyGain_eq (hS : IsForwardGreedySeq M f r S) (hf0 : f ∅ = 0) (t : ℕ) :
    ∑ k ∈ Finset.range t, greedyGain f S (k + 1) = greedyVal f S t := by
  induction t with
  | zero => simp [greedyVal_apply, hS.init, hf0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, greedyVal_apply, greedyVal_apply, greedyGain_succ]; ring

private lemma marginalReturn_le_greedyGain_succ (hS : IsForwardGreedySeq M f r S)
    {t : ℕ} (htr : t < r) {e : U} (he_not : e ∉ S t)
    (he_ind : M.Indep (insert e (S t) : Set U)) :
    marginalReturn f e (S t) ≤ greedyGain f S (t + 1) := by
  have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
  have ht1r : t + 1 ≤ r := Nat.succ_le_of_lt htr
  have hs_eq := greedySeq_eq_insert_greedyStepElem hS ht1 ht1r
  rw [Nat.add_sub_cancel] at hs_eq
  have hmax := greedyStepElem_max hS ht1 ht1r
    (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
  rw [Nat.add_sub_cancel] at hmax
  exact hmax.trans_eq (by rw [marginalReturn_def, ← hs_eq, greedyGain_succ])

/-- Along a standard forward greedy sequence for a normalized monotone objective `f`,
`greedyVal f S t ≤ weightedGain f S t` for every `t ≤ r`. -/
theorem greedyVal_le_weightedGain (hS : IsForwardGreedySeq M f r S) (hf_mono : Monotone f)
    (hf0 : f ∅ = 0) {t : ℕ} (htr : t ≤ r) :
    greedyVal f S t ≤ weightedGain f S t := by
  have hsum_eq : ∑ i ∈ Finset.Icc 1 t, greedyGain f S i = greedyVal f S t := by
    clear htr hf_mono
    induction t with
    | zero => simp [greedyVal_apply, hS.init, hf0]
    | succ k ih =>
      rw [sum_Icc_one_succ, ih, greedyVal_apply, greedyVal_apply, greedyGain_succ]; ring
  rw [← hsum_eq, weightedGain_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.mem_Icc.mp hi).1 : (1 : ℝ) ≤ i)
    (greedyGain_nonneg hS hf_mono ((Finset.mem_Icc.mp hi).2.trans htr))

end BasicIdentities

/-! ### 2. Optimal-Base Ordering -/

section OptimalBaseOrdering

private lemma base_card_eq_rank {U : Type*} {M : Matroid U} {r : ℕ} (hr : M.rank = r)
    {B : Finset U} (hB : M.IsBase (B : Set U)) : B.card = r := by
  have hne : M.eRank ≠ ⊤ := by
    rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]; exact ENat.natCast_ne_top B.card
  exact Nat.cast_injective (R := ℕ∞) (by
    rw [← Set.encard_coe_eq_coe_finsetCard, hB.encard_eq_eRank, ← hr, M.rank_def,
      ENat.natCast_toNat hne])

private lemma filter_ge_fin_eq_empty (m : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ m ≤ j.val) = ∅ := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_le]; exact j.isLt

private lemma card_filter_ge_fin (r t : ℕ) :
    (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).card = r - t := by
  rw [← Nat.card_Ico t r]
  refine Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
  obtain ⟨htm, hmr⟩ := Finset.mem_Ico.mp hm
  exact ⟨⟨m, hmr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm⟩, rfl⟩

variable {U : Type*} [DecidableEq U]

private lemma ordering_step_exchange {M : Matroid U} {f : Finset U → ℝ} {r k : ℕ}
    {S : ℕ → Finset U} (hr : M.rank = r) (hS : IsForwardGreedySeq M f r S) (hk : k < r)
    {R : Finset U} (hR_card : R.card = r - k)
    (hBase : M.IsBase ((S k ∪ R : Finset U) : Set U)) :
    ∃ y ∈ R, (R.erase y).card = r - (k + 1) ∧
      M.IsBase ((S (k + 1) ∪ R.erase y : Finset U) : Set U) := by
  have hk1 : k + 1 ≤ r := Nat.succ_le_of_lt hk
  obtain ⟨B', hB', hSB', hB'sub⟩ := (hS.indep hk1).exists_isBase_subset_union_isBase hBase
  have hB'fin : B' ⊆ ((S (k + 1) ∪ R : Finset U) : Set U) := fun x hx ↦ by
    rcases hB'sub hx with hxS | hxSR
    · exact Finset.mem_coe.mpr (Finset.mem_union_left R hxS)
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hxSR) with hxSk | hxR
      · exact Finset.mem_coe.mpr (Finset.mem_union_left R (hS.mono (Nat.le_succ k) hk1 hxSk))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hxR)
  have hfin : B'.Finite := (S (k + 1) ∪ R).finite_toSet.subset hB'fin
  let Bf : Finset U := hfin.toFinset
  have hBf_base : M.IsBase (Bf : Set U) := (hfin.coe_toFinset).symm ▸ hB'
  have hSBf : S (k + 1) ⊆ Bf := fun x hx ↦ hfin.mem_toFinset.mpr (hSB' hx)
  let R' : Finset U := Bf \ S (k + 1)
  have hR'_sub : R' ⊆ R := fun x hx ↦
    (Finset.mem_union.mp (Finset.mem_coe.mp (hB'fin
      (hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)))).resolve_left (Finset.mem_sdiff.mp hx).2
  have hR'_card : R'.card = r - (k + 1) := by
    rw [Finset.card_sdiff_of_subset hSBf, base_card_eq_rank hr hBf_base, hS.card_eq hk1]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hR'_sub, hR_card, hR'_card]; omega : (R \ R').card = 1)
  have hy_diff : y ∈ R \ R' := hy_eq ▸ Finset.mem_singleton_self y
  have hR'_erase : R' = R.erase y := by
    ext z; simp only [Finset.mem_erase]
    refine ⟨fun hz ↦ ⟨fun hzy ↦ (Finset.mem_sdiff.mp hy_diff).2 (hzy ▸ hz), hR'_sub hz⟩,
      fun ⟨hzy, hzR⟩ ↦ by_contra fun hzR' ↦ ?_⟩
    have hz_mem : z ∈ R \ R' := Finset.mem_sdiff.mpr ⟨hzR, hzR'⟩
    rw [hy_eq, Finset.mem_singleton] at hz_mem; exact hzy hz_mem
  exact ⟨y, (Finset.mem_sdiff.mp hy_diff).1, hR'_erase ▸ hR'_card,
    (by rw [← hR'_erase]; exact Finset.union_sdiff_of_subset hSBf : S (k + 1) ∪ R.erase y = Bf) ▸
      hBf_base⟩

private lemma image_filter_snoc (k : ℕ) (o : Fin k → U) (y : U) {t : ℕ} (htk : t ≤ k) :
    let o' : Fin (k + 1) → U := fun j ↦ if hj : j.val < k then o ⟨j.val, hj⟩ else y
    (Finset.univ.filter fun j : Fin (k + 1) ↦ t ≤ j.val).image o' =
      insert y ((Finset.univ.filter fun j : Fin k ↦ t ≤ j.val).image o) := by
  intro o'; ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    dsimp [o']; split_ifs with hjk
    · exact Or.inr ⟨⟨j.val, hjk⟩, hj, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, htk, by simp [o']⟩
    · exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj, by simp [o', j.isLt]⟩

/-- **Optimal base ordering**: for any rank-`r` matroid `M`, forward greedy sequence `S`, and base
`O`, there exists an ordering `o : Fin r → U` of `O` such that `S t ∪ {o j | t ≤ j.val}` is a
base of `M` for every `t ≤ r`. -/
theorem exists_optimal_base_ordering {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hr : M.rank = r) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} (hO : M.IsBase (O : Set U)) :
    ∃ o : Fin r → U, Function.Injective o ∧ Finset.univ.image o = O ∧
      ∀ t ≤ r, M.IsBase
        ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) :
          Set U) := by
  have hbuild : ∀ k ≤ r, ∃ (R : Finset U) (o : Fin k → U),
      R.card = r - k ∧ Function.Injective o ∧ Disjoint (Finset.univ.image o) R ∧
        Finset.univ.image o ∪ R = O ∧
        ∀ t ≤ k, M.IsBase ((S t ∪ (R ∪
          (Finset.univ.filter fun j : Fin k ↦ t ≤ j.val).image o) : Finset U) : Set U) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨O, Fin.elim0, by simpa using base_card_eq_rank hr hO, fun i ↦ i.elim0,
        by simp, by simp, fun t ht ↦ ?_⟩
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      simpa [hS.init, filter_ge_fin_eq_empty 0] using hO
    | succ k ih =>
      intro hk1
      obtain ⟨R, o, hR_card, ho_inj, hdisj, hunionO, hbase⟩ := ih (Nat.le_of_lt hk1)
      have hbase_k : M.IsBase ((S k ∪ R : Finset U) : Set U) := by
        simpa [filter_ge_fin_eq_empty k] using hbase k le_rfl
      obtain ⟨y, hyR, hR'card, hbase_k1⟩ := ordering_step_exchange hr hS hk1 hR_card hbase_k
      let R' : Finset U := R.erase y
      let o' : Fin (k + 1) → U := fun j ↦ if hj : j.val < k then o ⟨j.val, hj⟩ else y
      have hy_not_img : y ∉ Finset.univ.image o := Finset.disjoint_right.mp hdisj hyR
      have ho'_inj : Function.Injective o' := fun a b hab ↦ by
        dsimp [o'] at hab; split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.inj (ho_inj hab))
        · exact absurd (hab ▸ Finset.mem_image_of_mem o (Finset.mem_univ _)) hy_not_img
        · exact absurd (hab.symm ▸ Finset.mem_image_of_mem o (Finset.mem_univ _)) hy_not_img
        · exact Fin.ext (by omega)
      have himg_o' : Finset.univ.image o' = insert y (Finset.univ.image o) := by
        simpa using image_filter_snoc k o y (Nat.zero_le k)
      refine ⟨R', o', hR'card, ho'_inj, by
        rw [himg_o', Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase y R, hdisj.mono_right (Finset.erase_subset y R)⟩, by
        rw [himg_o', Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hyR, hunionO],
        fun t ht ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | htk
      · simpa only [filter_ge_fin_eq_empty (k + 1), Finset.image_empty, Finset.union_empty] using
          hbase_k1
      · rw [show R' ∪ (Finset.univ.filter fun j : Fin (k + 1) ↦ t ≤ j.val).image o' =
            R ∪ (Finset.univ.filter fun j : Fin k ↦ t ≤ j.val).image o from by
          rw [image_filter_snoc k o y (Nat.lt_succ_iff.mp htk), Finset.union_insert,
            ← Finset.insert_union, Finset.insert_erase hyR]]
        exact hbase t (Nat.lt_succ_iff.mp htk)
  obtain ⟨R, o, hR_card, ho_inj, -, hunionO, hbase⟩ := hbuild r le_rfl
  rw [Nat.sub_self, Finset.card_eq_zero] at hR_card; subst hR_card
  simp only [Finset.union_empty, Finset.empty_union] at hunionO hbase
  exact ⟨o, ho_inj, hunionO, hbase⟩

/-- At any step `t ≤ i.val` along an optimal-base ordering `o`, the element `o i` is not yet in
`S t` and `insert (o i) (S t)` is independent in `M`. -/
theorem ordering_mem_indep_prefix {M : Matroid U} {f : Finset U → ℝ} {r : ℕ}
    {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S) {o : Fin r → U}
    (ho_inj : Function.Injective o)
    (ho_base : ∀ t ≤ r, M.IsBase
      ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) : Set U))
    {i : Fin r} {t : ℕ} (ht : t ≤ i.val) :
    o i ∉ S t ∧ M.Indep (insert (o i) (S t) : Set U) := by
  have htr : t ≤ r := le_of_lt (lt_of_le_of_lt ht i.isLt)
  let T : Finset U := (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o
  have hBt : M.IsBase ((S t ∪ T : Finset U) : Set U) := ho_base t htr
  have hBr : M.IsBase (S r : Set U) := by
    simpa [filter_ge_fin_eq_empty r] using ho_base r le_rfl
  have hcard_eq : (S t ∪ T).card = r := by
    have henc := hBt.encard_eq_encard_of_isBase hBr
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at henc
    rw [henc, hS.card_eq le_rfl]
  have hdisj : Disjoint (S t) T := by
    have hsum := Finset.card_union_add_card_inter (S t) T
    rw [hcard_eq, hS.card_eq htr, Finset.card_image_of_injective _ ho_inj,
      card_filter_ge_fin r t] at hsum
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have hoiT : o i ∈ T :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  have hsub : insert (o i) (S t) ⊆ S t ∪ T :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hoiT, Finset.subset_union_left⟩
  exact ⟨Finset.disjoint_right.mp hdisj hoiT,
    hBt.indep.subset (Finset.coe_insert (o i) (S t) ▸ Finset.coe_subset.mpr hsub)⟩

end OptimalBaseOrdering

/-! ### 3. Delayed Marginal Bound and Prefix Inequalities -/

section DelayedAndPrefix

variable {U : Type*} [DecidableEq U] {M : Matroid U} {f : Finset U → ℝ} {γ : ℝ} {r : ℕ}
  {S : ℕ → Finset U}

/-- **Delayed marginal inequality**: for `i.val + 1 ≤ t ≤ r`, the marginal gain of `o i` at `S t`
satisfies `γ * marginalReturn f (o i) (S t) ≤ (t - i.val + 1) * d_{i+1} - γ * (F_t - F_i)`. -/
theorem delayed_marginal_le (hf_mono : Monotone f) (hws : IsWeaklySubmodular f γ)
    (hS : IsForwardGreedySeq M f r S) {o : Fin r → U} (ho_inj : Function.Injective o)
    (ho_base : ∀ t ≤ r, M.IsBase
      ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) : Set U))
    (i : Fin r) {t : ℕ} (hit : i.val + 1 ≤ t) (htr : t ≤ r) :
    γ * marginalReturn f (o i) (S t) ≤
      ((t - i.val + 1 : ℕ) : ℝ) * greedyGain f S (i.val + 1) -
        γ * (greedyVal f S t - greedyVal f S i.val) := by
  let A : Finset U := S i.val
  let C : Finset U := insert (o i) (S t)
  have hit' : i.val ≤ t := by omega
  have hAt : A ⊆ S t := hS.mono hit' htr
  have hterm_le : ∀ e ∈ C \ A, marginalReturn f e A ≤ greedyGain f S (i.val + 1) := fun e he ↦ by
    obtain ⟨heC, heA⟩ := Finset.mem_sdiff.mp he
    have he_ind : M.Indep (insert e A : Set U) := by
      rcases Finset.mem_insert.mp heC with rfl | heSt
      · exact (ordering_mem_indep_prefix hS ho_inj ho_base le_rfl).2
      · exact (hS.indep htr).subset (Finset.coe_insert e A ▸
          Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨heSt, hAt⟩))
    exact marginalReturn_le_greedyGain_succ hS i.isLt heA he_ind
  have hcard_le : (C \ A).card ≤ t - i.val + 1 := by
    have hsub : C \ A ⊆ insert (o i) (S t \ A) := fun e he ↦ by
      obtain ⟨heC, heA⟩ := Finset.mem_sdiff.mp he
      rcases Finset.mem_insert.mp heC with rfl | heSt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨heSt, heA⟩)
    have h3 : (S t \ A).card = t - i.val := by
      rw [Finset.card_sdiff_of_subset hAt, hS.card_eq htr, hS.card_eq (hit'.trans htr)]
    have := Finset.card_le_card hsub; have := Finset.card_insert_le (o i) (S t \ A); omega
  have hsum_le : ∑ e ∈ C \ A, marginalReturn f e A ≤
      ((t - i.val + 1 : ℕ) : ℝ) * greedyGain f S (i.val + 1) := calc
    ∑ e ∈ C \ A, marginalReturn f e A
        ≤ ∑ _e ∈ C \ A, greedyGain f S (i.val + 1) := Finset.sum_le_sum hterm_le
    _ = ((C \ A).card : ℝ) * greedyGain f S (i.val + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((t - i.val + 1 : ℕ) : ℝ) * greedyGain f S (i.val + 1) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcard_le) (greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt i.isLt))
  have hdecomp : f C - f A =
      marginalReturn f (o i) (S t) + (greedyVal f S t - greedyVal f S i.val) := by
    rw [marginalReturn_def, greedyVal_apply, greedyVal_apply]; ring
  have hws_ac := hws.apply (hAt.trans (Finset.subset_insert (o i) (S t)))
  rw [hdecomp] at hws_ac; linarith

private lemma opt_sub_greedy_le_sum_ordering (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hγ0 : 0 ≤ γ) (S : ℕ → Finset U) {r : ℕ}
    {O : Finset U} {o : Fin r → U} (ho_inj : Function.Injective o)
    (ho_img : Finset.univ.image o = O) (t : ℕ) :
    γ * (f O - greedyVal f S t) ≤ ∑ i : Fin r, marginalReturn f (o i) (S t) := by
  have hws_st := hws.apply (Finset.subset_union_left (s₁ := S t) (s₂ := O))
  have hsdiff : (S t ∪ O) \ S t = O \ S t := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hsum_sdiff :
      ∑ e ∈ O \ S t, marginalReturn f e (S t) = ∑ e ∈ O, marginalReturn f e (S t) :=
    Finset.sum_subset Finset.sdiff_subset fun e heO heNot ↦ marginalReturn_of_mem f
      (by by_contra hnot; exact heNot (Finset.mem_sdiff.mpr ⟨heO, hnot⟩))
  have hsum_img :
      ∑ e ∈ O, marginalReturn f e (S t) = ∑ i : Fin r, marginalReturn f (o i) (S t) := by
    rw [← ho_img, Finset.sum_image (fun a _ b _ hab ↦ ho_inj hab)]
  rw [hsdiff, hsum_sdiff, hsum_img] at hws_st
  have hmul : γ * (f O - greedyVal f S t) ≤ γ * (f (S t ∪ O) - f (S t)) := by
    rw [greedyVal_apply]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hf_mono Finset.subset_union_right) _) hγ0
  exact hmul.trans hws_st

private lemma prefix_opt_bound_aux (hγ0 : 0 ≤ γ) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} {o : Fin r → U} (ho_inj : Function.Injective o)
    (ho_img : Finset.univ.image o = O)
    (ho_base : ∀ t ≤ r, M.IsBase
      ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) : Set U))
    {t : ℕ} (htr : t ≤ r) :
    γ ^ 2 * f O ≤ polyB γ * greedyVal f S t + prefixSum f S t +
      γ * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val),
        marginalReturn f (o i) (S t) := by
  let filtLt : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.val < t
  let filtGe : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ t ≤ i.val
  have hpart : ∑ i : Fin r, marginalReturn f (o i) (S t) =
      (∑ i ∈ filtLt, marginalReturn f (o i) (S t)) +
        (∑ i ∈ filtGe, marginalReturn f (o i) (S t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
      (fun i ↦ i.val < t), show (Finset.univ.filter fun i : Fin r ↦ ¬ i.val < t) = filtGe from by
      ext i; simp [filtGe]]
  have hblocked_le : ∑ i ∈ filtLt, γ * marginalReturn f (o i) (S t) ≤
      ((t : ℝ) + 2) * greedyVal f S t - (1 + γ) * weightedGain f S t := by
    have hterm : ∑ i ∈ filtLt, γ * marginalReturn f (o i) (S t) ≤
        ∑ i ∈ filtLt, (((t - i.val + 1 : ℕ) : ℝ) * greedyGain f S (i.val + 1) -
          γ * (greedyVal f S t - greedyVal f S i.val)) := Finset.sum_le_sum fun i hi ↦
      delayed_marginal_le hf_mono hws hS ho_inj ho_base i (Finset.mem_filter.mp hi).2 htr
    have hbij :
        ∑ i ∈ filtLt, (((t - i.val + 1 : ℕ) : ℝ) * greedyGain f S (i.val + 1) -
          γ * (greedyVal f S t - greedyVal f S i.val)) =
          ∑ j ∈ Finset.range t, (((t - j + 1 : ℕ) : ℝ) * greedyGain f S (j + 1) -
            γ * (greedyVal f S t - greedyVal f S j)) :=
      Finset.sum_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ hab ↦ Fin.ext hab) (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le
          (Finset.mem_range.mp hj) htr⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hsub1 : ∀ j ∈ Finset.range t, ((t - j + 1 : ℕ) : ℝ) * greedyGain f S (j + 1) =
        ((t : ℝ) + 2) * greedyGain f S (j + 1) -
          ((j + 1 : ℕ) : ℝ) * greedyGain f S (j + 1) := fun j hj ↦ by
      rw [show ((t - j + 1 : ℕ) : ℝ) = ((t : ℝ) + 2) - ((j + 1 : ℕ) : ℝ) from by
        rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj))]; push_cast; ring,
        sub_mul]
    refine hterm.trans_eq (hbij.trans ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hsub1, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_range_greedyGain_eq hS hf0 t,
      sum_range_mul_greedyGain_eq f S t, ← prefixSum_def,
      weightedGain_eq_mul_sub_prefixSum f S t]
    ring
  have hopt_mul : γ ^ 2 * (f O - greedyVal f S t) ≤
      γ * ∑ i : Fin r, marginalReturn f (o i) (S t) := by
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_left
      (opt_sub_greedy_le_sum_ordering hf_mono hws hγ0 S ho_inj ho_img t) hγ0
  rw [hpart, mul_add, Finset.mul_sum] at hopt_mul
  have hcomb := hopt_mul.trans (add_le_add hblocked_le le_rfl)
  have hγ_wt : 0 ≤ γ * (weightedGain f S t - greedyVal f S t) :=
    mul_nonneg hγ0 (sub_nonneg.mpr (greedyVal_le_weightedGain hS hf_mono hf0 htr))
  have hrew : ((t : ℝ) + 2) * greedyVal f S t - (1 + γ) * weightedGain f S t +
      γ ^ 2 * greedyVal f S t = polyB γ * greedyVal f S t + prefixSum f S t -
      γ * (weightedGain f S t - greedyVal f S t) := by
    rw [polyB_def, weightedGain_eq_mul_sub_prefixSum f S t]; ring
  linarith

/-- **Main prefix recurrence inequality**: for every `t < r`,
`γ ^ 2 * f O ≤ polyB γ * greedyVal f S t + prefixSum f S t + γ * (r - t) * greedyGain f S (t + 1)`.
-/
theorem prefix_opt_le (hγ0 : 0 ≤ γ) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hr : M.rank = r) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} (hO : M.IsBase (O : Set U)) {t : ℕ} (htr : t < r) :
    γ ^ 2 * f O ≤ polyB γ * greedyVal f S t + prefixSum f S t +
      γ * ((r - t : ℕ) : ℝ) * greedyGain f S (t + 1) := by
  obtain ⟨o, ho_inj, ho_img, ho_base⟩ := exists_optimal_base_ordering hr hS hO
  have hbase := prefix_opt_bound_aux hγ0 hf0 hf_mono hws hS ho_inj ho_img ho_base (Nat.le_of_lt htr)
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val),
      marginalReturn f (o i) (S t) ≤ ((r - t : ℕ) : ℝ) * greedyGain f S (t + 1) := calc
    ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val), marginalReturn f (o i) (S t)
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val), greedyGain f S (t + 1) :=
          Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨hnot, hind⟩ :=
              ordering_mem_indep_prefix hS ho_inj ho_base (Finset.mem_filter.mp hi).2
            exact marginalReturn_le_greedyGain_succ hS htr hnot hind
    _ = ((r - t : ℕ) : ℝ) * greedyGain f S (t + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_ge_fin r t]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hγ0
  linarith

/-- **Terminal prefix inequality**: at step `r`,
`γ ^ 2 * f O ≤ polyB γ * greedyVal f S r + prefixSum f S r`. -/
theorem prefix_opt_terminal_le (hγ0 : 0 ≤ γ) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hr : M.rank = r) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} (hO : M.IsBase (O : Set U)) :
    γ ^ 2 * f O ≤ polyB γ * greedyVal f S r + prefixSum f S r := by
  obtain ⟨o, ho_inj, ho_img, ho_base⟩ := exists_optimal_base_ordering hr hS hO
  have hbase := prefix_opt_bound_aux hγ0 hf0 hf_mono hws hS ho_inj ho_img ho_base le_rfl
  simpa [filter_ge_fin_eq_empty r] using hbase

end DelayedAndPrefix

/-! ### 4. Recurrence Aggregation -/

section RecurrenceAggregation

private lemma sum_range_sub_mul_left_identity (V : ℝ) (F : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (V - ∑ j ∈ Finset.range t, F j) * F t =
      (1 / 2) * V ^ 2 + (1 / 2) * (∑ t ∈ Finset.range n, F t ^ 2 -
        (∑ j ∈ Finset.range n, F j - V) ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

private lemma two_mul_sum_range_mul_diff_eq (F : ℕ → ℝ) (hF0 : F 0 = 0) (n : ℕ) :
    2 * ∑ t ∈ Finset.range n, F t * (F (t + 1) - F t) =
      F n ^ 2 - ∑ t ∈ Finset.range n, (F (t + 1) - F t) ^ 2 := by
  induction n with
  | zero => simp [hF0]
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; ring

/-- **Recurrence aggregation lemma**: if `0 = F 0 ≤ F 1 ≤ ... ≤ F r` satisfies
`C ≤ A * (F (t + 1) - F t) + B * F t + ∑ j < t, F j` for `t < r` and
`C ≤ B * F r + ∑ j < r, F j` with `0 ≤ A, B`, then
`C ≤ (B + Real.sqrt (A * (1 - 1 / r))) * F r`. -/
theorem recurrence_aggregation {r : ℕ} {A B C : ℝ} {F : ℕ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF0 : F 0 = 0)
    (hF_mono : ∀ t < r, F t ≤ F (t + 1))
    (hstep : ∀ t < r,
      C ≤ A * (F (t + 1) - F t) + B * F t + ∑ j ∈ Finset.range t, F j)
    (hterm : C ≤ B * F r + ∑ j ∈ Finset.range r, F j) :
    C ≤ (B + Real.sqrt (A * (1 - 1 / (r : ℝ)))) * F r := by
  have hF_mono_le : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ r → F a ≤ F b := fun a b hab hbr ↦ by
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hbr)).trans (hF_mono k hbr)
  have hF_nonneg : ∀ t ≤ r, 0 ≤ F t := fun t ht ↦ hF0 ▸ hF_mono_le (Nat.zero_le t) ht
  let M : ℝ := F r
  let K : ℕ → ℝ := fun t ↦ ∑ j ∈ Finset.range t, F j
  let V : ℝ := C - B * M
  have hM_nonneg : 0 ≤ M := hF_nonneg r le_rfl
  by_cases hV : V ≤ 0
  · exact (sub_nonpos.mp hV).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hM_nonneg)
  · push Not at hV
    let S_idx : Finset ℕ := (Finset.range (r + 1)).filter fun t ↦ V ≤ K t
    have hSne : S_idx.Nonempty := ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self r), by dsimp [V, K, M]; linarith⟩⟩
    let h : ℕ := S_idx.min' hSne
    have hh_mem := Finset.min'_mem S_idx hSne
    have hhr : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hh_mem).1)
    have hV_le_Kh : V ≤ K h := (Finset.mem_filter.mp hh_mem).2
    have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun hh0 ↦ by
      have hK0 : K 0 = 0 := by simp [K]
      rw [hh0, hK0] at hV_le_Kh; linarith
    have hKh1_lt : K (h - 1) < V := by_contra fun hnot ↦ by
      push Not at hnot
      exact (not_le_of_gt (Nat.sub_lt hh1 zero_lt_one)) (Finset.min'_le S_idx (h - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (lt_of_lt_of_le (Nat.sub_lt hh1 zero_lt_one) (Nat.le_succ_of_le hhr)), hnot⟩))
    have hKh_eq : K h = K (h - 1) + F (h - 1) := by
      rw [show h = (h - 1) + 1 from (Nat.sub_add_cancel hh1).symm]; simp [K, Finset.sum_range_succ]
    have hsq_le : (K h - V) ^ 2 ≤ ∑ t ∈ Finset.range h, F t ^ 2 :=
      (sq_le_sq' (by linarith [hF_nonneg (h - 1) ((Nat.sub_le h 1).trans hhr)]) (by linarith)).trans
        (Finset.single_le_sum (f := fun t ↦ F t ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (Nat.sub_lt hh1 zero_lt_one)))
    have hleft : (1 / 2) * V ^ 2 ≤ ∑ t ∈ Finset.range h, (V - K t) * F t := by
      have hid := sum_range_sub_mul_left_identity V F h
      change ∑ t ∈ Finset.range h, (V - K t) * F t =
        (1 / 2) * V ^ 2 + (1 / 2) * (∑ t ∈ Finset.range h, F t ^ 2 - (K h - V) ^ 2) at hid
      linarith
    have hstep_sum : ∑ t ∈ Finset.range h, (V - K t) * F t ≤
        A * ∑ t ∈ Finset.range h, F t * (F (t + 1) - F t) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have htr : t < r := lt_of_lt_of_le (Finset.mem_range.mp ht) hhr
      have hB_nonpos : B * (F t - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr (hF_mono_le (Nat.le_of_lt htr) le_rfl))
      have hV_Kt : V - K t ≤ A * (F (t + 1) - F t) := by
        have hs := hstep t htr; dsimp [V, K, M]; linarith
      calc (V - K t) * F t ≤ (A * (F (t + 1) - F t)) * F t :=
            mul_le_mul_of_nonneg_right hV_Kt (hF_nonneg t (Nat.le_of_lt htr))
        _ = A * (F t * (F (t + 1) - F t)) := by ring
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    have hdiv_cs : F h ^ 2 / (h : ℝ) ≤ ∑ t ∈ Finset.range h, (F (t + 1) - F t) ^ 2 := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range h) (f := fun t ↦ F (t + 1) - F t)
      rw [Finset.sum_range_sub F h, hF0, sub_zero, Finset.card_range] at hsq
      exact (div_le_iff₀ hh_pos).mpr (by simpa only [mul_comm] using hsq)
    have hsum_diff_le :
        2 * ∑ t ∈ Finset.range h, F t * (F (t + 1) - F t) ≤ (1 - 1 / (h : ℝ)) * F h ^ 2 := by
      rw [two_mul_sum_range_mul_diff_eq F hF0 h]
      exact (sub_le_sub_left hdiv_cs _).trans_eq (by ring)
    have hcoeff_le : 1 - 1 / (h : ℝ) ≤ 1 - 1 / (r : ℝ) :=
      sub_le_sub_left (one_div_le_one_div_of_le hh_pos (by exact_mod_cast hhr)) 1
    have hcoeff_nonneg : 0 ≤ 1 - 1 / (h : ℝ) := by
      rw [sub_nonneg, div_le_one hh_pos]; exact_mod_cast hh1
    have hprod_le := mul_le_mul hcoeff_le (sq_le_sq' (by linarith [hF_nonneg h hhr])
      (hF_mono_le hhr le_rfl)) (sq_nonneg _) (hcoeff_nonneg.trans hcoeff_le)
    have hright : A * ∑ t ∈ Finset.range h, F t * (F (t + 1) - F t) ≤
        (1 / 2) * (A * (1 - 1 / (r : ℝ))) * M ^ 2 := by nlinarith
    have hVsq_le : V ^ 2 ≤ (A * (1 - 1 / (r : ℝ))) * M ^ 2 := by linarith
    have hV_le_sqrt : V ≤ Real.sqrt (A * (1 - 1 / (r : ℝ))) * M := by
      have hrad : 0 ≤ A * (1 - 1 / (r : ℝ)) := mul_nonneg hA (hcoeff_nonneg.trans hcoeff_le)
      rw [← show (Real.sqrt (A * (1 - 1 / (r : ℝ))) * M) ^ 2 = (A * (1 - 1 / (r : ℝ))) * M ^ 2
        from by rw [mul_pow, Real.sq_sqrt hrad]] at hVsq_le
      exact (sq_le_sq₀ hV.le (mul_nonneg (Real.sqrt_nonneg _) hM_nonneg)).mp hVsq_le
    dsimp [V, M] at hV_le_sqrt; linarith

end RecurrenceAggregation

/-! ### 5. Universal and Endpoint Lower Bounds -/

section UniversalLowerBound

/-- **Instance-level universal lower bound**: for any finite matroid `M` of rank `r ≥ 1`,
normalized monotone `γ`-weakly submodular function `f` (`0 ≤ γ`) with `0 < matroidOpt M f`, and
forward greedy sequence `S`, the achieved approximation ratio satisfies
`max (γ / r) (γ ^ 2 / (polyB γ + Real.sqrt (γ * (r - 1)))) ≤ f (S r) / matroidOpt M f`. -/
theorem universal_lower_of_seq {U : Type*} [Finite U] [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ0 : 0 ≤ γ) (hr1 : 1 ≤ r) (hr : M.rank = r) (hf0 : f ∅ = 0)
    (hf_mono : Monotone f) (hf_ws : IsWeaklySubmodular f γ) (hopt : 0 < matroidOpt M f)
    (hS : IsForwardGreedySeq M f r S) :
    max (γ / (r : ℝ)) (γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1)))) ≤
      f (S r) / matroidOpt M f := by
  obtain ⟨O, hO, hfO⟩ := exists_isBase_eq_matroidOpt M hf_mono
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have h1 : γ / (r : ℝ) ≤ f (S r) / matroidOpt M f := by
    have hws_empty := hf_ws.apply (Finset.empty_subset O)
    rw [Finset.sdiff_empty, hf0, sub_zero] at hws_empty
    have hsum_le : ∑ e ∈ O, marginalReturn f e ∅ ≤ (r : ℝ) * f (S 1) := calc
      ∑ e ∈ O, marginalReturn f e ∅ ≤ ∑ _e ∈ O, f (S 1) := Finset.sum_le_sum fun e heO ↦ by
        have he_ind : M.Indep (insert e (S 0) : Set U) := by
          rw [hS.init]; simpa using hO.indep.subset (Set.singleton_subset_iff.mpr heO)
        have hmax := marginalReturn_le_greedyGain_succ hS hr1 (by simp [hS.init]) he_ind
        rwa [hS.init, greedyGain_succ, hS.init, hf0, sub_zero] at hmax
      _ = (r : ℝ) * f (S 1) := by rw [Finset.sum_const, nsmul_eq_mul, base_card_eq_rank hr hO]
    have hmul_le : γ * matroidOpt M f ≤ (r : ℝ) * f (S r) := by
      rw [← hfO]
      exact hws_empty.trans
        (hsum_le.trans (mul_le_mul_of_nonneg_left (hf_mono (hS.mono hr1 le_rfl)) hr_pos.le))
    rw [div_le_div_iff₀ hr_pos hopt]; linarith
  have h2 : γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) ≤ f (S r) / matroidOpt M f := by
    have hstep : ∀ t < r,
        γ ^ 2 * f O ≤ (γ * (r : ℝ)) * (greedyVal f S (t + 1) - greedyVal f S t) +
          polyB γ * greedyVal f S t + ∑ j ∈ Finset.range t, greedyVal f S j := fun t htr ↦ by
      have hpre := prefix_opt_le hγ0 hf0 hf_mono hf_ws hr hS hO htr
      have hmul_le := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le r t : ((r - t : ℕ) : ℝ) ≤ r)
          hγ0) (greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt htr))
      rw [greedyGain_succ, ← greedyVal_apply f S (t + 1), ← greedyVal_apply f S t] at hpre hmul_le
      rw [prefixSum_def] at hpre; linarith
    have hterm : γ ^ 2 * f O ≤ polyB γ * greedyVal f S r + ∑ j ∈ Finset.range r, greedyVal f S j :=
      by simpa only [prefixSum_def] using prefix_opt_terminal_le hγ0 hf0 hf_mono hf_ws hr hS hO
    have hagg := recurrence_aggregation (mul_nonneg hγ0 hr_pos.le) (polyB_pos γ).le
      (by simp [greedyVal_apply, hS.init, hf0])
      (fun t htr ↦ by
        have hd := greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt htr)
        rw [greedyGain_succ] at hd; rw [greedyVal_apply, greedyVal_apply]; linarith)
      hstep hterm
    rw [show γ * (r : ℝ) * (1 - 1 / (r : ℝ)) = γ * ((r : ℝ) - 1) from by
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'; field_simp [hr_ne], greedyVal_apply, hfO] at hagg
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)) hopt]
    linarith
  exact max_le h1 h2

/-- **Universal worst-case lower bound**: for every `0 < γ ≤ 1` and `r ≥ 2`,
`max (γ / r) (γ ^ 2 / (polyB γ + Real.sqrt (γ * (r - 1)))) ≤ greedyApproxRatio γ r`. -/
theorem greedyApproxRatio_ge_universal {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 2 ≤ r) :
    max (γ / (r : ℝ)) (γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1)))) ≤
      greedyApproxRatio γ r := by
  refine le_greedyApproxRatio_of_forall hγ1 (by omega : 1 ≤ r) fun q hq ↦ ?_
  rcases mem_greedyRatioSet_iff.mp hq with
    ⟨U, _, _, M, f, S, _, hrM, hf0, hf_mono, hf_ws, hopt, hS, rfl⟩
  exact universal_lower_of_seq hγ0.le (by omega : 1 ≤ r) hrM hf0 hf_mono hf_ws hopt hS

end UniversalLowerBound

section EndpointLowerBound

private lemma pairwise_growth {U : Type*} [DecidableEq U] {f : Finset U → ℝ} {γ : ℝ}
    (hws : IsWeaklySubmodular f γ) {A : Finset U} {s e : U}
    (hsA : s ∉ A) (heA : e ∉ A) (hse : s ≠ e) :
    γ * marginalReturn f e (insert s A) ≤
      marginalReturn f e A + (1 - γ) * marginalReturn f s A := by
  let C : Finset U := insert e (insert s A)
  have hsdiff : C \ A = ({s, e} : Finset U) := by
    ext x; simp only [C, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hnot⟩ ↦ by rcases hx with rfl | rfl | hxA <;> tauto,
      fun h ↦ by rcases h with rfl | rfl <;> simp [hsA, heA]⟩
  have hws_ac := hws.apply ((Finset.subset_insert s A).trans (Finset.subset_insert e _))
  rw [hsdiff, Finset.sum_pair hse, show f C - f A = marginalReturn f s A +
    marginalReturn f e (insert s A) from by simp only [C, marginalReturn_def]; ring] at hws_ac
  linarith

private lemma ico_succ_top_eq_insert {a m : ℕ} (ham : a ≤ m) :
    Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [ico_succ_top_eq_insert (Nat.lt_succ_iff.mp hlt), Finset.sum_insert (by simp),
        ih (Nat.lt_succ_iff.mp hlt)]; ring

private lemma sum_range_sum_Ico_eq (g : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.range r, ∑ k ∈ Finset.Ico i r, g k =
      ∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ) * g k := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ i ∈ Finset.range m,
        ∑ k ∈ Finset.Ico i (m + 1), g k = (∑ k ∈ Finset.Ico i m, g k) + g m := fun i hi ↦ by
      rw [ico_succ_top_eq_insert (Nat.le_of_lt (Finset.mem_range.mp hi)),
        Finset.sum_insert (by simp), add_comm]
    have hIco1 : Finset.Ico m (m + 1) = {m} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hIco1, Finset.sum_singleton,
      Finset.sum_range_succ]
    push_cast; ring

private lemma endpoint_coeff_le {γ : ℝ} (hγ0 : 0 ≤ γ) (k : ℕ) :
    (1 + (1 - γ) * ((k + 1 : ℕ) : ℝ)) * γ ^ k ≤ 2 - γ := by
  induction k with
  | zero => simp; linarith
  | succ m ih =>
    have hnonneg : 0 ≤ γ ^ m * ((m + 2 : ℝ) * (1 - γ) ^ 2) := by positivity
    have hdiff : (1 + (1 - γ) * ((m + 1 : ℕ) : ℝ)) * γ ^ m -
        (1 + (1 - γ) * ((m + 2 : ℕ) : ℝ)) * γ ^ (m + 1) =
        γ ^ m * ((m + 2 : ℝ) * (1 - γ) ^ 2) := by push_cast; ring
    linarith

private lemma endpoint_marginal_bound {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hf_mono : Monotone f) (hf_ws : IsWeaklySubmodular f γ) (hS : IsForwardGreedySeq M f r S)
    {o : Fin r → U} (ho_inj : Function.Injective o)
    (ho_base : ∀ t ≤ r, M.IsBase
      ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) : Set U))
    (i : Fin r) :
    γ ^ r * marginalReturn f (o i) (S r) ≤
      γ ^ i.val * greedyGain f S (i.val + 1) +
        (1 - γ) * ∑ k ∈ Finset.Ico i.val r, γ ^ k * greedyGain f S (k + 1) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  by_cases hoiSr : o i ∈ S r
  · rw [marginalReturn_of_mem f hoiSr, mul_zero]
    exact add_nonneg (mul_nonneg (pow_nonneg hγ0 _)
      (greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt i.isLt)))
      (mul_nonneg h1γ (Finset.sum_nonneg fun k hk ↦ mul_nonneg (pow_nonneg hγ0 _)
        (greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2))))
  · have hstep_k : ∀ k ∈ Finset.Ico i.val r,
        γ ^ (k + 1) * marginalReturn f (o i) (S (k + 1)) -
          γ ^ k * marginalReturn f (o i) (S k) ≤
          (1 - γ) * (γ ^ k * greedyGain f S (k + 1)) := fun k hk ↦ by
      have hkr : k + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      let s := greedyStepElem hS hk1 hkr
      have hs_eq : S (k + 1) = insert s (S k) := by
        simpa only [Nat.add_sub_cancel] using greedySeq_eq_insert_greedyStepElem hS hk1 hkr
      have hpg := pairwise_growth hf_ws
        (by simpa only [Nat.add_sub_cancel] using greedyStepElem_notMem hS hk1 hkr)
        (fun hmem ↦ hoiSr (hS.mono (Nat.le_of_lt (Finset.mem_Ico.mp hk).2) le_rfl hmem))
        (fun heq ↦ hoiSr (heq ▸ hS.mono hkr le_rfl (hs_eq ▸ Finset.mem_insert_self s _)))
      rw [← hs_eq, show marginalReturn f s (S k) = greedyGain f S (k + 1) from by
        rw [marginalReturn_def, ← hs_eq, greedyGain_succ]] at hpg
      have hmul := mul_le_mul_of_nonneg_left hpg (pow_nonneg hγ0 k)
      calc γ ^ (k + 1) * marginalReturn f (o i) (S (k + 1)) - γ ^ k * marginalReturn f (o i) (S k)
          = γ ^ k * (γ * marginalReturn f (o i) (S (k + 1))) -
              γ ^ k * marginalReturn f (o i) (S k) := by rw [pow_succ']; ring
        _ ≤ γ ^ k * (marginalReturn f (o i) (S k) + (1 - γ) * greedyGain f S (k + 1)) -
              γ ^ k * marginalReturn f (o i) (S k) := sub_le_sub_right hmul _
        _ = (1 - γ) * (γ ^ k * greedyGain f S (k + 1)) := by ring
    have hsum_step : ∑ k ∈ Finset.Ico i.val r,
        (γ ^ (k + 1) * marginalReturn f (o i) (S (k + 1)) -
          γ ^ k * marginalReturn f (o i) (S k)) ≤
        (1 - γ) * ∑ k ∈ Finset.Ico i.val r, γ ^ k * greedyGain f S (k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep_k
    obtain ⟨hnot, hind⟩ := ordering_mem_indep_prefix hS ho_inj ho_base le_rfl
    have hinit_mul := mul_le_mul_of_nonneg_left
      (marginalReturn_le_greedyGain_succ hS i.isLt hnot hind) (pow_nonneg hγ0 i.val)
    rw [sum_Ico_sub_succ (fun k ↦ γ ^ k * marginalReturn f (o i) (S k))
      (Nat.le_of_lt i.isLt)] at hsum_step
    linarith

/-- **Instance-level endpoint lower bound**: for any finite matroid `M` of rank `r`, normalized
monotone `γ`-weakly submodular function `f` (`0 ≤ γ ≤ 1`) with `0 < matroidOpt M f`, and
forward greedy sequence `S`, `γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)) ≤ f (S r) / matroidOpt M f`. -/
theorem endpoint_lower_of_seq {U : Type*} [Finite U] [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hr : M.rank = r) (hf0 : f ∅ = 0)
    (hf_mono : Monotone f) (hf_ws : IsWeaklySubmodular f γ) (hopt : 0 < matroidOpt M f)
    (hS : IsForwardGreedySeq M f r S) :
    γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)) ≤ f (S r) / matroidOpt M f := by
  obtain ⟨O, hO, hfO⟩ := exists_isBase_eq_matroidOpt M hf_mono
  obtain ⟨o, ho_inj, ho_img, ho_base⟩ := exists_optimal_base_ordering hr hS hO
  have hsum_all : γ ^ r * ∑ i : Fin r, marginalReturn f (o i) (S r) ≤
      ∑ k ∈ Finset.range r, (1 + (1 - γ) * ((k + 1 : ℕ) : ℝ)) * γ ^ k * greedyGain f S (k + 1) := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      endpoint_marginal_bound hγ0 hγ1 hf_mono hf_ws hS ho_inj ho_base i
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j ↦ γ ^ j * greedyGain f S (j + 1)),
      show ∑ i : Fin r, (1 - γ) * ∑ k ∈ Finset.Ico i.val r, γ ^ k * greedyGain f S (k + 1) =
        (1 - γ) * ∑ i ∈ Finset.range r, ∑ k ∈ Finset.Ico i r, γ ^ k * greedyGain f S (k + 1) from by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
          (fun j ↦ ∑ k ∈ Finset.Ico j r, γ ^ k * greedyGain f S (k + 1))],
      sum_range_sum_Ico_eq (fun k ↦ γ ^ k * greedyGain f S (k + 1)) r,
      Finset.mul_sum, ← Finset.sum_add_distrib] at h1
    exact h1.trans_eq (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hcoeff_sum :
      ∑ k ∈ Finset.range r, (1 + (1 - γ) * ((k + 1 : ℕ) : ℝ)) * γ ^ k * greedyGain f S (k + 1) ≤
        (2 - γ) * f (S r) := calc
    ∑ k ∈ Finset.range r, (1 + (1 - γ) * ((k + 1 : ℕ) : ℝ)) * γ ^ k * greedyGain f S (k + 1)
        ≤ ∑ k ∈ Finset.range r, (2 - γ) * greedyGain f S (k + 1) := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (endpoint_coeff_le hγ0 k)
            (greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    _ = (2 - γ) * f (S r) := by
          rw [← Finset.mul_sum, sum_range_greedyGain_eq hS hf0 r, greedyVal_apply]
  have hopt_mul : γ ^ (r + 1) * (f O - f (S r)) ≤
      γ ^ r * ∑ i : Fin r, marginalReturn f (o i) (S r) := by
    have h0 := opt_sub_greedy_le_sum_ordering hf_mono hf_ws hγ0 S ho_inj ho_img r
    rw [greedyVal_apply] at h0
    calc γ ^ (r + 1) * (f O - f (S r)) = γ ^ r * (γ * (f O - f (S r))) := by ring
      _ ≤ γ ^ r * ∑ i : Fin r, marginalReturn f (o i) (S r) :=
          mul_le_mul_of_nonneg_left h0 (pow_nonneg hγ0 r)
  rw [div_le_div_iff₀ (by have := pow_nonneg hγ0 (r + 1); linarith) hopt, ← hfO]; linarith

/-- **Endpoint worst-case lower bound**: for every `0 < γ ≤ 1` and `r ≥ 1`,
`γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)) ≤ greedyApproxRatio γ r`. -/
theorem greedyApproxRatio_ge_endpoint {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 1 ≤ r) :
    γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)) ≤ greedyApproxRatio γ r := by
  refine le_greedyApproxRatio_of_forall hγ1 hr fun q hq ↦ ?_
  rcases mem_greedyRatioSet_iff.mp hq with
    ⟨U, _, _, M, f, S, _, hrM, hf0, hf_mono, hf_ws, hopt, hS, rfl⟩
  exact endpoint_lower_of_seq hγ0.le hγ1 hrM hf0 hf_mono hf_ws hopt hS

/-- **Combined universal and endpoint lower bound**: for every `0 < γ ≤ 1` and `r ≥ 2`,
`max (γ / r) (max (γ ^ 2 / (polyB γ + Real.sqrt (γ * (r - 1))))`
`(γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)))) ≤ greedyApproxRatio γ r`. -/
theorem greedyApproxRatio_ge_universal_max_endpoint {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hr : 2 ≤ r) :
    max (γ / (r : ℝ))
      (max (γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))))
        (γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)))) ≤
      greedyApproxRatio γ r := by
  have hu := greedyApproxRatio_ge_universal hγ0 hγ1 hr
  have he := greedyApproxRatio_ge_endpoint hγ0 hγ1 (by omega : 1 ≤ r)
  exact max_le (le_trans (le_max_left _ _) hu) (max_le (le_trans (le_max_right _ _) hu) he)

end EndpointLowerBound

/-! ### 6. Comparison with Gatmiry–Gomez Rodriguez -/

section Comparison

/-- **Strict improvement over previous bound**: for every `0 < γ ≤ 1` and `r ≥ 2`,
`(0.4 : ℝ) * γ ^ 2 / (1 + Real.sqrt (γ * r)) < γ ^ 2 / (2 + 2 * Real.sqrt (γ * r) + γ ^ 2)` and
`γ ^ 2 / (2 + 2 * Real.sqrt (γ * r) + γ ^ 2) < γ ^ 2 / (polyB γ + Real.sqrt (γ * (r - 1)))`. -/
theorem lower_strict_gt_gatmiry {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hr : 2 ≤ r) :
    (0.4 : ℝ) * γ ^ 2 / (1 + Real.sqrt (γ * (r : ℝ))) <
        γ ^ 2 / (2 + 2 * Real.sqrt (γ * (r : ℝ)) + γ ^ 2) ∧
      γ ^ 2 / (2 + 2 * Real.sqrt (γ * (r : ℝ)) + γ ^ 2) <
        γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) := by
  let x : ℝ := Real.sqrt (γ * (r : ℝ))
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hγ_sq_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hγ_lt_x : γ < x := by
    have hsq : γ ^ 2 < x ^ 2 := by
      dsimp [x]; rw [Real.sq_sqrt (mul_nonneg hγ0.le (Nat.cast_nonneg r))]; nlinarith
    nlinarith
  have hγ_sq_lt : γ ^ 2 < (1 / 2) * (1 + x) := by nlinarith
  have hlt1 : (0.4 : ℝ) * γ ^ 2 / (1 + x) < γ ^ 2 / (2 + 2 * x + γ ^ 2) := by
    have h04 : (0.4 : ℝ) * γ ^ 2 / (1 + x) = γ ^ 2 / ((5 / 2) * (1 + x)) := by
      have hx1 : 1 + x ≠ 0 := by positivity
      rw [show (0.4 : ℝ) = 2 / 5 from by norm_num]; field_simp
    rw [h04]; exact div_lt_div_of_pos_left hγ_sq_pos (by positivity) (by linarith)
  have hsqrt_lt : Real.sqrt (γ * ((r : ℝ) - 1)) < x := by
    dsimp [x]; exact Real.sqrt_lt_sqrt (mul_nonneg hγ0.le (by linarith)) (by linarith)
  have hB_le : polyB γ ≤ 2 := polyB_le_two hγ0.le hγ1
  have hden2_pos : 0 < polyB γ + Real.sqrt (γ * ((r : ℝ) - 1)) :=
    add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)
  exact ⟨hlt1, div_lt_div_of_pos_left hγ_sq_pos hden2_pos (by linarith)⟩

/-- **Strict improvement of `greedyApproxRatio γ r` over Gatmiry–Gomez Rodriguez**:
for every `0 < γ ≤ 1` and `r ≥ 2`, `0.4 * γ ^ 2 / (1 + √(γ r)) < γ ^ 2 / (2 + 2 √(γ r) + γ ^ 2)`
and `< γ ^ 2 / (B_γ + √(γ (r - 1))) ≤ R_gr(γ, r)`. -/
theorem greedyApproxRatio_gt_gatmiry {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 2 ≤ r) :
    (0.4 : ℝ) * γ ^ 2 / (1 + Real.sqrt (γ * (r : ℝ))) <
        γ ^ 2 / (2 + 2 * Real.sqrt (γ * (r : ℝ)) + γ ^ 2) ∧
      γ ^ 2 / (2 + 2 * Real.sqrt (γ * (r : ℝ)) + γ ^ 2) <
        γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) ∧
      γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) ≤ greedyApproxRatio γ r := by
  obtain ⟨h1, h2⟩ := lower_strict_gt_gatmiry hγ0 hγ1 hr
  exact ⟨h1, h2, (le_max_right _ _).trans (greedyApproxRatio_ge_universal hγ0 hγ1 hr)⟩

end Comparison

end Papers.arxiv_2610_26967

end
