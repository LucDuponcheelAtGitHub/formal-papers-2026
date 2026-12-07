module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.DegenBase2

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Trial Chain Probability Analysis for `Lemma lem:degen` (`main.tex:289-299`)

This module proves the probabilistic correctness of a single trial of the `lem:degen` recursive
subroutine: maintaining a coloring-consistent, pairwise-disjoint family of palette assignments
`W_R`, proving the `6 / 7 > 1 / 2` high-degree mostly-light ratio (`main.tex:293-295`), finding a
consistent progress branch whenever a mostly-light vertex is sampled, and bounding the single-trial
success probability by `(1 / 2) ^ L_max` via `acceptCount_chain_ge`.

## Main definitions

* `Papers.arxiv_2607_27159.ConsistentWithColoring`: invariant that `W_sets` is a `2 ^ k × n`
  pairwise-disjoint family of `η`-good palette assignments consistent with a witness coloring.
* `Papers.arxiv_2607_27159.degenFoldDigits`: explicit digit-by-digit walk trajectory matching
  `degenWalk` at `branchIdx = encodeBaseK B digits`.

## Main results

* `Papers.arxiv_2607_27159.degenWalk_eq_foldl_digits`: exact correspondence between `degenWalk`
  and `degenFoldDigits`.
* `Papers.arxiv_2607_27159.degenWalk_slice_eq`: slice invariance of `degenWalk` across trials.
* `Papers.arxiv_2607_27159.degenTrial_prob_ge`: single-trial success count is at least
  `(1 / 2) ^ L_max * 2 ^ (L_max * (n + 10))`.
-/

public section

namespace Papers.arxiv_2607_27159

open Finset

/-! ### Coloring-consistent palette assignment invariant -/

/-- Invariant maintained along the good branch of `Lemma lem:degen`: `W_sets` is a `2 ^ k × n`
family of pairwise-disjoint vertex bitmasks where every vertex assigned to palette `r < 2 ^ k`
has witness color in `R = finsetOfPalette k ((lexBounded k k).getD r [])` and `R` satisfies
`p.paletteCount R ≤ s_eta`. -/
structure ConsistentWithColoring {k : ℕ} (G : AdjGraph) (p : Profile k G.n) (s_eta : ℕ)
    (col : G.toSimpleGraph.Coloring (Fin k)) (W_sets : List (List Bool)) : Prop where
  /-- Exact number of palette buckets `2 ^ k`. -/
  len : W_sets.length = 2 ^ k
  /-- Every bucket bitmask has exact length `G.n`. -/
  row_len : ∀ m ∈ W_sets, m.length = G.n
  /-- Every assigned vertex belongs to an `s_eta`-bounded palette containing its color. -/
  color_in : ∀ r < 2 ^ k, ∀ v : Fin G.n,
    (W_sets.getD r []).getD v.val false = true →
      col v ∈ finsetOfPalette k ((lexBounded k k).getD r []) ∧
      p.paletteCount (finsetOfPalette k ((lexBounded k k).getD r [])) ≤ s_eta
  /-- Distinct palette buckets are pairwise disjoint. -/
  disjoint : ∀ r₁ < 2 ^ k, ∀ r₂ < 2 ^ k, r₁ ≠ r₂ → ∀ v < G.n,
    !((W_sets.getD r₁ []).getD v false && (W_sets.getD r₂ []).getD v false) = true

/-- The initial empty palette assignment `degenInitSets k G.n` is coloring-consistent. -/
theorem degenInitSets_consistent {k : ℕ} (G : AdjGraph) (p : Profile k G.n) (s_eta : ℕ)
    (col : G.toSimpleGraph.Coloring (Fin k)) :
    ConsistentWithColoring G p s_eta col (degenInitSets k G.n) :=
  show ConsistentWithColoring G p s_eta col (degenInitSets k G.n) from
  { len := (degenInitSets_wf k G.n).1
    row_len := (degenInitSets_wf k G.n).2
    color_in := fun r hr v hv => by
      have hget : (degenInitSets k G.n).getD r [] = List.replicate G.n false := by
        rw [degenInitSets_eq, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_replicate]
      rw [hget, List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_replicate] at hv
      exact absurd hv (by decide)
    disjoint := fun r₁ hr₁ _ _ _ v hv => by
      have hget : (degenInitSets k G.n).getD r₁ [] = List.replicate G.n false := by
        rw [degenInitSets_eq, List.getD_eq_getElem _ _ (by simp [hr₁]), List.getElem_replicate]
      rw [hget, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
      rfl }

private theorem length_lexBounded_full (k : ℕ) : (lexBounded k k).length = 2 ^ k := by
  rw [length_lexBounded, Nat.sum_range_choose]

private theorem paletteCountBits_lexBounded_getD {k n : ℕ} (p : Profile k n) {r : ℕ}
    (hr : r < 2 ^ k) :
    paletteCountBits k (profileCountsList p) ((lexBounded k k).getD r []) =
      p.paletteCount (finsetOfPalette k ((lexBounded k k).getD r [])) := by
  have hlt : r < (lexBounded k k).length := by rw [length_lexBounded_full]; exact hr
  have hlen : ((lexBounded k k).getD r []).length = k := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact (mem_lexBounded_iff.mp (List.getElem_mem hlt)).1
  have hfull : (finsetOfPalette k ((lexBounded k k).getD r [])).filter
      (fun i : Fin k => i.val < k) = finsetOfPalette k ((lexBounded k k).getD r []) :=
    Finset.filter_eq_self.mpr fun i _ => i.isLt
  have h := paletteCountBits_eq p (finsetOfPalette k ((lexBounded k k).getD r [])) le_rfl
  rw [paletteBits_finsetOfPalette hlen, hfull] at h
  exact h

/-- For a coloring-consistent (hence pairwise-disjoint) assignment `W_sets`, the total number of
assigned vertices equals `∑ r < 2 ^ k, bitWeight (W_sets.getD r [])`. -/
theorem assignedVerts_length_eq_sum {k : ℕ} {G : AdjGraph} {p : Profile k G.n} {s_eta : ℕ}
    {col : G.toSimpleGraph.Coloring (Fin k)} {W_sets : List (List Bool)}
    (hc : ConsistentWithColoring G p s_eta col W_sets) :
    (assignedVerts G.n W_sets).length =
      ∑ r ∈ Finset.range (2 ^ k), bitWeight (W_sets.getD r []) := by
  rw [length_assignedVerts_eq_card]
  have hset_eq : (Finset.univ.filter fun v : Fin G.n =>
      (unassignedMask G.n W_sets).getD v.val false = false) =
      (Finset.range (2 ^ k)).biUnion fun r => setOfBits G.n (W_sets.getD r []) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      mem_setOfBits_iff]
    rw [getD_unassignedMask W_sets v.isLt]
    simp only [Bool.not_eq_false', List.any_eq_true]
    constructor
    · rintro ⟨m, hm, hmv⟩
      rcases List.mem_iff_getElem.mp hm with ⟨r, hr, rfl⟩
      have hrk : r < 2 ^ k := hc.len ▸ hr
      exact ⟨r, hrk, by rw [List.getD_eq_getElem _ _ hr]; exact hmv⟩
    · rintro ⟨r, hr, hrv⟩
      have hrl : r < W_sets.length := hc.len.symm ▸ hr
      rw [List.getD_eq_getElem _ _ hrl] at hrv
      exact ⟨W_sets[r]'hrl, List.getElem_mem hrl, hrv⟩
  rw [hset_eq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hrl : r < W_sets.length := hc.len.symm ▸ Finset.mem_range.mp hr
    have hml : (W_sets.getD r []).length = G.n := by
      rw [List.getD_eq_getElem _ _ hrl]; exact hc.row_len _ (List.getElem_mem hrl)
    exact (bitWeight_eq_card_setOfBits hml).symm
  · intro r₁ hr₁ r₂ hr₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    rw [mem_setOfBits_iff] at hv₁ hv₂
    have hd :=
      hc.disjoint r₁ (Finset.mem_range.mp hr₁) r₂ (Finset.mem_range.mp hr₂) hne v.val v.isLt
    rw [hv₁, hv₂] at hd
    exact absurd hd (by decide)

private theorem nat_lt_ceil_div_iff {a n D : ℕ} (hD : 1 ≤ D) :
    a < (n + D - 1) / D ↔ a * D < n := by
  have hDpos : 0 < D := by omega
  constructor
  · intro hlt
    have h1 : a + 1 ≤ (n + D - 1) / D := hlt
    have h2 : (a + 1) * D ≤ n + D - 1 := (Nat.le_div_iff_mul_le hDpos).mp h1
    rw [Nat.add_mul, one_mul] at h2
    omega
  · intro hmul
    have h2 : (a + 1) * D ≤ n + D - 1 := by rw [Nat.add_mul, one_mul]; omega
    exact (Nat.le_div_iff_mul_le hDpos).mpr h2

/-- When `isDegenBase1 = false` and `1 ≤ x.G.n`, every bucket has `< thresh` vertices,
`|W| < 2 ^ k * thresh`, and when `2 ^ (k + 3) ≤ D_lam` we get `8 * |W| < n` and
`7 * n < 8 * |U|`. -/
theorem assigned_bounds_of_not_base1 {k num den D_lam : ℕ} (hD : 1 ≤ D_lam)
    {x : ProfileInput k} (hn : 1 ≤ x.G.n) {col : x.G.toSimpleGraph.Coloring (Fin k)}
    {W_sets : List (List Bool)}
    (hc : ConsistentWithColoring x.G x.p ((num * x.G.n) / den) col W_sets)
    (hb1 : isDegenBase1 k num den x ((x.G.n + D_lam - 1) / D_lam) W_sets = false) :
    let thresh := (x.G.n + D_lam - 1) / D_lam
    (∀ r < 2 ^ k, bitWeight (W_sets.getD r []) < thresh) ∧
    (assignedVerts x.G.n W_sets).length < 2 ^ k * thresh ∧
    (assignedVerts x.G.n W_sets).length * D_lam < 2 ^ k * x.G.n ∧
    (2 ^ (k + 3) ≤ D_lam → 7 * x.G.n < 8 * (unassignedVerts x.G.n W_sets).length) := by
  intro thresh
  have hth_pos : 1 ≤ thresh := (nat_lt_ceil_div_iff hD).mpr (by omega)
  have hrow_lt : ∀ r < 2 ^ k, bitWeight (W_sets.getD r []) < thresh := by
    intro r hr
    by_cases hbw0 : bitWeight (W_sets.getD r []) = 0
    · omega
    · have hrl : r < W_sets.length := hc.len.symm ▸ hr
      have hml : (W_sets.getD r []).length = x.G.n := by
        rw [List.getD_eq_getElem _ _ hrl]; exact hc.row_len _ (List.getElem_mem hrl)
      rw [bitWeight_eq_card_setOfBits hml] at hbw0
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbw0)
      have hcnt : x.p.paletteCount (finsetOfPalette k ((lexBounded k k).getD r [])) ≤
          (num * x.G.n) / den := (hc.color_in r hr v (mem_setOfBits_iff.mp hv)).2
      by_contra hge
      have hge' : thresh ≤ bitWeight (W_sets.getD r []) := Nat.le_of_not_lt hge
      have htake : (W_sets.getD r []).take x.G.n = W_sets.getD r [] :=
        List.take_of_length_le hml.le
      have hmem : r ∈ largePalettes k num den x thresh W_sets := by
        rw [mem_largePalettes_iff, htake, paletteCountBits_lexBounded_getD x.p hr]
        exact ⟨hr, hge', hcnt⟩
      have hpos : 0 < (largePalettes k num den x thresh W_sets).length :=
        List.length_pos_of_mem hmem
      have ht : isDegenBase1 k num den x thresh W_sets = true := by
        rw [isDegenBase1_eq, decide_eq_true_eq]; exact hpos
      rw [ht] at hb1; exact absurd hb1 (by decide)
  have hsum_lt : (assignedVerts x.G.n W_sets).length < 2 ^ k * thresh := by
    rw [assignedVerts_length_eq_sum hc]
    calc ∑ r ∈ Finset.range (2 ^ k), bitWeight (W_sets.getD r [])
        ≤ ∑ _r ∈ Finset.range (2 ^ k), (thresh - 1) :=
          Finset.sum_le_sum fun r hr => by have := hrow_lt r (Finset.mem_range.mp hr); omega
      _ = 2 ^ k * (thresh - 1) := by simp
      _ < 2 ^ k * thresh := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos k)
  have hmul_lt : (assignedVerts x.G.n W_sets).length * D_lam < 2 ^ k * x.G.n := by
    rw [assignedVerts_length_eq_sum hc, Finset.sum_mul]
    calc ∑ r ∈ Finset.range (2 ^ k), bitWeight (W_sets.getD r []) * D_lam
        ≤ ∑ _r ∈ Finset.range (2 ^ k), (x.G.n - 1) :=
          Finset.sum_le_sum fun r hr => by
            have := (nat_lt_ceil_div_iff hD).mp (hrow_lt r (Finset.mem_range.mp hr)); omega
      _ = 2 ^ k * (x.G.n - 1) := by simp
      _ < 2 ^ k * x.G.n := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos k)
  refine ⟨hrow_lt, hsum_lt, hmul_lt, fun hD8 => ?_⟩
  have h8k : 8 * 2 ^ k ≤ D_lam := by
    have : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    omega
  have h8W : (assignedVerts x.G.n W_sets).length * (8 * 2 ^ k) < 2 ^ k * x.G.n :=
    (Nat.mul_le_mul_left _ h8k).trans_lt hmul_lt
  have h8W' : 8 * (assignedVerts x.G.n W_sets).length < x.G.n := by
    have h1 : 2 ^ k * (8 * (assignedVerts x.G.n W_sets).length) < 2 ^ k * x.G.n := by
      linarith
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp h1
  have hpart := length_assignedVerts_add_unassignedVerts x.G.n W_sets
  omega

/-- The `6 / 7 - 1 / 1024 > 1 / 2` sampling probability lemma (`main.tex:293-295`): when neither
base case holds on a `yes`-instance with `1 ≤ n`, at least half of all `(n + 10)`-bit blocks
select a mostly-light vertex from `degenHighVerts`. -/
theorem highVerts_mostlyLight_blocks {k num den d c D_lam : ℕ} (hD8 : 2 ^ (k + 3) ≤ D_lam)
    {η : ℝ} {x : ProfileInput k} (hn : 1 ≤ x.G.n)
    {col : x.G.toSimpleGraph.Coloring (Fin k)}
    (hfrac : (15 : ℝ) / 16 * (x.G.n : ℝ) ≤
      ((mostlyLightFinset x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c η).card : ℝ))
    {W_sets : List (List Bool)}
    (hc : ConsistentWithColoring x.G x.p ((num * x.G.n) / den) col W_sets)
    (hb1 : isDegenBase1 k num den x ((x.G.n + D_lam - 1) / D_lam) W_sets = false)
    (hb2 : isDegenBase2 d x.G W_sets = false) :
    0 < (degenHighVerts d x.G W_sets).length ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (x.G.n + 10) ≤
      ((@Finset.filter (Fin (x.G.n + 10) → Bool) (fun u =>
        let high := degenHighVerts d x.G W_sets
        let v := high.getD (bitsToNat (List.ofFn u) % high.length) 0
        ∃ hv : v < x.G.n, IsMostlyLightVertex x.G.toSimpleGraph
          (by simpa [Fintype.card_fin] using x.p) col d c η ⟨v, hv⟩)
        (Classical.decPred _) Finset.univ).card : ℝ) := by
  have hD1 : 1 ≤ D_lam := (Nat.one_le_two_pow).trans hD8
  have h7n := (assigned_bounds_of_not_base1 hD1 hn hc hb1).2.2.2 hD8
  have hhigh_gt := two_mul_degenHighVerts_gt_of_not_base2 hb2
  set high := degenHighVerts d x.G W_sets
  have h16m : 7 * x.G.n < 16 * high.length := by omega
  have hm_pos : 0 < high.length := by omega
  have hm_le_n : high.length ≤ x.G.n := by
    dsimp only [high]; rw [degenHighVerts_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  refine ⟨hm_pos, ?_⟩
  classical
  have hML_eq : (Finset.univ.filter fun v : Fin x.G.n =>
      IsMostlyLightVertex x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c η v) =
      mostlyLightFinset x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c η := by
    ext v
    rw [Finset.mem_filter, mem_mostlyLightFinset_iff]
    exact and_iff_right (Finset.mem_univ v)
  rw [← hML_eq] at hfrac
  let GoodIdx : Finset (Fin high.length) := Finset.univ.filter fun j =>
    ∃ hv : high[j.val] < x.G.n, IsMostlyLightVertex x.G.toSimpleGraph
      (by simpa [Fintype.card_fin] using x.p) col d c η ⟨high[j.val], hv⟩
  let BadV : Finset (Fin x.G.n) := Finset.univ.filter fun v =>
    ¬ IsMostlyLightVertex x.G.toSimpleGraph
      (by simpa [Fintype.card_fin] using x.p) col d c η v
  have hBad_card : (BadV.card : ℝ) ≤ (x.G.n : ℝ) / 16 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin x.G.n)))
      (p := fun v => IsMostlyLightVertex x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c η v)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hpart_r : ((Finset.univ.filter fun v : Fin x.G.n =>
        IsMostlyLightVertex x.G.toSimpleGraph
          (by simpa [Fintype.card_fin] using x.p) col d c η v).card : ℝ) +
        (BadV.card : ℝ) = (x.G.n : ℝ) := by exact_mod_cast hpart
    linarith
  have hBadIdx_le :
      (Finset.univ.filter fun j : Fin high.length => j ∉ GoodIdx).card ≤ BadV.card := by
    have hlt_all : ∀ j : Fin high.length, high[j.val] < x.G.n := fun j => by
      have hm : high[j.val] ∈ (List.range x.G.n).filter (fun v =>
          (unassignedMask x.G.n W_sets).getD v false &&
            decide (d < degInMask x.G (unassignedMask x.G.n W_sets) v)) :=
        degenHighVerts_eq d x.G W_sets ▸ List.getElem_mem j.isLt
      exact List.mem_range.mp (List.mem_filter.mp hm).1
    have hnd : high.Nodup := by
      dsimp only [high]; rw [degenHighVerts_eq]
      exact List.nodup_range.filter _
    refine Finset.card_le_card_of_injOn (fun j => (⟨high[j.val], hlt_all j⟩ : Fin x.G.n))
      (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, GoodIdx,
        not_exists] at hj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj (hlt_all j)⟩)
    · have hv : high[j₁.val] = high[j₂.val] := congrArg Fin.val heq
      exact List.nodup_iff_injective_getElem.mp hnd hv
  have hGood_ge : (6 : ℝ) / 7 * (high.length : ℝ) ≤ (GoodIdx.card : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin high.length))) (p := fun j => j ∈ GoodIdx)
    have hf1 : (Finset.univ.filter fun j : Fin high.length => j ∈ GoodIdx) = GoodIdx := by
      ext j; simp
    rw [hf1, Finset.card_univ, Fintype.card_fin] at hpart
    have h1 : (GoodIdx.card : ℝ) +
        ((Finset.univ.filter fun j : Fin high.length => j ∉ GoodIdx).card : ℝ) =
        (high.length : ℝ) := by exact_mod_cast hpart
    have h2 : ((Finset.univ.filter fun j : Fin high.length => j ∉ GoodIdx).card : ℝ) ≤
        (BadV.card : ℝ) := by exact_mod_cast hBadIdx_le
    have h16_r : (7 : ℝ) * (x.G.n : ℝ) ≤ 16 * (high.length : ℝ) := by exact_mod_cast h16m.le
    linarith
  have hmod := card_mod_hit_real_ge (b := x.G.n + 10) hm_pos GoodIdx
  have hcard_eq : (Finset.univ.filter fun u : Fin (x.G.n + 10) → Bool =>
      (⟨bitsToNat (List.ofFn u) % high.length, Nat.mod_lt _ hm_pos⟩ : Fin high.length) ∈ GoodIdx) =
      (@Finset.filter (Fin (x.G.n + 10) → Bool) (fun u =>
        let v := high.getD (bitsToNat (List.ofFn u) % high.length) 0
        ∃ hv : v < x.G.n, IsMostlyLightVertex x.G.toSimpleGraph
          (by simpa [Fintype.card_fin] using x.p) col d c η ⟨v, hv⟩)
        (Classical.decPred _) Finset.univ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodIdx]
    have hlt := Nat.mod_lt (bitsToNat (List.ofFn u)) hm_pos
    rw [List.getD_eq_getElem high 0 hlt]
  rw [← hcard_eq]
  have hm_rpos : (0 : ℝ) < (high.length : ℝ) := by exact_mod_cast hm_pos
  have hrat_ge : (6 : ℝ) / 7 ≤ (GoodIdx.card : ℝ) / (high.length : ℝ) :=
    (le_div_iff₀ hm_rpos).mpr hGood_ge
  have herr_le : (GoodIdx.card : ℝ) / (2 : ℝ) ^ (x.G.n + 10) ≤ 1 / 1024 := by
    have hG_le : GoodIdx.card ≤ x.G.n :=
      (by simpa using Finset.card_le_univ GoodIdx : GoodIdx.card ≤ high.length).trans hm_le_n
    have hn_le_2n : (x.G.n : ℝ) ≤ (2 : ℝ) ^ x.G.n := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have hGr : (GoodIdx.card : ℝ) ≤ (2 : ℝ) ^ x.G.n :=
      (by exact_mod_cast hG_le : (GoodIdx.card : ℝ) ≤ x.G.n).trans hn_le_2n
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (2 : ℝ) ^ (x.G.n + 10) = (2 : ℝ) ^ x.G.n * 1024 := by rw [pow_add]; norm_num
    rw [hpow]; linarith
  have hcoef : (1 / 2 : ℝ) ≤ (GoodIdx.card : ℝ) / (high.length : ℝ) -
      (GoodIdx.card : ℝ) / (2 : ℝ) ^ (x.G.n + 10) := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hmod

/-! ### Good branch existence when a mostly-light high-degree vertex is sampled -/

/-- Whenever neither base case holds and `coin_block` selects a mostly-light vertex `u` in
`degenHighVerts`, there exists a branch choice `ch_idx < degenBranchFactor k d c` such that
`degenStepState` preserves `ConsistentWithColoring` and increases `|W|` by at least `d - c`. -/
theorem degenStep_good_branch {k d c : ℕ} {η_q : ℚ} (hη1 : η_q < 1 / 2)
    {x : ProfileInput k} {thresh : ℕ}
    {col : x.G.toSimpleGraph.Coloring (Fin k)} {W_sets : List (List Bool)}
    (hc : ConsistentWithColoring x.G x.p
      ((((1 / 2 - η_q).num.toNat) * x.G.n) / (1 / 2 - η_q).den) col W_sets)
    (hb1 : isDegenBase1 k (1 / 2 - η_q).num.toNat (1 / 2 - η_q).den x thresh W_sets = false)
    (hb2 : isDegenBase2 d x.G W_sets = false)
    {coin_block : List Bool}
    (hhigh_pos : 0 < (degenHighVerts d x.G W_sets).length)
    (hml : let high := degenHighVerts d x.G W_sets
      let u := high.getD (bitsToNat coin_block % high.length) 0
      ∃ hu : u < x.G.n, IsMostlyLightVertex x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c (η_q : ℝ) ⟨u, hu⟩) :
    ∃ ch_idx < degenBranchFactor k d c,
      let W' := degenStepState k (1 / 2 - η_q).num.toNat (1 / 2 - η_q).den d c x thresh W_sets
        coin_block ch_idx
      ConsistentWithColoring x.G x.p
        ((((1 / 2 - η_q).num.toNat) * x.G.n) / (1 / 2 - η_q).den) col W' ∧
      (assignedVerts x.G.n W_sets).length + (d - c) ≤ (assignedVerts x.G.n W').length := by
  set num := (1 / 2 - η_q).num.toNat
  set den := (1 / 2 - η_q).den
  set s_eta := (num * x.G.n) / den
  set high := degenHighVerts d x.G W_sets
  set idx := bitsToNat coin_block % high.length
  have hidx_lt : idx < high.length := Nat.mod_lt _ hhigh_pos
  set u := high.getD idx 0
  obtain ⟨hu_lt, _, R, hR_good, hR_exc⟩ := hml
  have hR_good_x : x.p.IsEtaGood (η_q : ℝ) R := by
    have hcast : ∀ {m : ℕ} (h : m = x.G.n) (p : Profile k x.G.n),
        (cast (congrArg (Profile k) h.symm) p).IsEtaGood (η_q : ℝ) R → p.IsEtaGood (η_q : ℝ) R := by
      intro m h p hp; subst h; exact hp
    exact hcast (Fintype.card_fin x.G.n) x.p (by simpa using hR_good)
  have hR_cnt : x.p.paletteCount R ≤ s_eta :=
    (isEtaGood_iff_paletteCount_le_rat x.p R hη1).mp hR_good_x
  have hu_mem : u ∈ high := by
    dsimp only [u]; rw [List.getD_eq_getElem _ 0 hidx_lt]; exact List.getElem_mem hidx_lt
  have hu_deg : d < degInMask x.G (unassignedMask x.G.n W_sets) u := by
    have hm : u ∈ degenHighVerts d x.G W_sets := hu_mem
    rw [degenHighVerts_eq] at hm
    have h := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  set U := unassignedMask x.G.n W_sets
  set nbrs := (List.range x.G.n).filter fun v => U.getD v false && adjBit x.G u v
  have hnbrs_len : nbrs.length = degInMask x.G U u := by
    rw [degInMask_eq]
    have haux : ∀ (l : List ℕ) (f : ℕ → Bool), (l.filter f).length = bitWeight (l.map f) := by
      intro l f; induction l with
      | nil => simp [bitWeight_nil]
      | cons a l ih =>
        rw [List.filter_cons, List.map_cons, bitWeight_cons]
        cases f a <;> simp [ih, Nat.add_comm]
    exact haux (List.range x.G.n) _
  have hnbrs_gt : d < nbrs.length := hnbrs_len.symm ▸ hu_deg
  have hnbrs_nd : nbrs.Nodup := List.nodup_range.filter _
  have hnbrs_spec : ∀ (j : ℕ) (hj : j < d),
      nbrs.getD j x.G.n < x.G.n ∧
      U.getD (nbrs.getD j x.G.n) false = true ∧
      x.G.toSimpleGraph.Adj ⟨u, hu_lt⟩ ⟨nbrs.getD j x.G.n, by
        have hj' : j < nbrs.length := lt_trans hj hnbrs_gt
        rw [List.getD_eq_getElem _ _ hj']
        exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hj')).1⟩ := by
    intro j hj
    have hj' : j < nbrs.length := lt_trans hj hnbrs_gt
    have hm := List.mem_filter.mp (List.getElem_mem hj')
    have hvlt : nbrs[j]'hj' < x.G.n := List.mem_range.mp hm.1
    obtain ⟨hU, hadj⟩ := Bool.and_eq_true_iff.mp hm.2
    simp only [List.getD_eq_getElem _ _ hj']
    exact ⟨hvlt, hU, ((adjBit_eq_true_iff x.G _ _).mp hadj).2.2⟩
  -- Define `drop_mask` marking neighbors among `nbrs[0 .. d - 1]` whose color is outside `R`.
  let drop_mask : List Bool := (List.range d).map fun j =>
    if h : nbrs.getD j x.G.n < x.G.n then decide (col ⟨nbrs.getD j x.G.n, h⟩ ∉ R) else true
  have hdrop_len : drop_mask.length = d := by simp [drop_mask]
  have hdrop_wt : bitWeight drop_mask ≤ c := by
    rw [bitWeight_eq_card_setOfBits hdrop_len]
    have hcard_le : (setOfBits d drop_mask).card ≤
        ((x.G.toSimpleGraph.neighborFinset ⟨u, hu_lt⟩).filter fun v => col v ∉ R).card := by
      refine Finset.card_le_card_of_injOn
        (fun j : Fin d => (⟨nbrs.getD j.val x.G.n, (hnbrs_spec j.val j.isLt).1⟩ : Fin x.G.n))
        (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_)
      · rw [Finset.mem_coe, mem_setOfBits_iff] at hj
        dsimp only [drop_mask] at hj
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
          List.getElem_range] at hj
        simp only [(hnbrs_spec j.val j.isLt).1, ↓reduceDIte, decide_eq_true_eq] at hj
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hj⟩)
        exact (x.G.toSimpleGraph.mem_neighborFinset ..).mpr (hnbrs_spec j.val j.isLt).2.2
      · have hv : nbrs.getD j₁.val x.G.n = nbrs.getD j₂.val x.G.n := congrArg Fin.val heq
        have hj₁ : j₁.val < nbrs.length := by omega
        have hj₂ : j₂.val < nbrs.length := by omega
        rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at hv
        have hfin := List.nodup_iff_injective_getElem.mp hnbrs_nd
          (a₁ := ⟨j₁.val, hj₁⟩) (a₂ := ⟨j₂.val, hj₂⟩) hv
        exact Fin.ext (congrArg (Fin.val (n := nbrs.length)) hfin)
    exact hcard_le.trans hR_exc
  have hdrop_mem : drop_mask ∈ lexBounded d c :=
    mem_lexBounded_iff.mpr ⟨hdrop_len, hdrop_wt⟩
  -- Find `r_idx < 2 ^ k` with `(lexBounded k k).getD r_idx [] = paletteBits k R`.
  have hR_mem_lex : paletteBits k R ∈ lexBounded k k :=
    mem_lexBounded_iff.mpr ⟨length_paletteBits k R, by
      rw [bitWeight_eq_card_setOfBits (length_paletteBits k R)]
      simpa using (Finset.card_le_univ (setOfBits k (paletteBits k R)))⟩
  rcases List.mem_iff_getElem.mp hR_mem_lex with ⟨r_idx, hr_len, hr_eq⟩
  have hr_lt : r_idx < 2 ^ k := by rwa [length_lexBounded_full] at hr_len
  have hR_getD : (lexBounded k k).getD r_idx [] = paletteBits k R := by
    rw [List.getD_eq_getElem _ _ hr_len, hr_eq]
  obtain ⟨ch_idx, hch_lt, hch_eq⟩ := exists_index_degenChoices hr_lt hdrop_mem
  refine ⟨ch_idx, hch_lt, ?_⟩
  set W' := degenStepState k num den d c x thresh W_sets coin_block ch_idx
  have hmin_eq : min high.length idx = idx := Nat.min_eq_right hidx_lt.le
  have hcnt_bits : paletteCountBits k (profileCountsList x.p) ((lexBounded k k).getD r_idx []) ≤
      s_eta := by
    rw [paletteCountBits_lexBounded_getD x.p hr_lt, hR_getD, finsetOfPalette_paletteBits]
    exact hR_cnt
  set kept := ((List.range d).filter fun j => !drop_mask.getD j false).map fun j =>
    nbrs.getD j x.G.n
  have hW'_eq : W' = (List.range (2 ^ k)).map fun r =>
      if decide (r = r_idx) then
        (List.range x.G.n).map fun v =>
          (W_sets.getD r []).getD v false || kept.any (fun z => z == v)
      else (W_sets.getD r []).take x.G.n := by
    have hne0 : (degenHighVerts d x.G W_sets).length ≠ 0 := Nat.ne_of_gt hhigh_pos
    dsimp only [W']; rw [degenStepState_eq]
    dsimp only
    simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne0, decide_false]
    dsimp only [high, idx, u, U, nbrs, s_eta, kept] at hmin_eq hcnt_bits ⊢
    rw [hmin_eq, hch_eq]
    simp only [hcnt_bits, decide_true, ↓reduceIte]
  have hkept_spec : ∀ v ∈ kept, ∃ hv : v < x.G.n, U.getD v false = true ∧ col ⟨v, hv⟩ ∈ R := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
    obtain ⟨hjr, hndrop⟩ := List.mem_filter.mp hj
    have hjd : j < d := List.mem_range.mp hjr
    rw [Bool.not_eq_true'] at hndrop
    rw [List.getD_eq_getElem drop_mask false (by simp [drop_mask, hjd])] at hndrop
    simp only [drop_mask, List.getElem_map, List.getElem_range, (hnbrs_spec j hjd).1, ↓reduceDIte,
      decide_eq_false_iff_not, not_not] at hndrop
    exact ⟨(hnbrs_spec j hjd).1, (hnbrs_spec j hjd).2.1, hndrop⟩
  have hkept_nd : kept.Nodup := by
    have hfj_nd : ((List.range d).filter fun j => !drop_mask.getD j false).Nodup :=
      List.nodup_range.filter _
    refine List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq => ?_) hfj_nd
    have h1 : j₁ < d := List.mem_range.mp (List.mem_filter.mp hj₁).1
    have h2 : j₂ < d := List.mem_range.mp (List.mem_filter.mp hj₂).1
    have h1' : j₁ < nbrs.length := by omega
    have h2' : j₂ < nbrs.length := by omega
    rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2'] at heq
    exact congrArg (Fin.val (n := nbrs.length))
      (List.nodup_iff_injective_getElem.mp hnbrs_nd (a₁ := ⟨j₁, h1'⟩) (a₂ := ⟨j₂, h2'⟩) heq)
  have hkept_len : d - c ≤ kept.length := by
    have hfilt_len : ((List.range d).filter fun j => !drop_mask.getD j false).length =
        d - bitWeight drop_mask := by
      have hpart := List.length_eq_length_filter_add (l := List.range d)
        (fun j => drop_mask.getD j false)
      rw [List.length_range] at hpart
      have hbw_eq : ((List.range d).filter fun j => drop_mask.getD j false).length =
          bitWeight drop_mask := by
        have haux : ∀ (l : List ℕ) (f : ℕ → Bool), (l.filter f).length = bitWeight (l.map f) := by
          intro l f; induction l with
          | nil => simp [bitWeight_nil]
          | cons a l ih =>
            rw [List.filter_cons, List.map_cons, bitWeight_cons]
            cases f a <;> simp [ih, Nat.add_comm]
        rw [haux]
        have hmap : ((List.range d).map fun j => drop_mask.getD j false) = drop_mask :=
          List.ext_getElem (by simp [hdrop_len]) fun j hj1 hj2 => by
            rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hj2]
        rw [hmap]
      omega
    rw [List.length_map, hfilt_len]; omega
  have hget_W' : ∀ r < 2 ^ k, W'.getD r [] =
      if decide (r = r_idx) then
        (List.range x.G.n).map fun v =>
          (W_sets.getD r []).getD v false || kept.any (fun z => z == v)
      else (W_sets.getD r []).take x.G.n := fun r hr => by
    rw [hW'_eq, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
  have hbit_W' : ∀ r < 2 ^ k, ∀ v < x.G.n, (W'.getD r []).getD v false =
      if r = r_idx then (W_sets.getD r []).getD v false || kept.any (fun z => z == v)
      else (W_sets.getD r []).getD v false := fun r hr v hv => by
    rw [hget_W' r hr]
    by_cases hreq : r = r_idx
    · simp only [hreq, decide_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
    · simp only [hreq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hrl : r < W_sets.length := hc.len.symm ▸ hr
      have hml : (W_sets.getD r []).length = x.G.n := by
        rw [List.getD_eq_getElem _ _ hrl]; exact hc.row_len _ (List.getElem_mem hrl)
      rw [List.take_of_length_le hml.le]
  have hU_false_of_mem : ∀ r < 2 ^ k, ∀ v < x.G.n, U.getD v false = true →
      (W_sets.getD r []).getD v false = false := fun r hr v hv hUv => by
    rw [getD_unassignedMask W_sets hv] at hUv
    simp only [Bool.not_eq_true', List.any_eq_false] at hUv
    have hrl : r < W_sets.length := hc.len.symm ▸ hr
    rw [List.getD_eq_getElem _ _ hrl]
    exact Bool.eq_false_iff.mpr (hUv _ (List.getElem_mem hrl))
  have hcons' : ConsistentWithColoring x.G x.p s_eta col W' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (degenStepState_wf ⟨hc.len, hc.row_len⟩ _ _).1
    · exact (degenStepState_wf ⟨hc.len, hc.row_len⟩ _ _).2
    · intro r hr v hbit
      rw [hbit_W' r hr v.val v.isLt] at hbit
      by_cases hreq : r = r_idx
      · simp only [hreq, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hbit
        rcases hbit with hold | ⟨z, hz, rfl⟩
        · exact hc.color_in r hr v (hreq ▸ hold)
        · obtain ⟨_, _, hcolR⟩ := hkept_spec v.val hz
          rw [hreq, hR_getD, finsetOfPalette_paletteBits]
          exact ⟨hcolR, hR_cnt⟩
      · simp only [hreq, ↓reduceIte] at hbit
        exact hc.color_in r hr v hbit
    · intro r₁ hr₁ r₂ hr₂ hne v hv
      rw [hbit_W' r₁ hr₁ v hv, hbit_W' r₂ hr₂ v hv]
      by_cases h1 : r₁ = r_idx
      · have h2 : r₂ ≠ r_idx := fun h => hne (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte]
        cases hkept_v : kept.any (fun z => z == v)
        · simpa using hc.disjoint r_idx hr_lt r₂ hr₂ (h1 ▸ hne) v hv
        · rcases List.any_eq_true.mp hkept_v with ⟨z, hz, hzv⟩
          have hz_eq : z = v := beq_iff_eq.mp hzv
          obtain ⟨_, hUv, _⟩ := hkept_spec v (hz_eq ▸ hz)
          rw [hU_false_of_mem r₂ hr₂ v hv hUv]
          simp
      · by_cases h2 : r₂ = r_idx
        · simp only [h1, h2, ↓reduceIte]
          cases hkept_v : kept.any (fun z => z == v)
          · simpa using hc.disjoint r₁ hr₁ r_idx hr_lt (h2 ▸ hne) v hv
          · rcases List.any_eq_true.mp hkept_v with ⟨z, hz, hzv⟩
            have hz_eq : z = v := beq_iff_eq.mp hzv
            obtain ⟨_, hUv, _⟩ := hkept_spec v (hz_eq ▸ hz)
            rw [hU_false_of_mem r₁ hr₁ v hv hUv]
            simp
        · simp only [h1, h2, ↓reduceIte]
          exact hc.disjoint r₁ hr₁ r₂ hr₂ hne v hv
  refine ⟨hcons', ?_⟩
  rw [assignedVerts_length_eq_sum hc, assignedVerts_length_eq_sum hcons']
  have hsum_step : ∀ r ∈ Finset.range (2 ^ k),
      (if r = r_idx then bitWeight (W_sets.getD r []) + kept.length
       else bitWeight (W_sets.getD r [])) = bitWeight (W'.getD r []) := by
    intro r hr
    have hrk : r < 2 ^ k := Finset.mem_range.mp hr
    have hrl1 : r < W_sets.length := hc.len.symm ▸ hrk
    have hrl2 : r < W'.length := hcons'.len.symm ▸ hrk
    have hml1 : (W_sets.getD r []).length = x.G.n := by
      rw [List.getD_eq_getElem _ _ hrl1]; exact hc.row_len _ (List.getElem_mem hrl1)
    have hml2 : (W'.getD r []).length = x.G.n := by
      rw [List.getD_eq_getElem _ _ hrl2]; exact hcons'.row_len _ (List.getElem_mem hrl2)
    rw [bitWeight_eq_card_setOfBits hml1, bitWeight_eq_card_setOfBits hml2]
    by_cases hreq : r = r_idx
    · simp only [hreq, ↓reduceIte]
      let Kfin : Finset (Fin x.G.n) := Finset.univ.filter fun v => v.val ∈ kept
      have hK_card : Kfin.card = kept.length := by
        rw [← Fintype.card_fin kept.length, ← Finset.card_univ]; symm
        have hlt_k : ∀ j : Fin kept.length, kept[j.val] < x.G.n := fun j =>
          (hkept_spec _ (List.getElem_mem j.isLt)).1
        refine Finset.card_bij (fun (j : Fin kept.length) _ =>
          (⟨kept[j.val], hlt_k j⟩ : Fin x.G.n)) ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem j.isLt⟩
        · intro j₁ _ j₂ _ h
          exact List.nodup_iff_injective_getElem.mp hkept_nd (congrArg Fin.val h)
        · intro v hv
          rcases List.mem_iff_getElem.mp (Finset.mem_filter.mp hv).2 with ⟨j, hj, heq⟩
          exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext heq⟩
      have hdisj_K : Disjoint (setOfBits x.G.n (W_sets.getD r_idx [])) Kfin := by
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        have hmem_k : v.val ∈ kept := (Finset.mem_filter.mp hv2).2
        have hUv := (hkept_spec v.val hmem_k).2.1
        have hf := hU_false_of_mem r_idx hr_lt v.val v.isLt hUv
        rw [mem_setOfBits_iff, hf] at hv1
        exact absurd hv1 (by decide)
      have hunion : setOfBits x.G.n (W'.getD r_idx []) =
          setOfBits x.G.n (W_sets.getD r_idx []) ∪ Kfin := by
        ext v
        simp only [mem_setOfBits_iff, Finset.mem_union, Kfin, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rw [hbit_W' r_idx hr_lt v.val v.isLt]
        simp only [↓reduceIte, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        constructor
        · rintro (h | ⟨z, hz, rfl⟩)
          · exact Or.inl h
          · exact Or.inr hz
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨v.val, h, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj_K, hK_card]
    · simp only [hreq, ↓reduceIte]
      congr 1; ext v
      simp only [mem_setOfBits_iff]
      rw [hbit_W' r hrk v.val v.isLt]
      simp only [hreq, ↓reduceIte]
  rw [← Finset.sum_congr rfl hsum_step]
  have hsum_add : (∑ r ∈ Finset.range (2 ^ k),
      if r = r_idx then bitWeight (W_sets.getD r []) + kept.length
      else bitWeight (W_sets.getD r [])) =
      (∑ r ∈ Finset.range (2 ^ k), bitWeight (W_sets.getD r [])) + kept.length := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr_lt),
      ← Finset.add_sum_erase (Finset.range (2 ^ k)) (fun r => bitWeight (W_sets.getD r []))
        (Finset.mem_range.mpr hr_lt)]
    simp only [↓reduceIte]
    have hrest : ∑ r ∈ (Finset.range (2 ^ k)).erase r_idx,
        (if r = r_idx then bitWeight (W_sets.getD r []) + kept.length
         else bitWeight (W_sets.getD r [])) =
        ∑ r ∈ (Finset.range (2 ^ k)).erase r_idx, bitWeight (W_sets.getD r []) :=
      Finset.sum_congr rfl fun r hr => by simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]
    rw [hrest]; omega
  rw [hsum_add]; omega

/-! ### Digit-trajectory correspondence and `degenTrial_prob_ge` -/

/-- Explicit step-by-step walk along a digit list `digits : List ℕ`. -/
def degenFoldDigits (k num den d c : ℕ) (x : ProfileInput k) (thresh : ℕ)
    (trial_coins : List Bool) (digits : List ℕ) : List (List Bool) :=
  (List.range digits.length).foldl
    (fun W i =>
      degenStepState k num den d c x thresh W
        ((trial_coins.drop (i * (x.G.n + 10))).take (x.G.n + 10)) (digits.getD i 0))
    (degenInitSets k x.G.n)

/-- Slice invariance of `degenWalk`: trial `trialIdx` on a full coin string `w` of length
`≥ (trialIdx + 1) * (L_max * (n + 10))` equals trial `0` on the sliced trial block. -/
theorem degenWalk_slice_eq {k num den d c : ℕ} (x : ProfileInput k) (thresh L_max : ℕ)
    (w : List Bool) (trialIdx branchIdx : ℕ)
    (hw : (trialIdx + 1) * (L_max * (x.G.n + 10)) ≤ w.length) (hL : 1 ≤ L_max) :
    degenWalk k num den d c x thresh L_max w trialIdx branchIdx =
      degenWalk k num den d c x thresh L_max
        ((w.drop (trialIdx * (L_max * (x.G.n + 10)))).take (L_max * (x.G.n + 10))) 0 branchIdx := by
  rw [degenWalk_eq, degenWalk_eq]
  dsimp only
  have hLb : 1 ≤ L_max * (x.G.n + 10) := Nat.mul_pos hL (by omega)
  have ht_le : trialIdx ≤ w.length :=
    (Nat.le_mul_of_pos_right trialIdx hLb).trans
      ((Nat.mul_le_mul_right _ (Nat.le_succ trialIdx)).trans hw)
  have hmin1 : min w.length trialIdx = trialIdx := Nat.min_eq_right ht_le
  have hmin2 : min ((w.drop (trialIdx * (L_max * (x.G.n + 10)))).take (L_max * (x.G.n + 10))).length
      0 = 0 := Nat.min_eq_right (Nat.zero_le _)
  rw [hmin1, hmin2, Nat.zero_mul, List.drop_zero, List.take_take, min_self]

/-- Exact equivalence between `degenWalk` at `branchIdx = encodeBaseK B digits` and
`degenFoldDigits` on `trial_coins` (`digits.length = L_max`, all entries `< B`). -/
theorem degenWalk_eq_foldl_digits {k num den d c : ℕ} (x : ProfileInput k) (thresh : ℕ)
    (trial_coins : List Bool) (digits : List ℕ)
    (hdig : ∀ a ∈ digits, a < degenBranchFactor k d c) :
    degenWalk k num den d c x thresh digits.length trial_coins 0
      (encodeBaseK (degenBranchFactor k d c) digits) =
      degenFoldDigits k num den d c x thresh trial_coins digits := by
  set B := degenBranchFactor k d c
  have hBpos : 0 < B := degenBranchFactor_pos k d c
  rw [degenWalk_eq]; dsimp only [degenFoldDigits]
  have hmin0 : min trial_coins.length 0 = 0 := Nat.min_eq_right (Nat.zero_le _)
  rw [hmin0, Nat.zero_mul, List.drop_zero]
  have hgen : ∀ (ds : List ℕ) (offset : ℕ) (W : List (List Bool)), (∀ a ∈ ds, a < B) →
      (((List.range ds.length).map (· + offset)).foldl
        (fun (st : List (List Bool) × ℕ) (step_i : ℕ) =>
          let coin_blk := ((trial_coins.take ((offset + ds.length) * (x.G.n + 10))).drop
            (step_i * (x.G.n + 10))).take (x.G.n + 10)
          (degenStepState k num den d c x thresh st.1 coin_blk (min B (st.2 % B)), st.2 / B))
        (W, encodeBaseK B ds)).1 =
      ((List.range ds.length).map (· + offset)).foldl
        (fun W' step_i =>
          let coin_blk := (trial_coins.drop (step_i * (x.G.n + 10))).take (x.G.n + 10)
          degenStepState k num den d c x thresh W' coin_blk (ds.getD (step_i - offset) 0))
        W := by
    intro ds; induction ds with
    | nil => intro offset W _; simp
    | cons a ds ih =>
      intro offset W hds
      have ha : a < B := hds a (List.mem_cons_self ..)
      have hmod : (a + B * encodeBaseK B ds) % B = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have hdiv : (a + B * encodeBaseK B ds) / B = encodeBaseK B ds := by
        rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt ha, zero_add]
      have htake_eq : ((trial_coins.take ((offset + (ds.length + 1)) * (x.G.n + 10))).drop
          (offset * (x.G.n + 10))).take (x.G.n + 10) =
          (trial_coins.drop (offset * (x.G.n + 10))).take (x.G.n + 10) := by
        rw [List.drop_take, List.take_take]
        congr 1
        have hlen : (offset + (ds.length + 1)) * (x.G.n + 10) - offset * (x.G.n + 10) =
            (ds.length + 1) * (x.G.n + 10) := by
          rw [Nat.add_mul, Nat.add_sub_cancel_left]
        rw [hlen, Nat.min_eq_left]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.zero_add,
        List.foldl_cons, List.foldl_cons, List.map_map]
      simp only [encodeBaseK_cons, hmod, hdiv, Nat.min_eq_right ha.le, Nat.sub_self,
        List.getD_cons_zero, htake_eq]
      have hfn1 : ((· + offset) ∘ Nat.succ) = (· + (offset + 1)) := by
        funext i; simp; omega
      rw [hfn1]
      have heq_len : offset + (ds.length + 1) = (offset + 1) + ds.length := by omega
      have hstep_ih := ih (offset + 1)
        (degenStepState k num den d c x thresh W
          ((trial_coins.drop (offset * (x.G.n + 10))).take (x.G.n + 10)) a)
        (fun z hz => hds z (List.mem_cons_of_mem a hz))
      have hL_eq : ((List.range ds.length).map (· + (offset + 1))).foldl
          (fun (st : List (List Bool) × ℕ) (step_i : ℕ) =>
            let coin_blk := ((trial_coins.take ((offset + (ds.length + 1)) * (x.G.n + 10))).drop
              (step_i * (x.G.n + 10))).take (x.G.n + 10)
            (degenStepState k num den d c x thresh st.1 coin_blk (min B (st.2 % B)), st.2 / B))
          (degenStepState k num den d c x thresh W
            ((trial_coins.drop (offset * (x.G.n + 10))).take (x.G.n + 10)) a, encodeBaseK B ds) =
          ((List.range ds.length).map (· + (offset + 1))).foldl
          (fun (st : List (List Bool) × ℕ) (step_i : ℕ) =>
            let coin_blk := ((trial_coins.take (((offset + 1) + ds.length) * (x.G.n + 10))).drop
              (step_i * (x.G.n + 10))).take (x.G.n + 10)
            (degenStepState k num den d c x thresh st.1 coin_blk (min B (st.2 % B)), st.2 / B))
          (degenStepState k num den d c x thresh W
            ((trial_coins.drop (offset * (x.G.n + 10))).take (x.G.n + 10)) a,
            encodeBaseK B ds) := by
        rw [heq_len]
      rw [hL_eq, hstep_ih]
      have hR_eq : ∀ (l : List ℕ) (W0 : List (List Bool)),
          (∀ j ∈ l, offset + 1 ≤ j) →
          l.foldl (fun W' step_i =>
            degenStepState k num den d c x thresh W'
              ((trial_coins.drop (step_i * (x.G.n + 10))).take (x.G.n + 10))
              (ds.getD (step_i - (offset + 1)) 0)) W0 =
          l.foldl (fun W' step_i =>
            degenStepState k num den d c x thresh W'
              ((trial_coins.drop (step_i * (x.G.n + 10))).take (x.G.n + 10))
              ((a :: ds).getD (step_i - offset) 0)) W0 := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons j l ihl =>
          intro W0 hl
          have hj : offset + 1 ≤ j := hl j (List.mem_cons_self ..)
          have hsub : j - offset = (j - (offset + 1)) + 1 := by omega
          rw [List.foldl_cons, List.foldl_cons, hsub, List.getD_cons_succ]
          exact ihl _ fun z hz => hl z (List.mem_cons_of_mem j hz)
      exact hR_eq _ _ fun j hj => by
        rcases List.mem_map.mp hj with ⟨i, _, rfl⟩; omega
  have h0 := hgen digits 0 (degenInitSets k x.G.n) hdig
  have hmap0 : (List.range digits.length).map (· + 0) = List.range digits.length := by
    simp
  simpa only [hmap0, zero_add, Nat.sub_zero] using h0

/-- **Single-trial success probability of `Lemma lem:degen` (`main.tex:298`)**:
on any `yes`-instance of `degenPromise k d c (η_q : ℝ)` with `1 ≤ n`, `c < d`, and
`2 ^ (k + 3) ≤ D_lam`, at least a `(1 / 2) ^ L_max` fraction of single-trial coin strings
`u ∈ {0, 1}^{L_max * (n + 10)}` admit a branch `branchIdx < B ^ L_max` reaching a
coloring-consistent Base Case 1 or Base Case 2 leaf. -/
theorem degenTrial_prob_ge {k d c D_lam : ℕ} {η_q : ℚ} (hη1 : η_q < 1 / 2)
    (hcd : c < d) (hD8 : 2 ^ (k + 3) ≤ D_lam)
    {x : ProfileInput k} (hn : 1 ≤ x.G.n)
    {col : x.G.toSimpleGraph.Coloring (Fin k)}
    (hfrac : (15 : ℝ) / 16 * (x.G.n : ℝ) ≤
      ((mostlyLightFinset x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d c (η_q : ℝ)).card : ℝ)) :
    let num := (1 / 2 - η_q).num.toNat
    let den := (1 / 2 - η_q).den
    let thresh := (x.G.n + D_lam - 1) / D_lam
    let L_max := (2 ^ k * thresh + (d - c) - 1) / (d - c) + 1
    let B := degenBranchFactor k d c
    (1 / 2 : ℝ) ^ L_max * (2 : ℝ) ^ (L_max * (x.G.n + 10)) ≤
      ((@Finset.filter (Fin (L_max * (x.G.n + 10)) → Bool) (fun u =>
        ∃ branchIdx < B ^ L_max,
          let W := degenWalk k num den d c x thresh L_max (List.ofFn u) 0 branchIdx
          ConsistentWithColoring x.G x.p ((num * x.G.n) / den) col W ∧
          (isDegenBase1 k num den x thresh W = true ∨ isDegenBase2 d x.G W = true))
        (Classical.decPred _) Finset.univ).card : ℝ) := by
  intro num den thresh L_max B
  classical
  have hBpos : 0 < B := degenBranchFactor_pos k d c
  have hD1 : 1 ≤ D_lam := Nat.one_le_two_pow.trans hD8
  let Good : (List (List Bool) × List ℕ) → Prop := fun st =>
    ConsistentWithColoring x.G x.p ((num * x.G.n) / den) col st.1 ∧
    (∀ a ∈ st.2, a < B) ∧
    (isDegenBase1 k num den x thresh st.1 = true ∨
      isDegenBase2 d x.G st.1 = true ∨
      st.2.length * (d - c) ≤ (assignedVerts x.G.n st.1).length)
  let next : (List (List Bool) × List ℕ) → List Bool → (List (List Bool) × List ℕ) :=
    fun st blk =>
      if h : ∃ ch < B,
          Good (degenStepState k num den d c x thresh st.1 blk ch, st.2 ++ [ch]) then
        let ch := Classical.choose h
        (degenStepState k num den d c x thresh st.1 blk ch, st.2 ++ [ch])
      else (degenStepState k num den d c x thresh st.1 blk 0, st.2 ++ [0])
  have hstep_prob : ∀ st, Good st →
      (1 / 2 : ℝ) * (2 : ℝ) ^ (x.G.n + 10) ≤
        ((Finset.univ.filter fun u : Fin (x.G.n + 10) → Bool =>
          Good (next st (List.ofFn u))).card : ℝ) := by
    intro st ⟨hcons, hdig, hprog⟩
    by_cases hbase : isDegenBase1 k num den x thresh st.1 = true ∨
        isDegenBase2 d x.G st.1 = true
    · have hall : ∀ u : Fin (x.G.n + 10) → Bool, Good (next st (List.ofFn u)) := fun u => by
        have hex : ∃ ch < B,
            Good (degenStepState k num den d c x thresh st.1 (List.ofFn u) ch, st.2 ++ [ch]) := by
          refine ⟨0, hBpos, ?_⟩
          have hstay : degenStepState k num den d c x thresh st.1 (List.ofFn u) 0 = st.1 := by
            rw [degenStepState_eq]
            rcases hbase with h | h <;> simp [h]
          rw [hstay]
          refine ⟨hcons, fun a ha => ?_, ?_⟩
          · rcases List.mem_append.mp ha with h | h
            · exact hdig a h
            · rw [List.mem_singleton.mp h]; exact hBpos
          · rcases hbase with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        dsimp only [next]
        simp only [hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).2
      have hcard : (Finset.univ.filter fun u : Fin (x.G.n + 10) → Bool =>
          Good (next st (List.ofFn u))).card = 2 ^ (x.G.n + 10) := by
        rw [Finset.filter_true_of_mem fun u _ => hall u, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      rw [hcard]; push_cast
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (x.G.n + 10) := by positivity
      linarith
    · push Not at hbase
      have hb1 : isDegenBase1 k num den x thresh st.1 = false := Bool.eq_false_iff.mpr hbase.1
      have hb2 : isDegenBase2 d x.G st.1 = false := Bool.eq_false_iff.mpr hbase.2
      have hlen_le : st.2.length * (d - c) ≤ (assignedVerts x.G.n st.1).length := by
        rcases hprog with h | h | h
        · exact absurd h hbase.1
        · exact absurd h hbase.2
        · exact h
      obtain ⟨hhpos, hblocks⟩ := highVerts_mostlyLight_blocks hD8 hn hfrac hcons hb1 hb2
      refine hblocks.trans ?_
      exact_mod_cast Finset.card_le_card fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨ch, hch, hcons', hgrow⟩ := degenStep_good_branch hη1 hcons hb1 hb2 hhpos hu
        have hex : ∃ ch' < B,
            Good (degenStepState k num den d c x thresh st.1 (List.ofFn u) ch', st.2 ++ [ch']) :=
          ⟨ch, hch, hcons', fun a ha => by
            rcases List.mem_append.mp ha with h | h
            · exact hdig a h
            · rw [List.mem_singleton.mp h]; exact hch,
            Or.inr (Or.inr (by
              rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
              dsimp only [num, den] at hgrow ⊢
              omega))⟩
        dsimp only [next]; simp only [hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).2
  have hinit_good : Good (degenInitSets k x.G.n, []) :=
    ⟨degenInitSets_consistent x.G x.p ((num * x.G.n) / den) col,
      fun _ h => absurd h List.not_mem_nil, Or.inr (Or.inr (by simp))⟩
  have hchain := acceptCount_chain_ge next Good (x.G.n + 10) (1 / 2) (by norm_num) hstep_prob
    L_max (degenInitSets k x.G.n, []) hinit_good
  -- Show that any `u` reaching a `Good` state at step `L_max` corresponds to a valid `branchIdx`.
  have hfold_traj : ∀ (u : List Bool) (t : ℕ),
      let res := (List.range t).foldl
        (fun st i => next st ((u.drop (i * (x.G.n + 10))).take (x.G.n + 10)))
        (degenInitSets k x.G.n, [])
      res.2.length = t ∧ res.1 = degenFoldDigits k num den d c x thresh u res.2 := by
    intro u t; induction t with
    | zero => simp [degenFoldDigits]
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl
        (fun st i => next st ((u.drop (i * (x.G.n + 10))).take (x.G.n + 10)))
        (degenInitSets k x.G.n, [])
      obtain ⟨hlen_st, hW_st⟩ := ih
      have hnext_shape : ∃ ch, next st ((u.drop (t * (x.G.n + 10))).take (x.G.n + 10)) =
          (degenStepState k num den d c x thresh st.1
            ((u.drop (t * (x.G.n + 10))).take (x.G.n + 10)) ch, st.2 ++ [ch]) := by
        dsimp only [next]; split_ifs with h
        · exact ⟨Classical.choose h, rfl⟩
        · exact ⟨0, rfl⟩
      rcases hnext_shape with ⟨ch, hch_eq⟩
      rw [hch_eq]
      refine ⟨by simp [hlen_st], ?_⟩
      dsimp only [degenFoldDigits]
      rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil, hlen_st]
      have hget_last : (st.2 ++ [ch]).getD t 0 = ch := by
        rw [List.getD_eq_getElem _ _ (by simp [hlen_st]),
          List.getElem_append_right (by omega)]
        simp [hlen_st]
      have hpref : (List.range t).foldl
          (fun W i => degenStepState k num den d c x thresh W
            ((u.drop (i * (x.G.n + 10))).take (x.G.n + 10)) ((st.2 ++ [ch]).getD i 0))
          (degenInitSets k x.G.n) = st.1 := by
        rw [hW_st]; dsimp only [degenFoldDigits]; rw [hlen_st]
        have haux : ∀ (l : List ℕ) (W0 : List (List Bool)), (∀ i ∈ l, i < t) →
            l.foldl (fun W i => degenStepState k num den d c x thresh W
              ((u.drop (i * (x.G.n + 10))).take (x.G.n + 10)) ((st.2 ++ [ch]).getD i 0)) W0 =
            l.foldl (fun W i => degenStepState k num den d c x thresh W
              ((u.drop (i * (x.G.n + 10))).take (x.G.n + 10)) (st.2.getD i 0)) W0 := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons a l ihl =>
            intro W0 hl
            have ha : a < st.2.length := hlen_st.symm ▸ hl a (List.mem_cons_self ..)
            have hget : (st.2 ++ [ch]).getD a 0 = st.2.getD a 0 := by
              rw [List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_append_left ha, ← List.getD_eq_getElem _ _ ha]
            rw [List.foldl_cons, List.foldl_cons, hget]
            exact ihl _ fun z hz => hl z (List.mem_cons_of_mem a hz)
        exact haux (List.range t) _ fun i hi => List.mem_range.mp hi
      rw [hpref, hget_last]
  refine hchain.trans ?_
  exact_mod_cast Finset.card_le_card fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨hlen_d, hW_eq⟩ := hfold_traj (List.ofFn u) L_max
    set res := (List.range L_max).foldl
      (fun st i => next st (((List.ofFn u).drop (i * (x.G.n + 10))).take (x.G.n + 10)))
      (degenInitSets k x.G.n, [])
    obtain ⟨hcons, hdig, hprog⟩ := hu
    have hbr_lt : encodeBaseK B res.2 < B ^ L_max :=
      hlen_d ▸ encodeBaseK_lt hBpos res.2 hdig
    have hwalk_eq : degenWalk k num den d c x thresh L_max (List.ofFn u) 0 (encodeBaseK B res.2) =
        res.1 := by
      rw [hW_eq]
      have h :=
        degenWalk_eq_foldl_digits (num := num) (den := den) x thresh (List.ofFn u) res.2 hdig
      rwa [hlen_d] at h
    refine ⟨encodeBaseK B res.2, hbr_lt, hwalk_eq.symm ▸ hcons, ?_⟩
    rw [hwalk_eq]
    rcases hprog with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · by_contra hnot
      push Not at hnot
      have hb1 : isDegenBase1 k num den x thresh res.1 = false := Bool.eq_false_iff.mpr hnot.1
      have hW_lt := (assigned_bounds_of_not_base1 hD1 hn hcons hb1).2.1
      rw [hlen_d] at h
      have hceil : 2 ^ k * thresh ≤ L_max * (d - c) := by
        have hr_pos : 0 < d - c := by omega
        have hdm := Nat.div_add_mod (2 ^ k * thresh + (d - c) - 1) (d - c)
        have hlt := Nat.mod_lt (2 ^ k * thresh + (d - c) - 1) hr_pos
        dsimp only [L_max]
        rw [Nat.add_mul, one_mul]
        rw [Nat.mul_comm] at hdm
        omega
      dsimp only [thresh] at hceil hW_lt ⊢
      omega

end Papers.arxiv_2607_27159
