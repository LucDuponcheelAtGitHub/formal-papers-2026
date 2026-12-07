module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Defs

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Papers.arxiv_2606_07310.Defs

/-!
# Hypergraph Ramsey Partitioning and Geometric Gap Subsets

This module formalizes the hypergraph Ramsey block-sum partitioning lemma and its geometric gap
subset corollaries for finite subsets of `ℕ`:

1. **Monotone block-sum partitioning (`M = 1` base case)**: using two-color `3`-uniform hypergraph
   Ramsey theory (`Finset.exists_isHypergraphRamsey₂`), every sequence `p : ℕ → ℕ` admits `r + 1`
   consecutive index blocks whose sums are either nondecreasing or nonincreasing.
2. **Geometric block-sum partitioning**: for every multiplier `M ≥ 2` and length `r ≥ 1`,
   aggregating `M^0, M^1, ..., M^r` (respectively `M^r, M^{r-1}, ..., M^0`) monotone blocks yields
   consecutive blocks whose sums grow or decay geometrically by at least `M`.
3. **Geometric gap subsets**: applying geometric block-sum partitioning to consecutive differences
   of a finite set `A : Finset ℕ` extracts a strictly increasing sequence `a_0 < ... < a_r` in `A`
   whose consecutive gaps grow or decay by a factor of at least `M`.

## Main declarations

* `Papers.arxiv_2606_07310.exists_monotone_block_sum_partition_one`: the `M = 1` base case via
  `3`-uniform hypergraph Ramsey numbers, producing `r + 1` consecutive blocks with monotone sums.
* `Papers.arxiv_2606_07310.exists_geom_block_sum_partition`: geometric block-sum partitioning with
  ratio `M` across `r + 1` consecutive blocks.
* `Papers.arxiv_2606_07310.exists_geom_gaps_subset`: existence of `r + 1` elements in any
  `K`-element subset `A : Finset ℕ` whose consecutive gaps either grow or decay geometrically by
  ratio `M`.
* `Papers.arxiv_2606_07310.exists_geom_gaps_subset_of_le`: extension of `exists_geom_gaps_subset` to
  finite sets of cardinality at least `K`.
* `Papers.arxiv_2606_07310.exists_geom_gaps_subset_with_edge_gap`: strengthened geometric gap
  extraction also enforcing `M ≤ b 1 - b 0` in the increasing branch and `M ≤ b r - b (r - 1)` in
  the decreasing branch.

## Source correspondence

Corresponds to `main.tex`:
* Lemma 3.7 (Eqs. (5)–(6), `main.tex:441-450`):
  `Papers.arxiv_2606_07310.exists_monotone_block_sum_partition_one`,
  `Papers.arxiv_2606_07310.exists_geom_block_sum_partition`.
* Corollary 3.8 (`main.tex:465-474`): `Papers.arxiv_2606_07310.exists_geom_gaps_subset`,
  `Papers.arxiv_2606_07310.exists_geom_gaps_subset_of_le`,
  `Papers.arxiv_2606_07310.exists_geom_gaps_subset_with_edge_gap`.
-/

public section

namespace Papers.arxiv_2606_07310

/-! ### Private combinatorial and telescoping helpers -/

private lemma card_triple_of_lt {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x < y) (hyz : y < z) : ({x, y, z} : Finset α).card = 3 := by
  have hxz : x < z := hxy.trans hyz
  have hx : x ∉ ({y, z} : Finset α) := by simp [hxy.ne, hxz.ne]
  have hy : y ∉ ({z} : Finset α) := by simp [hyz.ne]
  rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]

private lemma orderEmbOfFin_triple {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x < y) (hyz : y < z) (he : ({x, y, z} : Finset α).card = 3) :
    ({x, y, z} : Finset α).orderEmbOfFin he 0 = x ∧
      ({x, y, z} : Finset α).orderEmbOfFin he 1 = y ∧
      ({x, y, z} : Finset α).orderEmbOfFin he 2 = z := by
  let f : Fin 3 → α := ![x, y, z]
  have hxz : x < z := hxy.trans hyz
  have hf_mem : ∀ i : Fin 3, f i ∈ ({x, y, z} : Finset α) := fun i ↦ by
    fin_cases i <;> simp [f]
  have hf_mono : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have heq : ⇑(({x, y, z} : Finset α).orderEmbOfFin he) = f :=
    (Finset.orderEmbOfFin_unique he hf_mem hf_mono).symm
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩

private lemma sum_Ico_map_eq_sum_Ico {i p : ℕ → ℕ} {N a b : ℕ}
    (hmono : StrictMonoOn i (Finset.Iic N)) (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j ∈ Finset.Ico (i a) (i b), p j =
      ∑ m ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico (i m) (i (m + 1)), p j := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have hbN' : b ≤ N := Nat.le_of_succ_le hbN
      have hia : i a ≤ i b := hmono.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hab'.trans hbN')))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hbN')) hab'
      have hib : i b ≤ i (b + 1) := hmono.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hbN'))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hbN)) (Nat.le_succ b)
      rw [← Finset.sum_Ico_consecutive p hia hib, ih hab' hbN', Finset.sum_Ico_succ_top hab']

private lemma monotone_of_step_Icc {B : ℕ → ℕ} {R : ℕ}
    (hstep : ∀ m ∈ Finset.Icc 1 R, B (m - 1) ≤ B m) {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ R) :
    B x ≤ B y := by
  induction y with
  | zero =>
    obtain rfl : x = 0 := Nat.eq_zero_of_le_zero hxy
    exact le_rfl
  | succ y ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have h1 : B x ≤ B y := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hy)
      have h2 : B y ≤ B (y + 1) :=
        hstep (y + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 y, hy⟩)
      exact h1.trans h2

private lemma antitone_of_step_Icc {B : ℕ → ℕ} {R : ℕ}
    (hstep : ∀ m ∈ Finset.Icc 1 R, B m ≤ B (m - 1)) {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ R) :
    B y ≤ B x := by
  induction y with
  | zero =>
    obtain rfl : x = 0 := Nat.eq_zero_of_le_zero hxy
    exact le_rfl
  | succ y ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have h1 : B (y + 1) ≤ B y :=
        hstep (y + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 y, hy⟩)
      have h2 : B y ≤ B x := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hy)
      exact h1.trans h2

private lemma sum_pow_le_pow {M : ℕ} (hM : 2 ≤ M) (n : ℕ) :
    ∑ t ∈ Finset.range n, M ^ t ≤ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    calc (∑ t ∈ Finset.range n, M ^ t) + M ^ n
        ≤ M ^ n + M ^ n := Nat.add_le_add_right ih _
      _ = 2 * M ^ n := (two_mul _).symm
      _ ≤ M * M ^ n := Nat.mul_le_mul_right _ hM

private lemma mono_on_Icc_of_succ {b : ℕ → ℕ} {K : ℕ}
    (hstep : ∀ j, 1 ≤ j → j < K → b j ≤ b (j + 1)) {u v : ℕ}
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ K) : b u ≤ b v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · have huv' : u ≤ v := Nat.le_of_lt_succ hlt
      exact (ih huv' (Nat.le_of_succ_le hv)).trans (hstep v (hu.trans huv') hv)

private lemma sum_Ico_sub_of_step {b : ℕ → ℕ} {K u v : ℕ}
    (hstep : ∀ j, 1 ≤ j → j < K → b j ≤ b (j + 1))
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ K) :
    ∑ j ∈ Finset.Ico u v, (b (j + 1) - b j) = b v - b u := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have huv' : u ≤ v := Nat.le_of_lt_succ hlt
      have hbuv : b u ≤ b v := mono_on_Icc_of_succ hstep hu huv' (Nat.le_of_succ_le hv)
      have hbvv : b v ≤ b (v + 1) := hstep v (hu.trans huv') hv
      rw [Finset.sum_Ico_succ_top huv', ih huv' (Nat.le_of_succ_le hv)]
      omega

private lemma exists_shifted_idx_of_card {K r : ℕ} {S : Finset (Fin K)} (hScard : S.card = r + 2) :
    ∃ (idx : ℕ → ℕ) (emb : Fin (r + 2) ↪o Fin K),
      emb = S.orderEmbOfFin hScard ∧
      StrictMonoOn idx (Finset.Iic (r + 1)) ∧ 1 ≤ idx 0 ∧ idx (r + 1) ≤ K ∧
      ∀ (l : ℕ) (hl : l ≤ r + 1), idx l = (emb ⟨l, by omega⟩).val + 1 := by
  let emb := S.orderEmbOfFin hScard
  let idx : ℕ → ℕ := fun l ↦ if hl : l < r + 2 then (emb ⟨l, hl⟩).val + 1 else 0
  have hidx_eq : ∀ (l : ℕ) (hl : l ≤ r + 1), idx l = (emb ⟨l, by omega⟩).val + 1 := fun l hl ↦ by
    have hlt : l < r + 2 := by omega
    simp [idx, hlt]
  have hmono : StrictMonoOn idx (Finset.Iic (r + 1)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
    rw [hidx_eq x hx, hidx_eq y hy]
    exact Nat.add_lt_add_right (emb.strictMono (Fin.mk_lt_mk.mpr hxy)) 1
  refine ⟨idx, emb, rfl, hmono, ?_, ?_, hidx_eq⟩
  · rw [hidx_eq 0 (Nat.zero_le _)]; omega
  · rw [hidx_eq (r + 1) le_rfl]; exact Nat.succ_le_of_lt (emb _).isLt

/-! ### Monotone and geometric block-sum partitioning -/

/-- For every `r ≥ 1`, there exists `K ≥ 1` such that every sequence `p : ℕ → ℕ` admits a strictly
increasing partition `1 ≤ idx 0 < idx 1 < ... < idx (r + 1) ≤ K` whose `r + 1` consecutive block
sums are either nondecreasing or nonincreasing. -/
theorem exists_monotone_block_sum_partition_one {r : ℕ} (hr : 1 ≤ r) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ p : ℕ → ℕ, ∃ idx : ℕ → ℕ,
        StrictMonoOn idx (Finset.Iic (r + 1)) ∧ 1 ≤ idx 0 ∧ idx (r + 1) ≤ K ∧
        ((∀ l ∈ Finset.Icc 1 r,
            ∑ j ∈ Finset.Ico (idx (l - 1)) (idx l), p j ≤
              ∑ j ∈ Finset.Ico (idx l) (idx (l + 1)), p j) ∨
          (∀ l ∈ Finset.Icc 1 r,
            ∑ j ∈ Finset.Ico (idx l) (idx (l + 1)), p j ≤
              ∑ j ∈ Finset.Ico (idx (l - 1)) (idx l), p j)) := by
  obtain ⟨K, hK⟩ := Finset.exists_isHypergraphRamsey₂ 3 (r + 2) (r + 2)
  have hKr : r + 2 ≤ K := by
    have h1 := Finset.hypergraphRamsey₂_mono (r := 3) (t := r + 2) (t' := r + 2)
      (Nat.add_le_add_right hr 2) le_rfl
    rw [Finset.hypergraphRamsey₂_self_left] at h1
    exact h1.trans (Finset.hypergraphRamsey₂_le_iff.mpr hK)
  refine ⟨K, by omega, fun p ↦ ?_⟩
  let q : ℕ → ℕ := fun j ↦ p (j + 1)
  let c : {e : Finset (Fin K) // e.card = 3} → Fin 2 := fun e ↦
    let a := (e.1.orderEmbOfFin e.2 0).val
    let b := (e.1.orderEmbOfFin e.2 1).val
    let d := (e.1.orderEmbOfFin e.2 2).val
    if ∑ j ∈ Finset.Ico a b, q j ≤ ∑ j ∈ Finset.Ico b d, q j then 0 else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp hK c with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · obtain ⟨idx, emb, rfl, hmono, hidx0, hidx_top, hidx_eq⟩ := exists_shifted_idx_of_card hScard
    refine ⟨idx, hmono, hidx0, hidx_top, Or.inl fun l hl ↦ ?_⟩
    obtain ⟨hl1, hlr⟩ := Finset.mem_Icc.mp hl
    let x₀ : Fin K := S.orderEmbOfFin hScard ⟨l - 1, by omega⟩
    let x₁ : Fin K := S.orderEmbOfFin hScard ⟨l, by omega⟩
    let x₂ : Fin K := S.orderEmbOfFin hScard ⟨l + 1, by omega⟩
    have hx01 : x₀ < x₁ := (S.orderEmbOfFin hScard).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hx12 : x₁ < x₂ := (S.orderEmbOfFin hScard).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have he : ({x₀, x₁, x₂} : Finset (Fin K)).card = 3 := card_triple_of_lt hx01 hx12
    have hsub : ({x₀, x₁, x₂} : Finset (Fin K)) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S hScard _
    have hcol : c ⟨{x₀, x₁, x₂}, he⟩ = 0 := Finset.isUniformMono_iff.mp hSmono _ he hsub
    obtain ⟨he0, he1, he2⟩ := orderEmbOfFin_triple hx01 hx12 he
    dsimp only [c] at hcol
    rw [he0, he1, he2] at hcol
    have hle : ∑ j ∈ Finset.Ico x₀.val x₁.val, q j ≤ ∑ j ∈ Finset.Ico x₁.val x₂.val, q j := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hcol
      exact absurd hcol (by decide)
    simpa only [q, Finset.sum_Ico_add' p, hidx_eq (l - 1) (by omega), hidx_eq l (by omega),
      hidx_eq (l + 1) (by omega)] using hle
  · obtain ⟨idx, emb, rfl, hmono, hidx0, hidx_top, hidx_eq⟩ := exists_shifted_idx_of_card hTcard
    refine ⟨idx, hmono, hidx0, hidx_top, Or.inr fun l hl ↦ ?_⟩
    obtain ⟨hl1, hlr⟩ := Finset.mem_Icc.mp hl
    let x₀ : Fin K := T.orderEmbOfFin hTcard ⟨l - 1, by omega⟩
    let x₁ : Fin K := T.orderEmbOfFin hTcard ⟨l, by omega⟩
    let x₂ : Fin K := T.orderEmbOfFin hTcard ⟨l + 1, by omega⟩
    have hx01 : x₀ < x₁ := (T.orderEmbOfFin hTcard).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hx12 : x₁ < x₂ := (T.orderEmbOfFin hTcard).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have he : ({x₀, x₁, x₂} : Finset (Fin K)).card = 3 := card_triple_of_lt hx01 hx12
    have hsub : ({x₀, x₁, x₂} : Finset (Fin K)) ⊆ T := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem T hTcard _
    have hcol : c ⟨{x₀, x₁, x₂}, he⟩ = 1 := Finset.isUniformMono_iff.mp hTmono _ he hsub
    obtain ⟨he0, he1, he2⟩ := orderEmbOfFin_triple hx01 hx12 he
    dsimp only [c] at hcol
    rw [he0, he1, he2] at hcol
    have hle : ∑ j ∈ Finset.Ico x₁.val x₂.val, q j ≤ ∑ j ∈ Finset.Ico x₀.val x₁.val, q j := by
      by_contra hnot
      have hlt : ∑ j ∈ Finset.Ico x₀.val x₁.val, q j ≤ ∑ j ∈ Finset.Ico x₁.val x₂.val, q j :=
        le_of_lt (not_le.mp hnot)
      simp only [hlt, ↓reduceIte] at hcol
      exact absurd hcol (by decide)
    simpa only [q, Finset.sum_Ico_add' p, hidx_eq (l - 1) (by omega), hidx_eq l (by omega),
      hidx_eq (l + 1) (by omega)] using hle

/-- For every multiplier `M ≥ 2` and length `r ≥ 1`, there exists `K ≥ 1` such that every sequence
`p : ℕ → ℕ` admits a strictly increasing partition `1 ≤ idx 0 < idx 1 < ... < idx (r + 1) ≤ K`
whose consecutive block sums either grow geometrically by at least `M` or decay geometrically by at
least `M`. -/
theorem exists_geom_block_sum_partition {M r : ℕ} (hM : 2 ≤ M) (hr : 1 ≤ r) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ p : ℕ → ℕ, ∃ idx : ℕ → ℕ,
        StrictMonoOn idx (Finset.Iic (r + 1)) ∧ 1 ≤ idx 0 ∧ idx (r + 1) ≤ K ∧
        ((∀ l ∈ Finset.Icc 1 r,
            M * (∑ j ∈ Finset.Ico (idx (l - 1)) (idx l), p j) ≤
              ∑ j ∈ Finset.Ico (idx l) (idx (l + 1)), p j) ∨
          (∀ l ∈ Finset.Icc 1 r,
            M * (∑ j ∈ Finset.Ico (idx l) (idx (l + 1)), p j) ≤
              ∑ j ∈ Finset.Ico (idx (l - 1)) (idx l), p j)) := by
  let R : ℕ := M ^ (r + 1) + 1
  have hMr : M ≤ M ^ r := Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hr) M
  have hMr1 : M ^ r ≤ M ^ (r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
  obtain ⟨K, hK1, hK⟩ := exists_monotone_block_sum_partition_one (r := R) (by omega)
  refine ⟨K, hK1, fun p ↦ ?_⟩
  obtain ⟨i, hi_mono, hi0, hiR, hbranch⟩ := hK p
  let B : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.Ico (i m) (i (m + 1)), p j
  have hMpos : 0 < M := by omega
  rcases hbranch with hinc | hdec
  · have hBinc : ∀ m ∈ Finset.Icc 1 R, B (m - 1) ≤ B m := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      simpa only [B, show m - 1 + 1 = m by omega] using hinc m hm
    let c : ℕ → ℕ := fun l ↦ ∑ t ∈ Finset.range l, M ^ t
    have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun l ↦ by
      dsimp only [c]
      rw [Finset.sum_range_succ]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos hMpos)
    have hc_top : c (r + 1) ≤ R := (sum_pow_le_pow hM (r + 1)).trans (Nat.le_succ _)
    have hc_le_R1 : ∀ l ≤ r + 1, c l ≤ R + 1 := fun l hl ↦
      (hc_strict.monotone hl).trans (hc_top.trans (Nat.le_succ R))
    refine ⟨fun l ↦ i (c l), ?_, ?_, ?_, Or.inl fun l hl ↦ ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
      exact hi_mono (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hc_le_R1 x hx)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hc_le_R1 y hy))) (hc_strict hxy)
    · simpa [c] using hi0
    · exact (hi_mono.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hc_le_R1 (r + 1) le_rfl)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl))
        (hc_top.trans (Nat.le_succ R))).trans hiR
    · obtain ⟨hl1, hlr⟩ := Finset.mem_Icc.mp hl
      have hcl_succ : c l = c (l - 1) + M ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact Finset.sum_range_succ (fun t ↦ M ^ t) (l - 1)
      have hcl1_succ : c (l + 1) = c l + M ^ l := Finset.sum_range_succ (fun t ↦ M ^ t) l
      have hcl1_R : c (l + 1) ≤ R := (hc_strict.monotone (Nat.succ_le_succ hlr)).trans hc_top
      have hsum_left : ∑ j ∈ Finset.Ico (i (c (l - 1))) (i (c l)), p j =
          ∑ m ∈ Finset.Ico (c (l - 1)) (c l), B m :=
        sum_Ico_map_eq_sum_Ico hi_mono (hc_strict.monotone (by omega)) (hc_le_R1 l (by omega))
      have hsum_right : ∑ j ∈ Finset.Ico (i (c l)) (i (c (l + 1))), p j =
          ∑ m ∈ Finset.Ico (c l) (c (l + 1)), B m :=
        sum_Ico_map_eq_sum_Ico hi_mono (hc_strict.monotone (Nat.le_succ l))
          (hc_le_R1 (l + 1) (Nat.succ_le_succ hlr))
      have hleft_le : ∑ m ∈ Finset.Ico (c (l - 1)) (c l), B m ≤ M ^ (l - 1) * B (c l) := by
        calc ∑ m ∈ Finset.Ico (c (l - 1)) (c l), B m
            ≤ ∑ _m ∈ Finset.Ico (c (l - 1)) (c l), B (c l) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_lt : m < c l := (Finset.mem_Ico.mp hm).2
              exact monotone_of_step_Icc hBinc hm_lt.le
                ((hc_strict.monotone (Nat.le_succ l)).trans hcl1_R)
          _ = M ^ (l - 1) * B (c l) := by simp [hcl_succ]
      have hright_ge : M ^ l * B (c l) ≤ ∑ m ∈ Finset.Ico (c l) (c (l + 1)), B m := by
        calc M ^ l * B (c l)
            = ∑ _m ∈ Finset.Ico (c l) (c (l + 1)), B (c l) := by simp [hcl1_succ]
          _ ≤ ∑ m ∈ Finset.Ico (c l) (c (l + 1)), B m := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
              exact monotone_of_step_Icc hBinc hm1 (hm2.le.trans hcl1_R)
      rw [hsum_left, hsum_right]
      calc M * ∑ m ∈ Finset.Ico (c (l - 1)) (c l), B m
          ≤ M * (M ^ (l - 1) * B (c l)) := Nat.mul_le_mul_left M hleft_le
        _ = (M * M ^ (l - 1)) * B (c l) := (mul_assoc M _ _).symm
        _ = M ^ l * B (c l) := by rw [← pow_succ', show l - 1 + 1 = l by omega]
        _ ≤ ∑ m ∈ Finset.Ico (c l) (c (l + 1)), B m := hright_ge
  · have hBdec : ∀ m ∈ Finset.Icc 1 R, B m ≤ B (m - 1) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      simpa only [B, show m - 1 + 1 = m by omega] using hdec m hm
    let d : ℕ → ℕ := fun l ↦ ∑ t ∈ Finset.range l, M ^ (r - t)
    have hd_strict : StrictMono d := strictMono_nat_of_lt_succ fun l ↦ by
      dsimp only [d]
      rw [Finset.sum_range_succ]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos hMpos)
    have hd_top : d (r + 1) ≤ R := by
      have hrefl : d (r + 1) = ∑ t ∈ Finset.range (r + 1), M ^ t := by
        simpa [d] using Finset.sum_range_reflect (fun t ↦ M ^ t) (r + 1)
      rw [hrefl]
      exact (sum_pow_le_pow hM (r + 1)).trans (Nat.le_succ _)
    have hd_le_R1 : ∀ l ≤ r + 1, d l ≤ R + 1 := fun l hl ↦
      (hd_strict.monotone hl).trans (hd_top.trans (Nat.le_succ R))
    refine ⟨fun l ↦ i (d l), ?_, ?_, ?_, Or.inr fun l hl ↦ ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
      exact hi_mono (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hd_le_R1 x hx)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hd_le_R1 y hy))) (hd_strict hxy)
    · simpa [d] using hi0
    · exact (hi_mono.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hd_le_R1 (r + 1) le_rfl)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl))
        (hd_top.trans (Nat.le_succ R))).trans hiR
    · obtain ⟨hl1, hlr⟩ := Finset.mem_Icc.mp hl
      have hdl_succ : d l = d (l - 1) + M ^ (r - (l - 1)) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact Finset.sum_range_succ (fun t ↦ M ^ (r - t)) (l - 1)
      have hdl1_succ : d (l + 1) = d l + M ^ (r - l) :=
        Finset.sum_range_succ (fun t ↦ M ^ (r - t)) l
      have hdl1_R : d (l + 1) ≤ R := (hd_strict.monotone (Nat.succ_le_succ hlr)).trans hd_top
      have hsum_left : ∑ j ∈ Finset.Ico (i (d (l - 1))) (i (d l)), p j =
          ∑ m ∈ Finset.Ico (d (l - 1)) (d l), B m :=
        sum_Ico_map_eq_sum_Ico hi_mono (hd_strict.monotone (by omega)) (hd_le_R1 l (by omega))
      have hsum_right : ∑ j ∈ Finset.Ico (i (d l)) (i (d (l + 1))), p j =
          ∑ m ∈ Finset.Ico (d l) (d (l + 1)), B m :=
        sum_Ico_map_eq_sum_Ico hi_mono (hd_strict.monotone (Nat.le_succ l))
          (hd_le_R1 (l + 1) (Nat.succ_le_succ hlr))
      have hright_le : ∑ m ∈ Finset.Ico (d l) (d (l + 1)), B m ≤ M ^ (r - l) * B (d l) := by
        calc ∑ m ∈ Finset.Ico (d l) (d (l + 1)), B m
            ≤ ∑ _m ∈ Finset.Ico (d l) (d (l + 1)), B (d l) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
              exact antitone_of_step_Icc hBdec hm1 (hm2.le.trans hdl1_R)
          _ = M ^ (r - l) * B (d l) := by simp [hdl1_succ]
      have hleft_ge : M ^ (r - (l - 1)) * B (d l) ≤ ∑ m ∈ Finset.Ico (d (l - 1)) (d l), B m := by
        calc M ^ (r - (l - 1)) * B (d l)
            = ∑ _m ∈ Finset.Ico (d (l - 1)) (d l), B (d l) := by simp [hdl_succ]
          _ ≤ ∑ m ∈ Finset.Ico (d (l - 1)) (d l), B m := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_lt : m < d l := (Finset.mem_Ico.mp hm).2
              exact antitone_of_step_Icc hBdec hm_lt.le
                ((hd_strict.monotone (Nat.le_succ l)).trans hdl1_R)
      rw [hsum_left, hsum_right]
      calc M * ∑ m ∈ Finset.Ico (d l) (d (l + 1)), B m
          ≤ M * (M ^ (r - l) * B (d l)) := Nat.mul_le_mul_left M hright_le
        _ = (M * M ^ (r - l)) * B (d l) := (mul_assoc M _ _).symm
        _ = M ^ (r - (l - 1)) * B (d l) := by
            rw [← pow_succ', show r - l + 1 = r - (l - 1) by omega]
        _ ≤ ∑ m ∈ Finset.Ico (d (l - 1)) (d l), B m := hleft_ge

/-! ### Geometric gap subsets of finite sets -/

/-- For every multiplier `M ≥ 2` and length `r ≥ 1`, there exists `K ≥ 1` such that every finite
subset `A : Finset ℕ` with `A.card = K` contains a strictly increasing sequence `a_0 < ... < a_r`
whose consecutive gaps either satisfy `M * (a i - a (i - 1)) ≤ a (i + 1) - a i` for all
`i ∈ [1, r - 1]` or satisfy `M * (a (i + 1) - a i) ≤ a i - a (i - 1)` for all `i ∈ [1, r - 1]`. -/
theorem exists_geom_gaps_subset {M r : ℕ} (hM : 2 ≤ M) (hr : 1 ≤ r) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ A : Finset ℕ, A.card = K →
        ∃ a : ℕ → ℕ, StrictMonoOn a (Finset.Iic r) ∧ (∀ i ∈ Finset.Iic r, a i ∈ A) ∧
          ((∀ i ∈ Finset.Icc 1 (r - 1), M * (a i - a (i - 1)) ≤ a (i + 1) - a i) ∨
            (∀ i ∈ Finset.Icc 1 (r - 1), M * (a (i + 1) - a i) ≤ a i - a (i - 1))) := by
  obtain ⟨K, hK1, hK⟩ := exists_geom_block_sum_partition hM hr
  refine ⟨K, hK1, fun A hAcard ↦ ?_⟩
  let emb := A.orderEmbOfFin hAcard
  let b : ℕ → ℕ := fun m ↦ if hm : 1 ≤ m ∧ m ≤ K then emb ⟨m - 1, by omega⟩ else 0
  have hb_eq : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K), b m = emb ⟨m - 1, by omega⟩ :=
    fun m hm1 hmK ↦ by simp [b, hm1, hmK]
  have hb_step : ∀ j, 1 ≤ j → j < K → b j ≤ b (j + 1) := by
    intro j hj1 hjK
    rw [hb_eq j hj1 hjK.le, hb_eq (j + 1) (by omega) (by omega)]
    exact emb.monotone (Fin.mk_le_mk.mpr (by omega))
  let p : ℕ → ℕ := fun j ↦ b (j + 1) - b j
  obtain ⟨idx, hidx_mono, hidx0, hidx_top, hbranch⟩ := hK p
  have hidx_bounds : ∀ l ≤ r + 1, 1 ≤ idx l ∧ idx l ≤ K := fun l hl ↦
    ⟨hidx0.trans (hidx_mono.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.zero_le _)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hl)) (Nat.zero_le l)),
      (hidx_mono.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hl))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl)) hl).trans hidx_top⟩
  let a : ℕ → ℕ := fun l ↦ b (idx l)
  have ha_mono : StrictMonoOn a (Finset.Iic r) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
    have hxb := hidx_bounds x (hx.trans (Nat.le_succ r))
    have hyb := hidx_bounds y (hy.trans (Nat.le_succ r))
    have hlt : idx x < idx y := hidx_mono
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hx.trans (Nat.le_succ r))))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hy.trans (Nat.le_succ r)))) hxy
    dsimp only [a]
    rw [hb_eq (idx x) hxb.1 hxb.2, hb_eq (idx y) hyb.1 hyb.2]
    exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have ha_mem : ∀ l ∈ Finset.Iic r, a l ∈ A := by
    intro l hl
    have hlb := hidx_bounds l ((Finset.mem_Iic.mp hl).trans (Nat.le_succ r))
    dsimp only [a]
    rw [hb_eq (idx l) hlb.1 hlb.2]
    exact Finset.orderEmbOfFin_mem A hAcard _
  have htel : ∀ u v, u ≤ v → v ≤ r + 1 →
      ∑ j ∈ Finset.Ico (idx u) (idx v), p j = a v - a u := by
    intro u v huv hv
    have hub := hidx_bounds u (huv.trans hv)
    have hvb := hidx_bounds v hv
    have hiuv : idx u ≤ idx v := hidx_mono.monotoneOn
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (huv.trans hv)))
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv)) huv
    exact sum_Ico_sub_of_step hb_step hub.1 hiuv hvb.2
  refine ⟨a, ha_mono, ha_mem, ?_⟩
  rcases hbranch with hinc | hdec
  · refine Or.inl fun i hi ↦ ?_
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
    have hir' : i ≤ r := hir.trans (Nat.sub_le r 1)
    have h := hinc i (Finset.mem_Icc.mpr ⟨hi1, hir'⟩)
    rwa [htel (i - 1) i (by omega) (by omega), htel i (i + 1) (by omega) (by omega)] at h
  · refine Or.inr fun i hi ↦ ?_
    obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
    have hir' : i ≤ r := hir.trans (Nat.sub_le r 1)
    have h := hdec i (Finset.mem_Icc.mpr ⟨hi1, hir'⟩)
    rwa [htel (i - 1) i (by omega) (by omega), htel i (i + 1) (by omega) (by omega)] at h

/-- Extension of `Papers.arxiv_2606_07310.exists_geom_gaps_subset` to arbitrary finite subsets
`A : Finset ℕ` of cardinality `K ≤ A.card`. -/
theorem exists_geom_gaps_subset_of_le {M r : ℕ} (hM : 2 ≤ M) (hr : 1 ≤ r) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ A : Finset ℕ, K ≤ A.card →
        ∃ a : ℕ → ℕ, StrictMonoOn a (Finset.Iic r) ∧ (∀ i ∈ Finset.Iic r, a i ∈ A) ∧
          ((∀ i ∈ Finset.Icc 1 (r - 1), M * (a i - a (i - 1)) ≤ a (i + 1) - a i) ∨
            (∀ i ∈ Finset.Icc 1 (r - 1), M * (a (i + 1) - a i) ≤ a i - a (i - 1))) := by
  obtain ⟨K, hK1, hK⟩ := exists_geom_gaps_subset hM hr
  refine ⟨K, hK1, fun A hAcard ↦ ?_⟩
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hAcard
  obtain ⟨a, ha_mono, ha_mem, hbranch⟩ := hK A' hA'card
  exact ⟨a, ha_mono, fun i hi ↦ hA'sub (ha_mem i hi), hbranch⟩

/-- Strengthened geometric gap extraction: for every `M ≥ 2` and `r ≥ 1`, there exists `K ≥ 1`
such that every `A : Finset ℕ` with `K ≤ A.card` contains `b_0 < ... < b_r` in `A` whose gaps
either grow geometrically by `M` with initial gap `M ≤ b 1 - b 0` or decay geometrically by `M`
with final gap `M ≤ b r - b (r - 1)`. -/
theorem exists_geom_gaps_subset_with_edge_gap {M r : ℕ} (hM : 2 ≤ M) (hr : 1 ≤ r) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ A : Finset ℕ, K ≤ A.card →
        ∃ b : ℕ → ℕ, StrictMonoOn b (Finset.Iic r) ∧ (∀ i ∈ Finset.Iic r, b i ∈ A) ∧
          (((∀ i ∈ Finset.Icc 1 (r - 1), M * (b i - b (i - 1)) ≤ b (i + 1) - b i) ∧
              M ≤ b 1 - b 0) ∨
            ((∀ i ∈ Finset.Icc 1 (r - 1), M * (b (i + 1) - b i) ≤ b i - b (i - 1)) ∧
              M ≤ b r - b (r - 1))) := by
  obtain ⟨K, hK1, hK⟩ := exists_geom_gaps_subset_of_le hM (Nat.le_add_left 1 r)
  refine ⟨K, hK1, fun A hAcard ↦ ?_⟩
  obtain ⟨a, ha_mono, ha_mem, hbranch⟩ := hK A hAcard
  have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
  rcases hbranch with hinc | hdec
  · rw [hsub] at hinc
    refine ⟨fun i ↦ a (i + 1), ?_, ?_, Or.inl ⟨fun i hi ↦ ?_, ?_⟩⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
      exact ha_mono (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.succ_le_succ hx)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.succ_le_succ hy))) (Nat.succ_lt_succ hxy)
    · exact fun i hi ↦ ha_mem (i + 1) (Finset.mem_Iic.mpr (Nat.succ_le_succ (Finset.mem_Iic.mp hi)))
    · obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
      have h := hinc (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa only [Nat.add_sub_cancel, show i + 1 - 1 = i by omega,
        show i - 1 + 1 = i by omega] using h
    · have ha01 : a 0 < a 1 := ha_mono
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.zero_le _)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega))) zero_lt_one
      have h1 := hinc 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
      have hMle : M ≤ M * (a 1 - a 0) := Nat.le_mul_of_pos_right M (by omega)
      exact hMle.trans (by simpa using h1)
  · rw [hsub] at hdec
    refine ⟨a, ?_, ?_, Or.inr ⟨fun i hi ↦ ?_, ?_⟩⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Iic] at hx hy
      exact ha_mono (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hx.trans (Nat.le_succ r))))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (hy.trans (Nat.le_succ r)))) hxy
    · exact fun i hi ↦ ha_mem i (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans (Nat.le_succ r)))
    · obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
      exact hdec i (Finset.mem_Icc.mpr ⟨hi1, hir.trans (Nat.sub_le r 1)⟩)
    · have har : a r < a (r + 1) := ha_mono
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.le_succ r)))
        (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl)) (Nat.lt_succ_self r)
      have hr_step := hdec r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)
      have hMle : M ≤ M * (a (r + 1) - a r) := Nat.le_mul_of_pos_right M (by omega)
      exact hMle.trans hr_step

end Papers.arxiv_2606_07310
