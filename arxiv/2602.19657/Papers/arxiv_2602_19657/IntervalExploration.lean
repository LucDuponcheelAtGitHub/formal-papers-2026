module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19657.Divisions
public import Papers.arxiv_2602_19657.IntervalGraphs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Graph Divisions and Temporal Exploration

This module proves the sharp repaired strict `(4 ⌈n^(2/3)⌉, 2 χ_k)`-division theorem for finite
interval graphs (repairing `main.tex:476-482`, whose literal `(4 n^(2/3), χ_k)` claim is refuted in
`Papers.arxiv_2602_19657.IntervalGraphs`), the existence of the maximal-clique prefix threshold
`k`, and the exact literal $O(n^{4/3} \chi_k^4 \Delta^{3/2} \log^{5/2} n)$ single-agent
exploration bound (`main.tex:484-486`).

## Main results

* `Papers.arxiv_2602_19657.exists_interval_clique_threshold`: for any finite graph on `n ≥ 2`
  vertices with antitone maximal clique sizes satisfying `χ_1 < n^(2/3)`, there exists a largest
  threshold `k` (`1 ≤ k < p`) with `∑_{i < k} χ_i ≤ n^(2/3) < ∑_{i ≤ k} χ_i`.
* `Papers.arxiv_2602_19657.exists_strictDivision_intervalGraph`: sharp repaired division lemma —
  every finite interval graph on `n ≥ 2` vertices whose maximal cliques satisfy `χ_1 < n^(2/3)`
  and `∑_{i < k} χ_i ≤ n^(2/3)` admits a strict `(4 ⌈n^(2/3)⌉, 2 χ_k)`-division (constant `8`).
* `Papers.arxiv_2602_19657.intervalGraph_exploration`: Corollary (`main.tex:484-486`) — every
  always-connected temporal interval graph on `n ≥ 2` vertices (`T ≥ 1`) can be explored by a
  single agent in $O(n^{4/3} \chi_k^4 \Delta^{3/2} \log^{5/2} n)$ snapshots.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section IntervalDivision

variable {V : Type u}

/-- Union of clique-path bags over a half-open index interval `[lo, hi)`. -/
private def bagUnion [DecidableEq V] {p : ℕ} (bag : Fin p → Finset V) (lo hi : ℕ) : Finset V :=
  (Finset.univ.filter fun i : Fin p ↦ lo ≤ i.val ∧ i.val < hi).biUnion bag

private lemma mem_bagUnion_iff [DecidableEq V] {p : ℕ} {bag : Fin p → Finset V} {lo hi : ℕ}
    {v : V} :
    v ∈ bagUnion bag lo hi ↔ ∃ i : Fin p, lo ≤ i.val ∧ i.val < hi ∧ v ∈ bag i := by
  simp [bagUnion, and_assoc]

private lemma bagUnion_mono [DecidableEq V] {p : ℕ} (bag : Fin p → Finset V)
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    bagUnion bag lo₁ hi₁ ⊆ bagUnion bag lo₂ hi₂ := by
  intro v hv
  obtain ⟨i, h1, h2, hvi⟩ := mem_bagUnion_iff.mp hv
  exact mem_bagUnion_iff.mpr ⟨i, le_trans hlo h1, lt_of_lt_of_le h2 hhi, hvi⟩

private lemma bagUnion_split [DecidableEq V] {p : ℕ} (bag : Fin p → Finset V)
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    bagUnion bag lo hi = bagUnion bag lo mid ∪ bagUnion bag mid hi := by
  ext v
  simp only [Finset.mem_union, mem_bagUnion_iff]
  constructor
  · rintro ⟨i, hlo, hhi, hvi⟩
    by_cases him : i.val < mid
    · exact Or.inl ⟨i, hlo, him, hvi⟩
    · exact Or.inr ⟨i, by omega, hhi, hvi⟩
  · rintro (⟨i, hlo, him, hvi⟩ | ⟨i, hmi, hhi, hvi⟩)
    · exact ⟨i, hlo, lt_of_lt_of_le him h2, hvi⟩
    · exact ⟨i, le_trans h1 hmi, hhi, hvi⟩

/-- State produced by greedy left-to-right cutting of a clique path `bag : Fin p → Finset V`
starting from index `pos` with left-boundary separator `prevCut` (`∅` when `pos = 0`, or
`bag ⟨pos - 1, _⟩` when `pos > 0`). -/
private structure IntervalCutState [DecidableEq V] {p : ℕ} (bag : Fin p → Finset V)
    (pos : ℕ) (prevCut : Finset V) (s χ : ℕ) where
  cuts : List (Fin p)
  regs : List (Finset V)
  cuts_range : ∀ c ∈ cuts, pos ≤ c.val
  cuts_card : ∀ c ∈ cuts, (bag c).card ≤ χ
  regs_sub : ∀ R ∈ regs, R ⊆ bagUnion bag pos p \ prevCut
  regs_disj_S : ∀ R ∈ regs, ∀ c ∈ cuts, Disjoint R (bag c)
  regs_pairwise : regs.Pairwise Disjoint
  regs_card : ∀ R ∈ regs, R.card ≤ 4 * s
  regs_bdry : ∀ R ∈ regs, ∃ c₁ c₂ : Finset V,
    (c₁ = ∅ ∨ c₁ = prevCut ∨ ∃ c ∈ cuts, c₁ = bag c) ∧
    (c₂ = ∅ ∨ c₂ = prevCut ∨ ∃ c ∈ cuts, c₂ = bag c) ∧
    ∀ u ∈ R, ∀ w : V, w ∉ R →
      (∃ i : Fin p, u ∈ bag i ∧ w ∈ bag i) → w ∈ c₁ ∪ c₂
  cover : ∀ v ∈ bagUnion bag pos p \ prevCut,
    (∃ c ∈ cuts, v ∈ bag c) ∨ ∃ R ∈ regs, v ∈ R
  regs_len : regs.length ≤ cuts.length + 1
  cuts_budget : cuts.length * s ≤ (bagUnion bag pos p \ prevCut).card

/-- Greedy left-to-right cutting on a clique path `bag : Fin p → Finset V`. -/
private noncomputable def buildIntervalCuts [DecidableEq V] {p : ℕ}
    (bag : Fin p → Finset V)
    (hri : ∀ {v : V} {i j k : Fin p}, i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j)
    (s χ : ℕ) (hs : 1 ≤ s)
    (hmax_bag : ∀ i : Fin p, (bag i).card ≤ s)
    (hbig_sum : ∀ I : Finset (Fin p), (∀ i ∈ I, χ < (bag i).card) → (I.biUnion bag).card ≤ s) :
    ∀ (d pos : ℕ), p - pos = d → ∀ (prevCut : Finset V),
      (pos = 0 ∧ prevCut = ∅ ∨
        ∃ (hpos : 0 < pos) (hposp : pos ≤ p), prevCut = bag ⟨pos - 1, by omega⟩) →
      IntervalCutState bag pos prevCut s χ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro pos hd prevCut hprev
    classical
    let U : Finset V := bagUnion bag pos p \ prevCut
    have hcross_bag : ∀ (m : Fin p) (v : V),
        v ∈ bagUnion bag 0 m.val → v ∈ bagUnion bag m.val p → v ∈ bag m := by
      intro m v h1 h2
      obtain ⟨i, _, him, hvi⟩ := mem_bagUnion_iff.mp h1
      obtain ⟨j, hmj, _, hvj⟩ := mem_bagUnion_iff.mp h2
      exact hri (le_of_lt him) hmj hvi hvj
    have hcross_prev : ∀ (v : V), v ∈ bagUnion bag 0 pos → v ∈ bagUnion bag pos p →
        v ∈ prevCut := by
      intro v h1 h2
      rcases hprev with ⟨rfl, rfl⟩ | ⟨hpos, hposp, rfl⟩
      · obtain ⟨i, _, hi0, _⟩ := mem_bagUnion_iff.mp h1
        omega
      · obtain ⟨i, _, hipos, hvi⟩ := mem_bagUnion_iff.mp h1
        obtain ⟨j, hposj, _, hvj⟩ := mem_bagUnion_iff.mp h2
        exact hri (show i ≤ ⟨pos - 1, by omega⟩ by change i.val ≤ pos - 1; omega)
          (show ⟨pos - 1, by omega⟩ ≤ j by change pos - 1 ≤ j.val; omega) hvi hvj
    by_cases hU_small : U.card ≤ 4 * s
    · refine
        { cuts := [], regs := [U]
          cuts_range := by simp
          cuts_card := by simp
          regs_sub := by simp [U]
          regs_disj_S := by simp
          regs_pairwise := List.pairwise_singleton _ _
          regs_card := by simp [hU_small]
          regs_bdry := fun R hR ↦ by
            have hRU : R = U := List.mem_singleton.mp hR
            subst hRU
            refine ⟨prevCut, ∅, Or.inr (Or.inl rfl), Or.inl rfl, fun u hu w hw ⟨t, hut, hwt⟩ ↦ ?_⟩
            rw [Finset.union_empty]
            by_cases htp : pos ≤ t.val
            · have hw_in : w ∈ bagUnion bag pos p :=
                mem_bagUnion_iff.mpr ⟨t, htp, t.isLt, hwt⟩
              by_contra hw_not
              exact hw (Finset.mem_sdiff.mpr ⟨hw_in, hw_not⟩)
            · have hw_left : w ∈ bagUnion bag 0 pos :=
                mem_bagUnion_iff.mpr ⟨t, Nat.zero_le _, by omega, hwt⟩
              have hu_right : u ∈ bagUnion bag pos p := (Finset.mem_sdiff.mp hu).1
              have hu_left : u ∈ bagUnion bag 0 pos :=
                mem_bagUnion_iff.mpr ⟨t, Nat.zero_le _, by omega, hut⟩
              exfalso
              exact (Finset.mem_sdiff.mp hu).2 (hcross_prev u hu_left hu_right)
          cover := fun v hv ↦ Or.inr ⟨U, List.mem_singleton_self U, hv⟩
          regs_len := by simp
          cuts_budget := by simp }
    · have hU_gt : 4 * s < U.card := by omega
      have hpos_lt_p : pos < p := by
        by_contra hge
        have hU0 : U = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨i, h1, h2, _⟩ := mem_bagUnion_iff.mp (Finset.mem_sdiff.mp hv).1
          omega
        rw [hU0, Finset.card_empty] at hU_gt
        omega
      have hex_j1 : ∃ k : ℕ, pos ≤ k ∧ k < p ∧ s ≤ (bagUnion bag pos (k + 1) \ prevCut).card := by
        refine ⟨p - 1, by omega, by omega, ?_⟩
        have heq : p - 1 + 1 = p := by omega
        dsimp only [U] at hU_gt
        rw [heq]; omega
      set j₁ := Nat.find hex_j1 with hj1_def
      obtain ⟨hj1_ge, hj1_lt, hj1_card⟩ : pos ≤ j₁ ∧ j₁ < p ∧
          s ≤ (bagUnion bag pos (j₁ + 1) \ prevCut).card := by
        simpa only [← hj1_def] using Nat.find_spec hex_j1
      have hj1_le_2s : (bagUnion bag pos (j₁ + 1) \ prevCut).card ≤ 2 * s := by
        have hstep_sub : bagUnion bag pos (j₁ + 1) \ prevCut ⊆
            (bagUnion bag pos j₁ \ prevCut) ∪ bag ⟨j₁, hj1_lt⟩ := by
          intro v hv
          rw [Finset.mem_sdiff, mem_bagUnion_iff] at hv
          obtain ⟨⟨i, h1, h2, hvi⟩, hnot⟩ := hv
          by_cases hij : i.val < j₁
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨mem_bagUnion_iff.mpr ⟨i, h1, hij, hvi⟩, hnot⟩)
          · have heq : i = ⟨j₁, hj1_lt⟩ := Fin.ext (by simp only; omega)
            exact Finset.mem_union_right _ (heq ▸ hvi)
        have hprev_lt : (bagUnion bag pos j₁ \ prevCut).card < s := by
          by_cases hjeq : j₁ = pos
          · have hemp : bagUnion bag pos j₁ = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
              obtain ⟨i, h1, h2, _⟩ := mem_bagUnion_iff.mp hv; omega
            rw [hemp, Finset.empty_sdiff, Finset.card_empty]; omega
          · by_contra hge
            have hlt : j₁ - 1 < j₁ := by omega
            have hspec : pos ≤ j₁ - 1 ∧ j₁ - 1 < p ∧
                s ≤ (bagUnion bag pos (j₁ - 1 + 1) \ prevCut).card := by
              refine ⟨by omega, by omega, ?_⟩
              have heq : j₁ - 1 + 1 = j₁ := by omega
              rw [heq]; omega
            exact Nat.find_min hex_j1 hlt hspec
        have h1 := Finset.card_le_card hstep_sub
        have h2 := Finset.card_union_le (bagUnion bag pos j₁ \ prevCut) (bag ⟨j₁, hj1_lt⟩)
        have h3 := hmax_bag ⟨j₁, hj1_lt⟩
        omega
      have htail_gt : s < (bagUnion bag (j₁ + 1) p).card := by
        have hsplit : U ⊆ (bagUnion bag pos (j₁ + 1) \ prevCut) ∪ bagUnion bag (j₁ + 1) p := by
          intro v hv
          rw [Finset.mem_sdiff] at hv
          rw [bagUnion_split bag (by omega : pos ≤ j₁ + 1) (by omega : j₁ + 1 ≤ p)] at hv
          rcases Finset.mem_union.mp hv.1 with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL, hv.2⟩)
          · exact Finset.mem_union_right _ hR
        have h1 := Finset.card_le_card hsplit
        have h2 := Finset.card_union_le (bagUnion bag pos (j₁ + 1) \ prevCut)
          (bagUnion bag (j₁ + 1) p)
        omega
      have hex_j2 : ∃ k : ℕ, j₁ + 1 ≤ k ∧ k < p ∧ s < (bagUnion bag (j₁ + 1) (k + 1)).card := by
        have hj1_succ_lt : j₁ + 1 < p := by
          by_contra hge
          have hemp : bagUnion bag (j₁ + 1) p = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            obtain ⟨i, h1, h2, _⟩ := mem_bagUnion_iff.mp hv; omega
          rw [hemp, Finset.card_empty] at htail_gt; omega
        refine ⟨p - 1, by omega, by omega, ?_⟩
        have heq : p - 1 + 1 = p := by omega
        rw [heq]; exact htail_gt
      set j₂ := Nat.find hex_j2 with hj2_def
      obtain ⟨hj2_ge, hj2_lt, hj2_card⟩ : j₁ + 1 ≤ j₂ ∧ j₂ < p ∧
          s < (bagUnion bag (j₁ + 1) (j₂ + 1)).card := by
        simpa only [← hj2_def] using Nat.find_spec hex_j2
      have hj2_le_2s : (bagUnion bag (j₁ + 1) (j₂ + 1)).card ≤ 2 * s := by
        have hstep_sub : bagUnion bag (j₁ + 1) (j₂ + 1) ⊆
            bagUnion bag (j₁ + 1) j₂ ∪ bag ⟨j₂, hj2_lt⟩ := by
          intro v hv
          obtain ⟨i, h1, h2, hvi⟩ := mem_bagUnion_iff.mp hv
          by_cases hij : i.val < j₂
          · exact Finset.mem_union_left _ (mem_bagUnion_iff.mpr ⟨i, h1, hij, hvi⟩)
          · have heq : i = ⟨j₂, hj2_lt⟩ := Fin.ext (by simp only; omega)
            exact Finset.mem_union_right _ (heq ▸ hvi)
        have hprev_le : (bagUnion bag (j₁ + 1) j₂).card ≤ s := by
          by_cases hjeq : j₂ = j₁ + 1
          · have hemp : bagUnion bag (j₁ + 1) j₂ = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
              obtain ⟨i, h1, h2, _⟩ := mem_bagUnion_iff.mp hv; omega
            rw [hemp, Finset.card_empty]; omega
          · by_contra hgt
            have hlt : j₂ - 1 < j₂ := by omega
            have hspec : j₁ + 1 ≤ j₂ - 1 ∧ j₂ - 1 < p ∧
                s < (bagUnion bag (j₁ + 1) (j₂ - 1 + 1)).card := by
              refine ⟨by omega, by omega, ?_⟩
              have heq : j₂ - 1 + 1 = j₂ := by omega
              rw [heq]; omega
            exact Nat.find_min hex_j2 hlt hspec
        have h1 := Finset.card_le_card hstep_sub
        have h2 := Finset.card_union_le (bagUnion bag (j₁ + 1) j₂) (bag ⟨j₂, hj2_lt⟩)
        have h3 := hmax_bag ⟨j₂, hj2_lt⟩
        omega
      have hex_m : ∃ m : Fin p, j₁ + 1 ≤ m.val ∧ m.val ≤ j₂ ∧ (bag m).card ≤ χ := by
        by_contra hall
        push Not at hall
        let I : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ j₁ + 1 ≤ i.val ∧ i.val < j₂ + 1
        have hI_big : ∀ i ∈ I, χ < (bag i).card := by
          intro i hi
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hall i hi.1 (by omega)
        have hle := hbig_sum I hI_big
        have hEq : I.biUnion bag = bagUnion bag (j₁ + 1) (j₂ + 1) := rfl
        rw [hEq] at hle
        omega
      let m := hex_m.choose
      obtain ⟨hm_ge, hm_le, hm_card⟩ := hex_m.choose_spec
      let st := ih (p - (m.val + 1)) (by omega) (m.val + 1) rfl (bag m)
        (Or.inr ⟨by omega, by omega, by congr 1⟩)
      let R₀ : Finset V := bagUnion bag pos m.val \ (prevCut ∪ bag m)
      have hdisj_tail : Disjoint (bagUnion bag pos m.val) (bagUnion bag (m.val + 1) p \ bag m) := by
        refine Finset.disjoint_left.mpr fun v hL hR ↦ ?_
        have hv_right : v ∈ bagUnion bag m.val p :=
          bagUnion_mono bag (by omega : m.val ≤ m.val + 1) le_rfl (Finset.mem_sdiff.mp hR).1
        have hv_left : v ∈ bagUnion bag 0 m.val :=
          bagUnion_mono bag (Nat.zero_le pos) le_rfl hL
        exact (Finset.mem_sdiff.mp hR).2 (hcross_bag m v hv_left hv_right)
      have hR0_card : R₀.card ≤ 4 * s := by
        have hsub : R₀ ⊆
            (bagUnion bag pos (j₁ + 1) \ prevCut) ∪ bagUnion bag (j₁ + 1) (j₂ + 1) := by
          intro v hv
          rw [Finset.mem_sdiff] at hv
          have hv1 : v ∈ bagUnion bag pos (j₂ + 1) :=
            bagUnion_mono bag le_rfl (by omega : m.val ≤ j₂ + 1) hv.1
          rw [bagUnion_split bag (by omega : pos ≤ j₁ + 1) (by omega : j₁ + 1 ≤ j₂ + 1)] at hv1
          rcases Finset.mem_union.mp hv1 with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨hL, fun hp ↦ hv.2 (Finset.mem_union_left _ hp)⟩)
          · exact Finset.mem_union_right _ hR
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (bagUnion bag pos (j₁ + 1) \ prevCut)
          (bagUnion bag (j₁ + 1) (j₂ + 1))
        omega
      have htail_sub_U : bagUnion bag (m.val + 1) p \ bag m ⊆ U := by
        intro v hv
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨bagUnion_mono bag (by omega : pos ≤ m.val + 1) le_rfl hv.1, fun hp ↦ ?_⟩
        rcases hprev with ⟨rfl, rfl⟩ | ⟨hpos, hposp, rfl⟩
        · exact Finset.notMem_empty v hp
        · have hv_left : v ∈ bagUnion bag 0 m.val :=
            mem_bagUnion_iff.mpr ⟨⟨pos - 1, by omega⟩, Nat.zero_le _, by simp only; omega, hp⟩
          have hv_right : v ∈ bagUnion bag m.val p :=
            bagUnion_mono bag (by omega : m.val ≤ m.val + 1) le_rfl hv.1
          exact hv.2 (hcross_bag m v hv_left hv_right)
      refine
        { cuts := m :: st.cuts
          regs := R₀ :: st.regs
          cuts_range := fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · omega
            · have := st.cuts_range c hc'; omega
          cuts_card := fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hm_card
            · exact st.cuts_card c hc'
          regs_sub := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · intro v hv
              rw [Finset.mem_sdiff] at hv ⊢
              exact ⟨bagUnion_mono bag le_rfl (by omega : m.val ≤ p) hv.1,
                fun hp ↦ hv.2 (Finset.mem_union_left _ hp)⟩
            · exact (st.regs_sub R hR').trans htail_sub_U
          regs_disj_S := fun R hR c hc ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · rcases List.mem_cons.mp hc with rfl | hc'
              · refine Finset.disjoint_left.mpr fun v hvR hvm ↦
                  (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvm)
              · refine Finset.disjoint_left.mpr fun v hvR hvc ↦ ?_
                have hcm := st.cuts_range c hc'
                have hv_left : v ∈ bagUnion bag 0 m.val :=
                  bagUnion_mono bag (Nat.zero_le pos) le_rfl (Finset.mem_sdiff.mp hvR).1
                have hv_right : v ∈ bagUnion bag m.val p :=
                  mem_bagUnion_iff.mpr ⟨c, by omega, c.isLt, hvc⟩
                exact (Finset.mem_sdiff.mp hvR).2
                  (Finset.mem_union_right _ (hcross_bag m v hv_left hv_right))
            · rcases List.mem_cons.mp hc with rfl | hc'
              · refine Finset.disjoint_left.mpr fun v hvR hvm ↦
                  (Finset.mem_sdiff.mp (st.regs_sub R hR' hvR)).2 hvm
              · exact st.regs_disj_S R hR' c hc'
          regs_pairwise := List.pairwise_cons.mpr ⟨fun R hR ↦
            hdisj_tail.mono Finset.sdiff_subset (st.regs_sub R hR), st.regs_pairwise⟩
          regs_card := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact hR0_card
            · exact st.regs_card R hR'
          regs_bdry := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · refine ⟨prevCut, bag m, Or.inr (Or.inl rfl),
                Or.inr (Or.inr ⟨m, List.mem_cons_self .., rfl⟩), fun u hu w hw ⟨t, hut, hwt⟩ ↦ ?_⟩
              by_cases h1 : t.val < pos
              · exfalso
                have hu_left : u ∈ bagUnion bag 0 pos :=
                  mem_bagUnion_iff.mpr ⟨t, Nat.zero_le _, h1, hut⟩
                have hu_right : u ∈ bagUnion bag pos p :=
                  bagUnion_mono bag le_rfl (by omega : m.val ≤ p) (Finset.mem_sdiff.mp hu).1
                exact (Finset.mem_sdiff.mp hu).2
                  (Finset.mem_union_left _ (hcross_prev u hu_left hu_right))
              · by_cases h2 : t.val < m.val
                · have hw_in : w ∈ bagUnion bag pos m.val :=
                    mem_bagUnion_iff.mpr ⟨t, by omega, h2, hwt⟩
                  by_contra hw_not
                  exact hw (Finset.mem_sdiff.mpr ⟨hw_in, hw_not⟩)
                · exfalso
                  have hu_left : u ∈ bagUnion bag 0 m.val :=
                    bagUnion_mono bag (Nat.zero_le pos) le_rfl (Finset.mem_sdiff.mp hu).1
                  have hu_right : u ∈ bagUnion bag m.val p :=
                    mem_bagUnion_iff.mpr ⟨t, by omega, t.isLt, hut⟩
                  exact (Finset.mem_sdiff.mp hu).2
                    (Finset.mem_union_right _ (hcross_bag m u hu_left hu_right))
            · obtain ⟨c₁, c₂, hc1, hc2, hbd⟩ := st.regs_bdry R hR'
              refine ⟨c₁, c₂, ?_, ?_, hbd⟩
              · rcases hc1 with rfl | rfl | ⟨c, hc, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨m, List.mem_cons_self .., rfl⟩)
                · exact Or.inr (Or.inr ⟨c, List.mem_cons_of_mem m hc, rfl⟩)
              · rcases hc2 with rfl | rfl | ⟨c, hc, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨m, List.mem_cons_self .., rfl⟩)
                · exact Or.inr (Or.inr ⟨c, List.mem_cons_of_mem m hc, rfl⟩)
          cover := fun v hv ↦ by
            by_cases hvm : v ∈ bag m
            · exact Or.inl ⟨m, List.mem_cons_self .., hvm⟩
            · have hv_u := Finset.mem_sdiff.mp hv
              rw [bagUnion_split bag (by omega : pos ≤ m.val) (by omega : m.val ≤ p)] at hv_u
              rcases Finset.mem_union.mp hv_u.1 with hL | hR
              · exact Or.inr ⟨R₀, List.mem_cons_self ..,
                  Finset.mem_sdiff.mpr ⟨hL, fun hu ↦
                    (Finset.mem_union.mp hu).elim hv_u.2 hvm⟩⟩
              · rw [bagUnion_split bag (by omega : m.val ≤ m.val + 1)
                  (by omega : m.val + 1 ≤ p)] at hR
                rcases Finset.mem_union.mp hR with hm_only | htail
                · obtain ⟨i, h1, h2, hvi⟩ := mem_bagUnion_iff.mp hm_only
                  have heq : i = m := Fin.ext (by omega)
                  exact absurd (heq ▸ hvi) hvm
                · rcases st.cover v (Finset.mem_sdiff.mpr ⟨htail, hvm⟩) with
                    ⟨c, hc, hvc⟩ | ⟨R, hR', hvR⟩
                  · exact Or.inl ⟨c, List.mem_cons_of_mem m hc, hvc⟩
                  · exact Or.inr ⟨R, List.mem_cons_of_mem R₀ hR', hvR⟩
          regs_len := by
            simp only [List.length_cons]
            have := st.regs_len; omega
          cuts_budget := by
            simp only [List.length_cons]
            let A := bagUnion bag pos (j₁ + 1) \ prevCut
            let B := bagUnion bag (m.val + 1) p \ bag m
            have hA_sub : A ⊆ U := by
              intro v hv
              rw [Finset.mem_sdiff] at hv ⊢
              exact ⟨bagUnion_mono bag le_rfl (by omega : j₁ + 1 ≤ p) hv.1, hv.2⟩
            have hAB_disj : Disjoint A B :=
              hdisj_tail.mono (Finset.sdiff_subset.trans
                (bagUnion_mono bag le_rfl (by omega : j₁ + 1 ≤ m.val))) Finset.Subset.rfl
            have hcard_le := Finset.card_le_card (Finset.union_subset hA_sub htail_sub_U)
            rw [Finset.card_union_of_disjoint hAB_disj] at hcard_le
            have hst_b := st.cuts_budget
            have hmul : (st.cuts.length + 1) * s = st.cuts.length * s + s := by ring
            dsimp only [A, B, U] at hcard_le
            omega }

/-- Existence of the maximal-clique prefix threshold `k` (`main.tex:476-478`): in any finite graph
on `n ≥ 2` vertices whose largest maximal clique satisfies `χ_1 < n^(2/3)`, there exists a largest
`k` (`1 ≤ k < p`) such that `∑_{i < k} χ_i ≤ n^(2/3) < ∑_{i ≤ k} χ_i`. -/
theorem exists_interval_clique_threshold [Fintype V] (G : SimpleGraph V)
    (hn2 : 2 ≤ Fintype.card V)
    (e : Fin (maximalCliques G).card ≃ {C // C ∈ maximalCliques G})
    (hpos : 0 < (maximalCliques G).card)
    (hmax : ((e ⟨0, hpos⟩).val.card : ℝ) < (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) :
    ∃ k : ℕ, 1 ≤ k ∧ k < (maximalCliques G).card ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < k),
        ((e i).val.card : ℝ)) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ∧
      (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) <
        (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val ≤ k),
          ((e i).val.card : ℝ)) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpow_lt : (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) := by
    calc (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hcover_nat : n ≤ ∑ i : Fin (maximalCliques G).card, (e i).val.card := by
    have huniv_sub : (Finset.univ : Finset V) ⊆
        Finset.univ.biUnion fun i : Fin (maximalCliques G).card ↦ (e i).val := by
      intro v _
      have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsClique]
      obtain ⟨C, hC, hsub⟩ := exists_maximalClique_superset hcl
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨C, hC⟩, Finset.mem_univ _, ?_⟩
      simpa using hsub (Finset.mem_singleton_self v)
    calc n = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (Finset.univ.biUnion fun i : Fin (maximalCliques G).card ↦ (e i).val).card :=
          Finset.card_le_card huniv_sub
      _ ≤ ∑ i : Fin (maximalCliques G).card, (e i).val.card := Finset.card_biUnion_le
  have htotal_gt : (n : ℝ) ^ ((2 : ℝ) / 3) <
      ∑ i : Fin (maximalCliques G).card, ((e i).val.card : ℝ) := by
    have hcov_r : (n : ℝ) ≤ ∑ i : Fin (maximalCliques G).card, ((e i).val.card : ℝ) := by
      exact_mod_cast hcover_nat
    linarith
  let S : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < m),
      ((e i).val.card : ℝ)
  have hS1 : S 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hfilt : Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < 1) =
        {⟨0, hpos⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    dsimp only [S]
    rw [hfilt, Finset.sum_singleton]
    exact le_of_lt hmax
  have hSp : (n : ℝ) ^ ((2 : ℝ) / 3) < S (maximalCliques G).card := by
    have hfilt : Finset.univ.filter
        (fun i : Fin (maximalCliques G).card ↦ i.val < (maximalCliques G).card) =
        Finset.univ := by
      ext i; simp
    dsimp only [S]
    rw [hfilt]
    exact htotal_gt
  have hex : ∃ m : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) < S m := ⟨(maximalCliques G).card, hSp⟩
  let m₀ := Nat.find hex
  have hm₀_gt : (n : ℝ) ^ ((2 : ℝ) / 3) < S m₀ := Nat.find_spec hex
  have hm₀_le : m₀ ≤ (maximalCliques G).card := Nat.find_min' hex hSp
  have hm₀_ge2 : 2 ≤ m₀ := by
    by_contra hlt
    have hm_le1 : m₀ ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with h0 | h1
    · have hS0 : S 0 = 0 := by simp [S]
      rw [h0, hS0] at hm₀_gt
      have : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
      linarith
    · rw [h1] at hm₀_gt; linarith
  refine ⟨m₀ - 1, by omega, by omega, ?_, ?_⟩
  · have hmin := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
    exact not_lt.mp hmin
  · have hfilt : Finset.univ.filter
        (fun i : Fin (maximalCliques G).card ↦ i.val ≤ m₀ - 1) =
        Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < m₀) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    exact hm₀_gt

/-- Sharp repaired Interval Graph Division Lemma (repairing `main.tex:476-482`):
let `G` be a finite interval graph on `n ≥ 2` vertices, `e` an antitone enumeration of its maximal
cliques by size, and `k` (`1 ≤ k ≤ p`) such that the largest clique has size `< n^(2/3)` and
`∑_{i < k} χ_i ≤ n^(2/3)`. Letting `χ_k := (e ⟨k - 1, _⟩).val.card`, `G` admits a strict
`(4 ⌈n^(2/3)⌉, 2 χ_k)`-division with strictness constant `8`. -/
theorem exists_strictDivision_intervalGraph [Fintype V] (G : SimpleGraph V)
    (hn2 : 2 ≤ Fintype.card V)
    (hG : PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G)
    (e : Fin (maximalCliques G).card ≃ {C // C ∈ maximalCliques G})
    (hanti : Antitone fun i ↦ (e i).val.card)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ (maximalCliques G).card)
    (hmax : ((e ⟨0, by omega⟩).val.card : ℝ) < (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3))
    (hsum_le : (∑ i ∈ Finset.univ.filter (fun i : Fin (maximalCliques G).card ↦ i.val < k),
      ((e i).val.card : ℝ)) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) :
    ∃ D : RBDivision G (4 * Nat.ceil ((Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)))
      (2 * (e ⟨k - 1, by omega⟩).val.card), D.IsStrict 8 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card V
  set s := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  set χ := (e ⟨k - 1, by omega⟩).val.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 0 := by
      have := Nat.le_ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
      dsimp only [s] at h0; rw [h0] at this; norm_num at this; exact this
    have hpos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    linarith)
  have hs_le_n : s ≤ n := by
    apply Nat.ceil_le.mpr
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  obtain ⟨bag, hbag_inj, hbag_mem, hbag_surj, hri⟩ := exists_cliquePath hG
  have hmax_bag : ∀ i : Fin (maximalCliques G).card, (bag i).card ≤ s := by
    intro i
    let j := e.symm ⟨bag i, hbag_mem i⟩
    have hcard_eq : (bag i).card = (e j).val.card := by simp [j]
    have hle0 : (e j).val.card ≤ (e ⟨0, by omega⟩).val.card :=
      hanti (show (⟨0, by omega⟩ : Fin (maximalCliques G).card) ≤ j from Nat.zero_le j.val)
    have hreal : ((bag i).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hcard_eq]
      have h1 : ((e j).val.card : ℝ) ≤ ((e ⟨0, by omega⟩).val.card : ℝ) := by exact_mod_cast hle0
      linarith
    exact_mod_cast (hreal.trans (Nat.le_ceil _))
  have hbig_sum : ∀ I : Finset (Fin (maximalCliques G).card),
      (∀ i ∈ I, χ < (bag i).card) → (I.biUnion bag).card ≤ s := by
    intro I hI
    let f : Fin (maximalCliques G).card → Fin (maximalCliques G).card :=
      fun i ↦ e.symm ⟨bag i, hbag_mem i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have h1 := congrArg (fun j ↦ (e j).val) h
      simp only [f, Equiv.apply_symm_apply] at h1
      exact hbag_inj h1
    have hI_img : I.image f ⊆ Finset.univ.filter
        (fun j : Fin (maximalCliques G).card ↦ j.val < k) := by
      intro j hj
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hle_idx : (⟨k - 1, by omega⟩ : Fin (maximalCliques G).card) ≤ f i := by
        change k - 1 ≤ (f i).val; omega
      have hle_card := hanti hle_idx
      dsimp only at hle_card
      have hfeq : (e (f i)).val = bag i := by simp [f]
      rw [hfeq] at hle_card
      have hgt := hI i hiI
      dsimp only [χ] at hgt
      omega
    have hsum_nat : (I.biUnion bag).card ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (maximalCliques G).card ↦ j.val < k),
          (e j).val.card := by
      calc (I.biUnion bag).card ≤ ∑ i ∈ I, (bag i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ I, (e (f i)).val.card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [f]
        _ = ∑ j ∈ I.image f, (e j).val.card :=
            (Finset.sum_image (f := fun j ↦ (e j).val.card) (fun a _ b _ h ↦ hf_inj h)).symm
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (maximalCliques G).card ↦ j.val < k),
              (e j).val.card := Finset.sum_le_sum_of_subset hI_img
    have hsum_real : ((I.biUnion bag).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : ((I.biUnion bag).card : ℝ) ≤
          (∑ j ∈ Finset.univ.filter (fun j : Fin (maximalCliques G).card ↦ j.val < k),
            ((e j).val.card : ℝ)) := by exact_mod_cast hsum_nat
      exact h1.trans hsum_le
    exact_mod_cast (hsum_real.trans (Nat.le_ceil _))
  let st := buildIntervalCuts bag hri s χ hs1 hmax_bag hbig_sum
    (maximalCliques G).card 0 (by simp) ∅ (Or.inl ⟨rfl, rfl⟩)
  have hbagUnion_univ : bagUnion bag 0 (maximalCliques G).card = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, mem_bagUnion_iff]
    have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsClique]
    obtain ⟨C, hC, hsub⟩ := exists_maximalClique_superset hcl
    obtain ⟨i, hi⟩ := hbag_surj C hC
    exact ⟨i, Nat.zero_le _, i.isLt, hi.symm ▸ hsub (Finset.mem_singleton_self v)⟩
  let S : Finset V := st.cuts.toFinset.biUnion bag
  have hpw_disj : ∀ R₁ ∈ st.regs, ∀ R₂ ∈ st.regs, R₁ ≠ R₂ → Disjoint R₁ R₂ := by
    have hpw : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
        ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
      intro L hL
      induction L with
      | nil => simp
      | cons X xs ih =>
        obtain ⟨hX, hxs⟩ := List.pairwise_cons.mp hL
        intro A hA B hB hne
        rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
        · exact absurd rfl hne
        · exact hX B hB'
        · exact (hX A hA').symm
        · exact ih hxs A hA' B hB' hne
    exact hpw st.regs st.regs_pairwise
  have hdisj_S : ∀ R ∈ st.regs, Disjoint R S := by
    intro R hR
    refine Finset.disjoint_left.mpr fun v hvR hvS ↦ ?_
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hvS
    exact Finset.disjoint_left.mp (st.regs_disj_S R hR c (List.mem_toFinset.mp hc)) hvR hvc
  have hadj_bag : ∀ {u w : V}, G.Adj u w →
    ∃ i : Fin (maximalCliques G).card, u ∈ bag i ∧ w ∈ bag i := by
    intro u w hadj
    have hcl : G.IsClique (({u, w} : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab
    obtain ⟨C, hC, hsub⟩ := exists_maximalClique_superset hcl
    obtain ⟨i, hi⟩ := hbag_surj C hC
    exact ⟨i, hi.symm ▸ hsub (by simp), hi.symm ▸ hsub (by simp)⟩
  let D : RBDivision G (4 * s) (2 * χ) :=
    { sep := S
      regions := st.regs.toFinset
      disjoint_sep := fun R hR ↦ hdisj_S R (List.mem_toFinset.mp hR)
      pairwise_disjoint := fun R₁ h₁ R₂ h₂ hne ↦
        hpw_disj R₁ (List.mem_toFinset.mp h₁) R₂ (List.mem_toFinset.mp h₂) hne
      cover := fun v hvS ↦ by
        have hv_all : v ∈ bagUnion bag 0 (maximalCliques G).card \ ∅ := by
          rw [hbagUnion_univ, Finset.sdiff_empty]; exact Finset.mem_univ v
        rcases st.cover v hv_all with ⟨c, hc, hvc⟩ | ⟨R, hR, hvR⟩
        · exact absurd (Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc, hvc⟩) hvS
        · exact ⟨R, List.mem_toFinset.mpr hR, hvR⟩
      card_region_le := fun R hR ↦ st.regs_card R (List.mem_toFinset.mp hR)
      card_boundary_le := fun R hR ↦ by
        obtain ⟨c₁, c₂, hc1, hc2, hbd⟩ := st.regs_bdry R (List.mem_toFinset.mp hR)
        have hsub : regionBoundary G S R ⊆ c₁ ∪ c₂ := by
          intro w hw
          obtain ⟨hwS, u, huR, hadj⟩ := mem_regionBoundary_iff.mp hw
          have hw_notR : w ∉ R :=
            Finset.disjoint_right.mp (hdisj_S R (List.mem_toFinset.mp hR)) hwS
          exact hbd u huR w hw_notR (hadj_bag hadj)
        have hc1_le : c₁.card ≤ χ := by
          rcases hc1 with rfl | rfl | ⟨c, hc, rfl⟩
          · simp
          · simp
          · exact st.cuts_card c hc
        have hc2_le : c₂.card ≤ χ := by
          rcases hc2 with rfl | rfl | ⟨c, hc, rfl⟩
          · simp
          · simp
          · exact st.cuts_card c hc
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le c₁ c₂
        omega
      no_cross_edges := fun R₁ h₁ R₂ h₂ hne u hu v hv hadj ↦ by
        obtain ⟨c₁, c₂, hc1, hc2, hbd⟩ := st.regs_bdry R₁ (List.mem_toFinset.mp h₁)
        have hv_not1 : v ∉ R₁ :=
          Finset.disjoint_right.mp
            (hpw_disj R₁ (List.mem_toFinset.mp h₁) R₂ (List.mem_toFinset.mp h₂) hne) hv
        have hv_in : v ∈ c₁ ∪ c₂ := hbd u hu v hv_not1 (hadj_bag hadj)
        have hc_sub_S : ∀ B : Finset V, (B = ∅ ∨ B = ∅ ∨ ∃ c ∈ st.cuts, B = bag c) → B ⊆ S := by
          intro B hB
          rcases hB with rfl | rfl | ⟨c, hc, rfl⟩
          · exact Finset.empty_subset _
          · exact Finset.empty_subset _
          · intro x hx
            exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc, hx⟩
        have hvS : v ∈ S := (Finset.union_subset (hc_sub_S c₁ hc1) (hc_sub_S c₂ hc2)) hv_in
        exact Finset.disjoint_left.mp (hdisj_S R₂ (List.mem_toFinset.mp h₂)) hv hvS }
  refine ⟨D, ?_⟩
  rw [RBDivision.isStrict_iff]
  have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcuts_nat : st.cuts.length * s ≤ n := by
    have h1 := st.cuts_budget
    rw [hbagUnion_univ, Finset.sdiff_empty, Finset.card_univ] at h1
    exact h1
  have hcuts_real : (st.cuts.length : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_rpos]
    exact_mod_cast hcuts_nat
  have h1_le_ns : (1 : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
    rw [one_le_div hs_rpos]; exact_mod_cast hs_le_n
  constructor
  · have hreg_nat : D.regions.card ≤ st.cuts.length + 1 :=
      (List.toFinset_card_le st.regs).trans st.regs_len
    have hreg_r : (D.regions.card : ℝ) ≤ (st.cuts.length : ℝ) + 1 := by exact_mod_cast hreg_nat
    have hrhs : 8 * (n : ℝ) / ((4 * s : ℕ) : ℝ) = 2 * ((n : ℝ) / (s : ℝ)) := by
      push_cast; field_simp; ring
    rw [hrhs]; linarith
  · have hsep_nat : S.card ≤ st.cuts.length * χ := by
      calc S.card ≤ ∑ c ∈ st.cuts.toFinset, (bag c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ st.cuts.toFinset, χ :=
            Finset.sum_le_sum fun c hc ↦ st.cuts_card c (List.mem_toFinset.mp hc)
        _ = st.cuts.toFinset.card * χ := by simp
        _ ≤ st.cuts.length * χ := Nat.mul_le_mul_right χ (List.toFinset_card_le st.cuts)
    have hsep_r : (D.sep.card : ℝ) ≤ (st.cuts.length : ℝ) * (χ : ℝ) := by exact_mod_cast hsep_nat
    have hrhs : 8 * (n : ℝ) / ((4 * s : ℕ) : ℝ) * ((2 * χ : ℕ) : ℝ) =
        4 * ((n : ℝ) / (s : ℝ) * (χ : ℝ)) := by
      push_cast; field_simp; ring
    rw [hrhs]
    have h1 : (st.cuts.length : ℝ) * (χ : ℝ) ≤ (n : ℝ) / (s : ℝ) * (χ : ℝ) :=
      mul_le_mul_of_nonneg_right hcuts_real (Nat.cast_nonneg χ)
    have hnn : 0 ≤ (n : ℝ) / (s : ℝ) * (χ : ℝ) := by positivity
    linarith

/-- Corollary (`main.tex:484-486`):
let `G` be an always-connected temporal interval graph on `n ≥ 2` vertices (`T ≥ 1`), with
antitone maximal clique sizes `χ_1 ≥ ... ≥ χ_p` satisfying `χ_1 < n^(2/3)` and
`∑_{i < k} χ_i ≤ n^(2/3)`. Letting `χ_k := (e ⟨k - 1, _⟩).val.card`, `G` can be explored by a
single agent in `O(n^(4/3) * χ_k^4 * Δ^(3/2) * (log n)^(5/2))` snapshots. -/
theorem intervalGraph_exploration :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T : ℕ} (G : TemporalGraph V T),
        2 ≤ Fintype.card V → 1 ≤ T →
        PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G.underlying →
        ∀ (e : Fin (maximalCliques G.underlying).card ≃
            {C // C ∈ maximalCliques G.underlying}),
          Antitone (fun i ↦ (e i).val.card) →
          ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ (maximalCliques G.underlying).card),
            ((e ⟨0, by omega⟩).val.card : ℝ) < (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) →
            (∑ i ∈ Finset.univ.filter
                (fun i : Fin (maximalCliques G.underlying).card ↦ i.val < k),
              ((e i).val.card : ℝ)) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) →
            G.IsAlwaysConnected →
            C * ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3)) *
              (((e ⟨k - 1, by omega⟩).val.card : ℝ) ^ 4) *
              (G.avgDegree ^ ((3 : ℝ) / 2)) *
              (Real.log (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)) ≤ (T : ℝ) →
            G.IsSingleAgentExplorable := by
  classical
  obtain ⟨C₀, hC₀_pos, hsingle⟩ := exploration_of_strictDivision_single_agent_sharp.{u} (c := 8)
    (by norm_num)
  refine ⟨1000 * C₀, by positivity,
    fun {V} _ {T} G hn2 hT1 hint e hanti {k} hk1 hkp hmax hsum_le hconn hT ↦ ?_⟩
  set n := Fintype.card V
  set s := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  set r := 4 * s
  set χ := (e ⟨k - 1, by omega⟩).val.card
  set b := 2 * χ
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hχ1 : 1 ≤ χ := (mem_maximalCliques_nonempty (e ⟨k - 1, by omega⟩).property).card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hχ1_r : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ1
  have hΔ1 : 1 ≤ G.avgDegree := hconn.one_le_avgDegree hT1 hn2
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  obtain ⟨D, hstrict⟩ :=
    exists_strictDivision_intervalGraph G.underlying hn2 hint e hanti hk1 hkp hmax hsum_le
  have hs_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (s : ℝ) := Nat.le_ceil _
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hpos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    have : (s : ℝ) = 0 := by exact_mod_cast h0
    linarith)
  have hs_le_2 : (s : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
    have h2 : (s : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hr_le_8 : (r : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have : (r : ℝ) = 4 * (s : ℝ) := by dsimp only [r]; push_cast; rfl
    linarith
  have hsqrt_r : Real.sqrt (r : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsq : Real.sqrt (8 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((n : ℝ) ^ ((2 : ℝ) / 3)),
        ← Real.rpow_mul (le_of_lt hn_pos), show (2 : ℝ) / 3 * (1 / 2) = 1 / 3 by norm_num]
      have h8le : Real.sqrt 8 ≤ 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right h8le (Real.rpow_nonneg (le_of_lt hn_pos) _)
    exact (Real.sqrt_le_sqrt hr_le_8).trans hsq
  have hsqrt_Δ : Real.sqrt G.avgDegree ≤ G.avgDegree ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hΔ1 (by norm_num)
  have hΔ32_ge1 : (1 : ℝ) ≤ G.avgDegree ^ ((3 : ℝ) / 2) := Real.one_le_rpow hΔ1 (by norm_num)
  have hsqrt_L : Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (Real.log (n : ℝ)) := by
    have hs_le_n : s ≤ n := by
      apply Nat.ceil_le.mpr
      calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have hr_le_4n : r ≤ 4 * n := by omega
    have hlog_r : Nat.log 2 r ≤ Nat.log 2 n + 2 := by
      have h1 : Nat.log 2 r ≤ Nat.log 2 (4 * n) := Nat.log_mono_right hr_le_4n
      have h2 : Nat.log 2 (4 * n) = Nat.log 2 n + 2 := by
        have h4 : 4 * n = n * 2 * 2 := by ring
        rw [h4, Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega)]
      omega
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow
      rwa [Real.log_pow] at h1
    have hLr : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 16 * Real.log (n : ℝ) := by
      have h1 : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.log 2 r + 1 ≤ Nat.log 2 n + 3)
      have h2 : ((Nat.log 2 n + 3 : ℕ) : ℝ) ≤ 16 * Real.log (n : ℝ) := by
        push_cast; nlinarith
      exact h1.trans h2
    calc Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)
        ≤ Real.sqrt (16 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hLr
      _ = Real.sqrt 16 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 4 * Real.sqrt (Real.log (n : ℝ)) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn43 : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]; congr 1; norm_num
  have hlog52 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
      2 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h32 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (le_of_lt hlogn_pos) (by norm_num)]
      congr 1; norm_num
    have h52 : Real.log (n : ℝ) ^ ((5 : ℝ) / 2) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
      rw [← Real.rpow_add_one' (le_of_lt hlogn_pos) (by norm_num)]
      congr 1; norm_num
    rw [h32, h52]
    have hnn : 0 ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hlogn_pos) _
    nlinarith
  set B_rhs : ℝ := (n : ℝ) ^ ((4 : ℝ) / 3) * ((χ : ℝ) ^ 4) *
    (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))
  have hterm1 : (n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.sqrt G.avgDegree *
      Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ 384 * B_rhs := by
    have hb4 : (b : ℝ) ^ 4 = 16 * (χ : ℝ) ^ 4 := by dsimp only [b]; push_cast; ring
    rw [hb4]
    calc (n : ℝ) * Real.sqrt (r : ℝ) * (16 * (χ : ℝ) ^ 4) * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) * (3 * (n : ℝ) ^ ((1 : ℝ) / 3)) * (16 * (χ : ℝ) ^ 4) *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (4 * Real.sqrt (Real.log (n : ℝ))) *
            Real.log (n : ℝ) := by gcongr
      _ = 192 * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) * ((χ : ℝ) ^ 4) *
            (G.avgDegree ^ ((3 : ℝ) / 2)) *
            (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
      _ ≤ 192 * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((χ : ℝ) ^ 4) *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (2 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by
            rw [hn43]; gcongr
      _ = 384 * B_rhs := by dsimp only [B_rhs]; ring
  have hterm2 : (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤ 8 * B_rhs := by
    have hn2r : (n : ℝ) ^ 2 / (r : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have hrp : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
      have hr_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (r : ℝ) := by
        have : (r : ℝ) = 4 * (s : ℝ) := by dsimp only [r]; push_cast; rfl
        linarith
      calc (n : ℝ) ^ 2 / (r : ℝ) ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_left (by positivity) hrp hr_ge
        _ = (n : ℝ) ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
            congr 1; norm_num
    have hχ_le : (χ : ℝ) ≤ (χ : ℝ) ^ 4 := by
      have h1 : (χ : ℝ) ^ 1 ≤ (χ : ℝ) ^ 4 := pow_le_pow_right₀ hχ1_r (by omega)
      simpa using h1
    have hlog_le : Real.log (n : ℝ) ≤ 4 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by
      have h14 : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        have h2 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        have h3 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) hlogn_ge (by norm_num)
        linarith
      have h52 : Real.log (n : ℝ) ^ ((5 : ℝ) / 2) =
          Real.log (n : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (le_of_lt hlogn_pos) (by norm_num)]; congr 1; norm_num
      rw [h52]; nlinarith
    have hb_eq : (b : ℝ) = 2 * (χ : ℝ) := by dsimp only [b]; push_cast; rfl
    rw [hb_eq]
    calc (n : ℝ) ^ 2 * (2 * (χ : ℝ)) * Real.log (n : ℝ) / (r : ℝ)
        = 2 * ((n : ℝ) ^ 2 / (r : ℝ)) * (χ : ℝ) * 1 * Real.log (n : ℝ) := by ring
      _ ≤ 2 * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((χ : ℝ) ^ 4) * (G.avgDegree ^ ((3 : ℝ) / 2)) *
            (4 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by gcongr
      _ = 8 * B_rhs := by dsimp only [B_rhs]; ring
  apply hsingle G D hn2 (show 1 ≤ 4 * s by omega) (show 1 ≤ 2 * χ by omega) hconn hstrict
  have hBrhs_nn : 0 ≤ B_rhs := by positivity
  calc C₀ * ((n : ℝ) * Real.sqrt (r : ℝ) * (b : ℝ) ^ 4 * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ) +
        (n : ℝ) ^ 2 * (b : ℝ) * Real.log (n : ℝ) / (r : ℝ))
      ≤ C₀ * (1000 * B_rhs) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
        linarith
    _ = 1000 * C₀ * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((χ : ℝ) ^ 4) *
          (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by
          dsimp only [B_rhs]; ring
    _ ≤ (T : ℝ) := hT

end IntervalDivision

end Papers.arxiv_2602_19657
end
