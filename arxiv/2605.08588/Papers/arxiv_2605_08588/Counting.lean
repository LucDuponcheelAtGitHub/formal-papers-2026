module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.Combinatorics

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Extensions (Part 1): Real Weights and Counting Weighted Triangles

Formalizes the first two algebraic extensions from Section 4 ("Additional Remarks",
`main.tex:495-525`) of Shyan Akmal and Nick Fischer, *Node-Weighted Triangles: Faster and Simpler*
(`arXiv:2605.08588`):

* **Real Weights (`main.tex:495-499`)**: `nwt_real_weights_correct` and `nwt_real_weights_cost_le`
  instantiate Theorem 1 to `W = ℝ`.
* **Counting Weighted Triangles (`main.tex:501-525`)**: `counting_nwt_exact` and
  `counting_nwt_cost_le` prove the exact 3-type decomposition
  `zeroTriangleCount G wt = c₁ / 3 + c₂ / 2 + c₃ / 6` in `≤ 8 * MM(n)` total matrix-multiplication
  cost, with concrete 3-type witness `counting_nwt_witness`.
-/

public section

namespace Papers.arxiv_2605_08588

open Finset

/-! ### 1. Real Weights (Section 4, `main.tex:495-499`) -/

/-- **Section 4 — Real Weights (Correctness, `main.tex:495-499`)**:
Theorem 1's algorithm decides `HasZeroTriangle G wt` over real weights `wt : V → ℝ` unchanged. -/
theorem nwt_real_weights_correct {V : Type*} [Fintype V] (G : SimpleGraph V) (wt : V → ℝ)
    (order : List ℝ) (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt) :
    HasZeroTriangle G wt ↔
      ∃ w ∈ weightSet wt, ∃ P ∈ greedyWeightParts wt order w,
        ((inducedTripartite G (partX wt w) (partY wt P) (partZ wt w P 0)).filterYZ
          w (fun y => wt y.1) (fun z => wt z.1) 0).HasTriangle :=
  nwt_algorithm_correct G wt 0 order horder_mem

/-- **Section 4 — Real Weights (Runtime, `main.tex:495-499`)**:
Under Assumption 2 (`IsMMMonotone MM`) and `1 ≤ MM 1`, real-weighted `NWT` runs in `≤ 5 * MM(n)`
operations (`O(MM(n))`). -/
theorem nwt_real_weights_cost_le {V : Type*} [Fintype V] (wt : V → ℝ)
    (order : List ℝ) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt)
    (MM : ℕ → ℕ) (hMM : IsMMMonotone MM) (hMM1 : 1 ≤ MM 1) (hV : 1 ≤ Fintype.card V) :
    ∑ w ∈ weightSet wt,
      (Fintype.card V +
        ((greedyWeightParts wt order w).map fun P =>
          2 * ((partZ wt w P 0).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum) ≤
      5 * MM (Fintype.card V) :=
  nwt_total_cost_le wt 0 order horder_nodup horder_mem MM hMM hMM1 hV

/-! ### 2. Counting Weighted Triangles (Section 4, `main.tex:501-525`) -/

private theorem mem_zeroTriangleFinset_iff {V W : Type*} [Fintype V]
    [AddCommMonoid W] {G : SimpleGraph V} {wt : V → W} {s : Finset V} :
    s ∈ zeroTriangleFinset G wt ↔ G.IsNClique 3 s ∧ ∑ v ∈ s, wt v = 0 :=
  mem_zeroTriangleFinset

private theorem two_nsmul_eq_zero_iff {W : Type*}
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] {a : W} :
    a + a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have : a + a < 0 + 0 := add_lt_add hlt hlt
      rw [h, add_zero] at this
      exact (lt_irrefl _ this).elim
    · rfl
    · have : 0 + 0 < a + a := add_lt_add hgt hgt
      rw [h, add_zero] at this
      exact (lt_irrefl _ this).elim
  · rintro rfl; simp

private theorem neg_two_mul_injective {W : Type*}
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] {a b : W}
    (h : -(a + a) = -(b + b)) : a = b := by
  have h1 : a + a = b + b := neg_inj.mp h
  have h2 : (a - b) + (a - b) = 0 := by
    have : (a - b) + (a - b) = (a + a) - (b + b) := by abel
    rw [this, h1, sub_self]
  exact sub_eq_zero.mp (two_nsmul_eq_zero_iff.mp h2)

/-- Strict tie-broken frequency order `a ≺ b` (`main.tex:510`): smaller frequency, breaking ties by
the linear order on `W`. -/
@[expose] def freqLt {V W : Type*} [Fintype V] [LinearOrder W] (wt : V → W) (a b : W) : Prop :=
  weightFreq wt a < weightFreq wt b ∨ (weightFreq wt a = weightFreq wt b ∧ a < b)

theorem freqLt_iff {V W : Type*} [Fintype V] [LinearOrder W] (wt : V → W) (a b : W) :
    freqLt wt a b ↔
      weightFreq wt a < weightFreq wt b ∨ (weightFreq wt a = weightFreq wt b ∧ a < b) :=
  Iff.rfl

private theorem freqLt_irrefl {V W : Type*} [Fintype V] [LinearOrder W]
    (wt : V → W) (a : W) : ¬freqLt wt a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem freqLt_trans {V W : Type*} [Fintype V] [LinearOrder W]
    (wt : V → W) {a b c : W}
    (hab : freqLt wt a b) (hbc : freqLt wt b c) : freqLt wt a c := by
  rcases hab with h1 | ⟨heq1, hlt1⟩ <;> rcases hbc with h2 | ⟨heq2, hlt2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1 ▸ h2)
  · exact Or.inr ⟨heq1.trans heq2, hlt1.trans hlt2⟩

private theorem freqLt_trichotomy {V W : Type*} [Fintype V] [LinearOrder W]
    (wt : V → W) (a b : W) :
    freqLt wt a b ∨ a = b ∨ freqLt wt b a := by
  rcases lt_trichotomy (weightFreq wt a) (weightFreq wt b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a b with h1 | rfl | h2
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private theorem freqLt_le_freq {V W : Type*} [Fintype V] [LinearOrder W]
    {wt : V → W} {a b : W} (h : freqLt wt a b) :
    weightFreq wt a ≤ weightFreq wt b := by
  rcases h with h1 | ⟨h2, _⟩ <;> omega

/-- Type-1 zero-weight triangles: all three vertices have pairwise distinct weights. -/
@[expose] noncomputable def zeroTriType1 {V W : Type*} [Fintype V]
    [AddCommMonoid W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) : Finset (Finset V) :=
  (zeroTriangleFinset G wt).filter fun s => (s.image wt).card = 3

/-- Type-2 zero-weight triangles: exactly two vertices share a weight `w ≠ 0`, and the third has
weight `-2w`. -/
@[expose] noncomputable def zeroTriType2 {V W : Type*} [Fintype V]
    [AddCommMonoid W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) : Finset (Finset V) :=
  (zeroTriangleFinset G wt).filter fun s => (s.image wt).card = 2

/-- Type-3 zero-weight triangles: all three vertices have equal weight (necessarily `0`). -/
@[expose] noncomputable def zeroTriType3 {V W : Type*} [Fintype V]
    [AddCommMonoid W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) : Finset (Finset V) :=
  (zeroTriangleFinset G wt).filter fun s => (s.image wt).card = 1

/-- Every unordered zero-weight triangle has 1, 2, or 3 distinct vertex weights, giving an exact
3-way partition of `zeroTriangleCount G wt`. -/
theorem zeroTriangleCount_partition {V W : Type*} [Fintype V]
    [AddCommMonoid W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) :
    zeroTriangleCount G wt =
      (zeroTriType1 G wt).card + (zeroTriType2 G wt).card + (zeroTriType3 G wt).card := by
  classical
  have hcard_range : ∀ s ∈ zeroTriangleFinset G wt,
      (s.image wt).card = 3 ∨ (s.image wt).card = 2 ∨ (s.image wt).card = 1 := by
    intro s hs
    have h3 : s.card = 3 := (mem_zeroTriangleFinset_iff.mp hs).1.2
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hpos : 1 ≤ (s.image wt).card := Finset.card_pos.mpr (hne.image wt)
    have hle : (s.image wt).card ≤ 3 := Finset.card_image_le.trans_eq h3
    omega
  have hunion : zeroTriangleFinset G wt =
      zeroTriType1 G wt ∪ zeroTriType2 G wt ∪ zeroTriType3 G wt := by
    ext s
    simp only [zeroTriType1, zeroTriType2, zeroTriType3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      rcases hcard_range s hs with h | h | h
      · exact Or.inl (Or.inl ⟨hs, h⟩)
      · exact Or.inl (Or.inr ⟨hs, h⟩)
      · exact Or.inr ⟨hs, h⟩
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  have hd12 : Disjoint (zeroTriType1 G wt) (zeroTriType2 G wt) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hd12_3 : Disjoint (zeroTriType1 G wt ∪ zeroTriType2 G wt) (zeroTriType3 G wt) := by
    rw [Finset.disjoint_left]
    intro s h12 h3
    have c3 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have c1 := (Finset.mem_filter.mp h1).2; omega
    · have c2 := (Finset.mem_filter.mp h2).2; omega
  rw [zeroTriangleCount_eq_card, hunion, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12]

/-- Strictly lighter weight pairs `W'_strict(w) = {w' ∈ W : freqLt wt w' w}` in `order`. -/
noncomputable def strictLightWeightPairs {V W : Type*} [Fintype V] [LinearOrder W]
    (wt : V → W) (order : List W) (w : W) : List (W × ℕ) :=
  let _ := Classical.decPred fun w' : W => freqLt wt w' w
  (order.filter fun w' => decide (freqLt wt w' w)).map fun w' => (w', weightFreq wt w')

/-- Greedy partition of strictly lighter weights `W'_strict(w)` for Type-1 counting. -/
noncomputable def strictGreedyWeightParts {V W : Type*} [Fintype V] [LinearOrder W]
    (wt : V → W) (order : List W) (w : W) : List (Finset W) :=
  (greedyPartition (weightFreq wt w) (strictLightWeightPairs wt order w)).map
    fun P => (P.map Prod.fst).toFinset

/-- Filtered tripartite graph for Type-1 counting: keeps `(y, z) ∈ Y × Z` with `w + wt y + wt z = 0`
and pairwise distinct weights `wt y ≠ wt z ∧ wt z ≠ w`. -/
@[expose] def filterType1 {V W : Type*} [Fintype V] [AddCommGroup W] [DecidableEq W]
    (G : SimpleGraph V) (wt : V → W) (w : W) (P : Finset W) :
    TripartiteGraph (partX wt w) (partY wt P) (partZ wt w P 0) where
  edgesXY := { p | G.Adj p.1.1 p.2.1 }
  edgesYZ := { p | G.Adj p.1.1 p.2.1 ∧ w + wt p.1.1 + wt p.2.1 = 0 ∧
    wt p.1.1 ≠ wt p.2.1 ∧ wt p.2.1 ≠ w }
  edgesXZ := { p | G.Adj p.1.1 p.2.1 }

/-- Algorithmic Type-1 ordered triangle count summed over `w ∈ W` and `P ∈ strictGreedyWeightParts`
(`main.tex:510`). -/
@[expose] noncomputable def countType1Alg {V W : Type*} [Fintype V]
    [AddCommGroup W] [LinearOrder W] (G : SimpleGraph V) (wt : V → W) (order : List W) : ℕ :=
  ∑ w ∈ weightSet wt,
    ((strictGreedyWeightParts wt order w).map fun P =>
      (filterType1 G wt w P).triangleCount).sum

/-- Algorithmic Type-2 ordered triangle count summed over `w ∈ W \ {0}` (`main.tex:511-523`). -/
@[expose] noncomputable def countType2Alg {V W : Type*} [Fintype V]
    [AddCommGroup W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) : ℕ :=
  ∑ w ∈ (weightSet wt).erase 0,
    (inducedTripartite G (partX wt w) (partX wt w) (partX wt (-(w + w)))).triangleCount

theorem countType2Alg_eq {V W : Type*} [Fintype V]
    [AddCommGroup W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) :
    countType2Alg G wt = ∑ w ∈ (weightSet wt).erase 0,
      (inducedTripartite G (partX wt w) (partX wt w) (partX wt (-(w + w)))).triangleCount :=
  rfl

/-- Algorithmic Type-3 ordered triangle count on `{v : wt v = 0}` (`main.tex:510-511`). -/
@[expose] noncomputable def countType3Alg {V W : Type*} [Fintype V]
    [AddCommMonoid W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) : ℕ :=
  (inducedTripartite G (partX wt 0) (partX wt 0) (partX wt 0)).triangleCount

theorem countType3Alg_eq {V W : Type*} [Fintype V]
    [AddCommMonoid W] [DecidableEq W] (G : SimpleGraph V) (wt : V → W) :
    countType3Alg G wt =
      (inducedTripartite G (partX wt 0) (partX wt 0) (partX wt 0)).triangleCount :=
  rfl

private theorem isThreeClique_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : Finset V} :
    G.IsNClique 3 s ↔
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ s = {a, b, c} := by
  constructor
  · rintro ⟨hcl, hcard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    exact ⟨a, b, c, hcl (by simp) (by simp) hab, hcl (by simp) (by simp) hbc,
      hcl (by simp) (by simp) hac, rfl⟩
  · rintro ⟨a, b, c, hab, hbc, hac, rfl⟩
    have hne1 : a ≠ b := hab.ne
    have hne2 : a ≠ c := hac.ne
    have hne3 : b ≠ c := hbc.ne
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simpa using hne3), Finset.card_singleton]

private theorem sum_triple_wt {V W : Type*} [DecidableEq V] [AddCommGroup W]
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (wt : V → W) :
    ∑ v ∈ ({a, b, c} : Finset V), wt v = wt a + wt b + wt c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  abel

private theorem card_image_triple_eq_three {V W : Type*} [DecidableEq V] [DecidableEq W]
    {a b c : V} {wt : V → W} :
    (({a, b, c} : Finset V).image wt).card = 3 ↔
      wt a ≠ wt b ∧ wt a ≠ wt c ∧ wt b ≠ wt c := by
  have himg : ({a, b, c} : Finset V).image wt = {wt a, wt b, wt c} := by
    simp [Finset.image_insert]
  rw [himg]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    by_cases h1 : wt a = wt b
    · rw [h1, Finset.insert_eq_of_mem (by simp)] at h
      have : ({wt b, wt c} : Finset W).card ≤ 2 := Finset.card_le_two
      omega
    · by_cases h2 : wt a = wt c
      · rw [h2, Finset.insert_eq_of_mem (by simp)] at h
        have : ({wt b, wt c} : Finset W).card ≤ 2 := Finset.card_le_two
        omega
      · have h3 : wt b = wt c := hnot h1 h2
        rw [h3, Finset.insert_comm (wt a), Finset.insert_eq_of_mem (by simp)] at h
        have : ({wt a, wt c} : Finset W).card ≤ 2 := Finset.card_le_two
        omega
  · rintro ⟨h1, h2, h3⟩
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

private theorem strictGreedyWeightParts_pairwise_disjoint {V W : Type*} [Fintype V] [LinearOrder W]
    (wt : V → W) (order : List W) (horder_nodup : order.Nodup) (w : W) :
    (strictGreedyWeightParts wt order w).Pairwise Disjoint := by
  classical
  have hlight_nodup : ((strictLightWeightPairs wt order w).map Prod.fst).Nodup := by
    unfold strictLightWeightPairs
    rw [List.map_map]
    have hc : (Prod.fst ∘ fun x => (x, weightFreq wt x)) = id := rfl
    rw [hc, List.map_id]
    exact horder_nodup.filter _
  have hflat : ((greedyPartition (weightFreq wt w)
      (strictLightWeightPairs wt order w)).map (List.map Prod.fst)).flatten.Nodup := by
    rw [← List.map_flatten, greedyPartition_flatten]; exact hlight_nodup
  have haux : ∀ (Ls : List (List W)), Ls.flatten.Nodup →
      (Ls.map List.toFinset).Pairwise Disjoint := by
    intro Ls hL
    induction Ls with
    | nil => simp
    | cons A As ih =>
      rw [List.flatten_cons, List.nodup_append] at hL
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun B hB => ?_, ih hL.2.1⟩
      obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
      rw [Finset.disjoint_left]
      intro u huA huB
      exact hL.2.2 u (List.mem_toFinset.mp huA) u
        (List.mem_flatten.mpr ⟨B', hB', List.mem_toFinset.mp huB⟩) rfl
  have hm : strictGreedyWeightParts wt order w =
      ((greedyPartition (weightFreq wt w)
        (strictLightWeightPairs wt order w)).map (List.map Prod.fst)).map List.toFinset := by
    simp [strictGreedyWeightParts]
  rw [hm]; exact haux _ hflat

/-- **Type-1 Exact Triple-Counting Identity (`main.tex:510`)**:
Each unordered Type-1 zero-weight triangle is counted exactly `3` times (twice at its `≺`-largest
weight and once at its `≺`-middle weight). -/
theorem countType1Alg_eq_three_mul {V W : Type*} [Fintype V]
    [AddCommGroup W] [LinearOrder W]
    (G : SimpleGraph V) (wt : V → W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt) :
    countType1Alg G wt order = 3 * (zeroTriType1 G wt).card := by
  classical
  let T1 : Finset (V × V × V) :=
    Finset.univ.filter fun p : V × V × V =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2 ∧
      wt p.1 + wt p.2.1 + wt p.2.2 = 0 ∧
      freqLt wt (wt p.2.1) (wt p.1) ∧ wt p.2.1 ≠ wt p.2.2 ∧ wt p.2.2 ≠ wt p.1
  have hpart_mem : ∀ w ∈ weightSet wt, ∀ w' : W, freqLt wt w' w → w' ∈ weightSet wt →
      ∃ P ∈ strictGreedyWeightParts wt order w, w' ∈ P := by
    intro w _ w' hlt hw'
    have hpair : (w', weightFreq wt w') ∈ strictLightWeightPairs wt order w := by
      unfold strictLightWeightPairs
      exact List.mem_map.mpr ⟨w', List.mem_filter.mpr
        ⟨(horder_mem w').mpr hw', decide_eq_true hlt⟩, rfl⟩
    rw [← greedyPartition_flatten (weightFreq wt w) (strictLightWeightPairs wt order w),
      List.mem_flatten] at hpair
    obtain ⟨PL, hPL, hmemPL⟩ := hpair
    exact ⟨(PL.map Prod.fst).toFinset, List.mem_map.mpr ⟨PL, hPL, rfl⟩,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(w', weightFreq wt w'), hmemPL, rfl⟩)⟩
  have hpart_sub : ∀ w ∈ weightSet wt, ∀ P ∈ strictGreedyWeightParts wt order w, ∀ w' ∈ P,
      freqLt wt w' w := by
    intro w _ P hP w' hw'
    obtain ⟨PL, hPL, rfl⟩ := List.mem_map.mp hP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw')
    have hmem : p ∈ strictLightWeightPairs wt order w := by
      rw [← greedyPartition_flatten (weightFreq wt w) (strictLightWeightPairs wt order w)]
      exact List.mem_flatten.mpr ⟨PL, hPL, hp⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have halg_eq : countType1Alg G wt order = T1.card := by
    have hinner : ∀ w ∈ weightSet wt,
        ((strictGreedyWeightParts wt order w).map fun P =>
          (filterType1 G wt w P).triangleCount).sum =
        (T1.filter fun p => wt p.1 = w).card := by
      intro w hw
      have hnd_list := strictGreedyWeightParts_pairwise_disjoint wt order horder_nodup w
      have hcard_P : ∀ P ∈ strictGreedyWeightParts wt order w,
          (filterType1 G wt w P).triangleCount =
            (T1.filter fun p => wt p.1 = w ∧ wt p.2.1 ∈ P).card := by
        intro P hP
        rw [TripartiteGraph.triangleCount_eq_card]
        refine Finset.card_bij (fun p _ => (p.1.1, p.2.1.1, p.2.2.1)) ?_ ?_ ?_
        · intro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ hmem
          obtain ⟨_, hxy, ⟨hyz, hsum, hyz_ne, hzw_ne⟩, hxz⟩ := Finset.mem_filter.mp hmem
          have hwx : wt x = w := (Finset.mem_filter.mp hx).2
          have hwyP : wt y ∈ P := (Finset.mem_filter.mp hy).2
          have hlt : freqLt wt (wt y) (wt x) := hwx ▸ hpart_sub w hw P hP (wt y) hwyP
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hxy, hyz, hxz, hwx.symm ▸ hsum, hlt, hyz_ne, hwx.symm ▸ hzw_ne⟩, hwx, hwyP⟩
        · intro ⟨⟨x1, _⟩, ⟨y1, _⟩, ⟨z1, _⟩⟩ _ ⟨⟨x2, _⟩, ⟨y2, _⟩, ⟨z2, _⟩⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩; rfl
        · intro ⟨x, y, z⟩ hmem
          obtain ⟨hT1, hwx, hwyP⟩ := Finset.mem_filter.mp hmem
          obtain ⟨_, hxy, hyz, hxz, hsum, _, hyz_ne, hzw_ne⟩ := Finset.mem_filter.mp hT1
          have hxX : x ∈ partX wt w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩
          have hyY : y ∈ partY wt P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwyP⟩
          have hzZ : z ∈ partZ wt w P 0 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have : (0 : W) - (w + wt z) = wt y := by rw [← hsum, hwx]; abel
            rwa [this]
          exact ⟨(⟨x, hxX⟩, ⟨y, hyY⟩, ⟨z, hzZ⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy,
              ⟨hyz, hwx ▸ hsum, hyz_ne, hwx ▸ hzw_ne⟩, hxz⟩, rfl⟩
      have hlist_sum : ∀ (Ls : List (Finset W)), Ls.Pairwise Disjoint →
          (Ls.map fun P => (T1.filter fun p => wt p.1 = w ∧ wt p.2.1 ∈ P).card).sum =
          (T1.filter fun p => wt p.1 = w ∧ ∃ P ∈ Ls, wt p.2.1 ∈ P).card := by
        intro Ls hL
        induction Ls with
        | nil => simp
        | cons P Ps ih =>
          obtain ⟨hP, hPs⟩ := List.pairwise_cons.mp hL
          simp only [List.map_cons, List.sum_cons, ih hPs]
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext p
            simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
            constructor
            · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, Q, hQ, h3⟩)
              · exact ⟨h1, h2, P, Or.inl rfl, h3⟩
              · exact ⟨h1, h2, Q, Or.inr hQ, h3⟩
            · rintro ⟨h1, h2, Q, rfl | hQ, h3⟩
              · exact Or.inl ⟨h1, h2, h3⟩
              · exact Or.inr ⟨h1, h2, Q, hQ, h3⟩
          · rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨_, _, hP1⟩ := Finset.mem_filter.mp hp1
            obtain ⟨_, _, Q, hQ, hQ1⟩ := Finset.mem_filter.mp hp2
            exact Finset.disjoint_left.mp (hP Q hQ) hP1 hQ1
      have hmap_congr :
          ((strictGreedyWeightParts wt order w).map fun P =>
            (filterType1 G wt w P).triangleCount) =
          ((strictGreedyWeightParts wt order w).map fun P =>
            (T1.filter fun p => wt p.1 = w ∧ wt p.2.1 ∈ P).card) :=
        List.map_congr_left hcard_P
      rw [hmap_congr, hlist_sum _ hnd_list]
      congr 1; ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, hwx, _⟩; exact ⟨hp, hwx⟩
      · rintro ⟨hp, hwx⟩
        have hlt : freqLt wt (wt p.2.1) w := hwx ▸ (Finset.mem_filter.mp hp).2.2.2.2.2.1
        have hwy_mem : wt p.2.1 ∈ weightSet wt :=
          Finset.mem_image.mpr ⟨p.2.1, Finset.mem_univ _, rfl⟩
        obtain ⟨P, hP, hw'P⟩ := hpart_mem w hw (wt p.2.1) hlt hwy_mem
        exact ⟨hp, hwx, P, hP, hw'P⟩
    unfold countType1Alg
    rw [Finset.sum_congr rfl hinner, ← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp,
        fun hp => ⟨wt p.1, Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩, hp, rfl⟩⟩
    · intro w1 _ w2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [halg_eq]
  have hfib : ∀ s ∈ zeroTriType1 G wt,
      (T1.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = s).card = 3 := by
    intro s hs
    obtain ⟨hs0, hcard3⟩ := Finset.mem_filter.mp hs
    obtain ⟨hcl, hsum⟩ := mem_zeroTriangleFinset_iff.mp hs0
    obtain ⟨a0, b0, c0, hab0, hbc0, hac0, rfl⟩ := isThreeClique_iff.mp hcl
    obtain ⟨hwab, hwac, hwbc⟩ := card_image_triple_eq_three.mp hcard3
    have hsort : ∃ u v z : V,
        ({a0, b0, c0} : Finset V) = {u, v, z} ∧
        G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧
        freqLt wt (wt u) (wt v) ∧ freqLt wt (wt v) (wt z) ∧
        wt u + wt v + wt z = 0 := by
      have hsum0 : wt a0 + wt b0 + wt c0 = 0 := by
        rw [← sum_triple_wt hab0.ne hac0.ne hbc0.ne wt]; exact hsum
      have hlt_ab : freqLt wt (wt a0) (wt b0) ∨ freqLt wt (wt b0) (wt a0) := by
        rcases freqLt_trichotomy wt (wt a0) (wt b0) with h | h | h
        · exact Or.inl h
        · exact absurd h hwab
        · exact Or.inr h
      have hlt_ac : freqLt wt (wt a0) (wt c0) ∨ freqLt wt (wt c0) (wt a0) := by
        rcases freqLt_trichotomy wt (wt a0) (wt c0) with h | h | h
        · exact Or.inl h
        · exact absurd h hwac
        · exact Or.inr h
      have hlt_bc : freqLt wt (wt b0) (wt c0) ∨ freqLt wt (wt c0) (wt b0) := by
        rcases freqLt_trichotomy wt (wt b0) (wt c0) with h | h | h
        · exact Or.inl h
        · exact absurd h hwbc
        · exact Or.inr h
      rcases hlt_ab with hab | hba <;> rcases hlt_bc with hbc | hcb <;>
        rcases hlt_ac with hac | hca
      · exact ⟨a0, b0, c0, rfl, hab0, hbc0, hac0, hab, hbc, hsum0⟩
      · exact absurd (freqLt_trans wt hab hbc) (fun h => freqLt_irrefl wt _ (freqLt_trans wt h hca))
      · exact ⟨a0, c0, b0, by ext x; simp; tauto, hac0, hbc0.symm, hab0, hac, hcb,
          by abel_nf at hsum0 ⊢; exact hsum0⟩
      · exact ⟨c0, a0, b0, by ext x; simp; tauto, hac0.symm, hab0, hbc0.symm, hca, hab,
          by abel_nf at hsum0 ⊢; exact hsum0⟩
      · exact ⟨b0, a0, c0, by ext x; simp; tauto, hab0.symm, hac0, hbc0, hba, hac,
          by abel_nf at hsum0 ⊢; exact hsum0⟩
      · exact ⟨b0, c0, a0, by ext x; simp; tauto, hbc0, hac0.symm, hab0.symm, hbc, hca,
          by abel_nf at hsum0 ⊢; exact hsum0⟩
      · exact absurd (freqLt_trans wt hcb hba) (fun h => freqLt_irrefl wt _ (freqLt_trans wt h hac))
      · exact ⟨c0, b0, a0, by ext x; simp; tauto, hbc0.symm, hab0.symm, hac0.symm, hcb, hba,
          by abel_nf at hsum0 ⊢; exact hsum0⟩
    obtain ⟨u, v, z, hsetEq, huv, hvz, huz, hlt_uv, hlt_vz, hsum_uvz⟩ := hsort
    have hlt_uz : freqLt wt (wt u) (wt z) := freqLt_trans wt hlt_uv hlt_vz
    have hwuv : wt u ≠ wt v := fun h => freqLt_irrefl wt _ (h ▸ hlt_uv)
    have hwvz : wt v ≠ wt z := fun h => freqLt_irrefl wt _ (h ▸ hlt_vz)
    have hwuz : wt u ≠ wt z := fun h => freqLt_irrefl wt _ (h ▸ hlt_uz)
    rw [hsetEq]
    have hfilt_eq :
        (T1.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {u, v, z}) =
          {(z, u, v), (z, v, u), (v, u, z)} := by
      ext ⟨x, y, w'⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hT1, hEq⟩
        obtain ⟨_, hxy, hyw, hxw, _, hlt_yx, _, _⟩ := Finset.mem_filter.mp hT1
        have hx_mem : x ∈ ({u, v, z} : Finset V) := hEq ▸ (by simp)
        have hy_mem : y ∈ ({u, v, z} : Finset V) := hEq ▸ (by simp)
        have hw_mem : w' ∈ ({u, v, z} : Finset V) := hEq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem hw_mem
        have hxy_ne : x ≠ y := hxy.ne
        have hyw_ne : y ≠ w' := hyw.ne
        have hxw_ne : x ≠ w' := hxw.ne
        rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl <;>
          rcases hw_mem with rfl | rfl | rfl
        all_goals
          try exact (hxy_ne rfl).elim
          try exact (hyw_ne rfl).elim
          try exact (hxw_ne rfl).elim
        · exact (freqLt_irrefl wt _ (freqLt_trans wt hlt_uv hlt_yx)).elim
        · exact (freqLt_irrefl wt _ (freqLt_trans wt hlt_uz hlt_yx)).elim
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact (freqLt_irrefl wt _ (freqLt_trans wt hlt_vz hlt_yx)).elim
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz.symm, huv, hvz.symm,
            by abel_nf at hsum_uvz ⊢; exact hsum_uvz, hlt_uz, hwuv, hwvz⟩,
            by ext a; simp; tauto⟩
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz.symm, huv.symm, huz.symm,
            by abel_nf at hsum_uvz ⊢; exact hsum_uvz, hlt_vz, hwuv.symm, hwuz⟩,
            by ext a; simp; tauto⟩
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, huz, hvz,
            by abel_nf at hsum_uvz ⊢; exact hsum_uvz, hlt_uv, hwuz, hwvz.symm⟩,
            by ext a; simp; tauto⟩
    rw [hfilt_eq]
    have hne1 : (z, u, v) ≠ (z, v, u) := fun h => huv.ne (congrArg (fun p => p.2.1) h)
    have hne2 : (z, u, v) ≠ (v, u, z) := fun h => hvz.ne.symm (congrArg Prod.fst h)
    have hne3 : (z, v, u) ≠ (v, u, z) := fun h => hvz.ne.symm (congrArg Prod.fst h)
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  have hmaps : ∀ p ∈ T1, ({p.1, p.2.1, p.2.2} : Finset V) ∈ zeroTriType1 G wt := by
    intro ⟨x, y, z⟩ hp
    obtain ⟨_, hxy, hyz, hxz, hsum, hlt_yx, hyz_ne, hzw_ne⟩ := Finset.mem_filter.mp hp
    have hwx_ne : wt x ≠ wt y := fun h => freqLt_irrefl wt _ (h ▸ hlt_yx)
    refine Finset.mem_filter.mpr ⟨mem_zeroTriangleFinset_iff.mpr
      ⟨isThreeClique_iff.mpr ⟨x, y, z, hxy, hyz, hxz, rfl⟩,
        by rw [sum_triple_wt hxy.ne hxz.ne hyz.ne wt]; exact hsum⟩,
      card_image_triple_eq_three.mpr ⟨hwx_ne, hzw_ne.symm, hyz_ne⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Type-2 Exact Double-Counting Identity (`main.tex:511-523`)**:
Each unordered Type-2 zero-weight triangle `{a, b, c}` (`wt a = wt b = w ≠ 0`, `wt c = -2w`) is
counted exactly `2` times (`(a, b, c)` and `(b, a, c)`). -/
theorem countType2Alg_eq_two_mul {V W : Type*} [Fintype V]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : SimpleGraph V) (wt : V → W) :
    countType2Alg G wt = 2 * (zeroTriType2 G wt).card := by
  classical
  let T2 : Finset (V × V × V) :=
    Finset.univ.filter fun p : V × V × V =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2 ∧
      wt p.1 ≠ 0 ∧ wt p.2.1 = wt p.1 ∧ wt p.2.2 = -(wt p.1 + wt p.1)
  have halg_eq : countType2Alg G wt = T2.card := by
    have hterm : ∀ w ∈ (weightSet wt).erase 0,
        (inducedTripartite G (partX wt w) (partX wt w) (partX wt (-(w + w)))).triangleCount =
          (T2.filter fun p => wt p.1 = w).card := by
      intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      rw [TripartiteGraph.triangleCount_eq_card]
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1.1, p.2.2.1)) ?_ ?_ ?_
      · intro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ hm
        obtain ⟨_, hxy, hyz, hxz⟩ := Finset.mem_filter.mp hm
        have hwx : wt x = w := (Finset.mem_filter.mp hx).2
        have hwy : wt y = w := (Finset.mem_filter.mp hy).2
        have hwz : wt z = -(w + w) := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz, hxz,
          hwx.symm ▸ hw0, hwy.trans hwx.symm, hwx.symm ▸ hwz⟩, hwx⟩
      · intro ⟨⟨x1, _⟩, ⟨y1, _⟩, ⟨z1, _⟩⟩ _ ⟨⟨x2, _⟩, ⟨y2, _⟩, ⟨z2, _⟩⟩ _ heq
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨x, y, z⟩ hm
        obtain ⟨hT2, hwx⟩ := Finset.mem_filter.mp hm
        obtain ⟨_, hxy, hyz, hxz, _, hwy, hwz⟩ := Finset.mem_filter.mp hT2
        exact ⟨(⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩⟩,
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy.trans hwx⟩⟩,
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx ▸ hwz⟩⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz, hxz⟩, rfl⟩
    unfold countType2Alg
    rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp
        have hne0 : wt p.1 ≠ 0 := (Finset.mem_filter.mp hp).2.2.2.2.1
        exact ⟨wt p.1, ⟨hne0, Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩⟩, hp, rfl⟩
    · intro w1 _ w2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [halg_eq]
  have hmaps : ∀ p ∈ T2, ({p.1, p.2.1, p.2.2} : Finset V) ∈ zeroTriType2 G wt := by
    intro ⟨x, y, z⟩ hp
    obtain ⟨_, hxy, hyz, hxz, hw0, hwy, hwz⟩ := Finset.mem_filter.mp hp
    have hsum : wt x + wt y + wt z = 0 := by rw [hwy, hwz]; abel
    have hne_xz : wt x ≠ wt z := by
      intro h; rw [hwz] at h
      have h3 : wt x + wt x + wt x = 0 := by
        have : wt x + (wt x + wt x) = 0 := by
          calc wt x + (wt x + wt x) = -(wt x + wt x) + (wt x + wt x) := by rw [← h]
            _ = 0 := neg_add_cancel _
        rwa [add_assoc]
      rcases lt_trichotomy (wt x) 0 with hlt | heq | hgt
      · have : wt x + wt x + wt x < 0 + 0 + 0 := add_lt_add (add_lt_add hlt hlt) hlt
        rw [h3, add_zero, add_zero] at this; exact lt_irrefl _ this
      · exact hw0 heq
      · have : 0 + 0 + 0 < wt x + wt x + wt x := add_lt_add (add_lt_add hgt hgt) hgt
        rw [h3, add_zero, add_zero] at this; exact lt_irrefl _ this
    refine Finset.mem_filter.mpr ⟨mem_zeroTriangleFinset_iff.mpr
      ⟨isThreeClique_iff.mpr ⟨x, y, z, hxy, hyz, hxz, rfl⟩,
        by rw [sum_triple_wt hxy.ne hxz.ne hyz.ne wt]; exact hsum⟩, ?_⟩
    have himg : ({x, y, z} : Finset V).image wt = {wt x, wt z} := by
      simp [Finset.image_insert, hwy]
    dsimp only
    rw [himg, Finset.card_insert_of_notMem (by simp [hne_xz]), Finset.card_singleton]
  have hfib : ∀ s ∈ zeroTriType2 G wt,
      (T2.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = s).card = 2 := by
    intro s hs
    obtain ⟨hs0, hcard2⟩ := Finset.mem_filter.mp hs
    obtain ⟨hcl, hsum⟩ := mem_zeroTriangleFinset_iff.mp hs0
    obtain ⟨a0, b0, c0, hab0, hbc0, hac0, rfl⟩ := isThreeClique_iff.mp hcl
    have hsum0 : wt a0 + wt b0 + wt c0 = 0 := by
      rw [← sum_triple_wt hab0.ne hac0.ne hbc0.ne wt]; exact hsum
    have himg : ({a0, b0, c0} : Finset V).image wt = {wt a0, wt b0, wt c0} := by
      simp [Finset.image_insert]
    rw [himg] at hcard2
    have hpair : ∃ u v z : V, ({a0, b0, c0} : Finset V) = {u, v, z} ∧
        G.Adj u v ∧ G.Adj v z ∧ G.Adj u z ∧
        wt u ≠ 0 ∧ wt v = wt u ∧ wt z = -(wt u + wt u) ∧ wt z ≠ wt u := by
      have hall_ne : ¬(wt a0 = wt b0 ∧ wt b0 = wt c0) := by
        rintro ⟨h1, h2⟩
        rw [h1, h2] at hcard2; simp at hcard2
      have hnot_distinct : ¬(wt a0 ≠ wt b0 ∧ wt a0 ≠ wt c0 ∧ wt b0 ≠ wt c0) := by
        intro h
        have := card_image_triple_eq_three.mpr h
        rw [himg] at this; omega
      have hmk : ∀ u v z : V, ({a0, b0, c0} : Finset V) = {u, v, z} →
          G.Adj u v → G.Adj v z → G.Adj u z →
          wt u + wt v + wt z = 0 → wt v = wt u → wt z ≠ wt u →
          ∃ u' v' z' : V, ({a0, b0, c0} : Finset V) = {u', v', z'} ∧
            G.Adj u' v' ∧ G.Adj v' z' ∧ G.Adj u' z' ∧
            wt u' ≠ 0 ∧ wt v' = wt u' ∧ wt z' = -(wt u' + wt u') ∧ wt z' ≠ wt u' := by
        intro u v z hE h1 h2 h3 hs' hvu hzu
        have hwz : wt z = -(wt u + wt u) := by
          have : wt z + (wt u + wt u) = 0 := by rw [hvu] at hs'; abel_nf at hs' ⊢; exact hs'
          exact eq_neg_of_add_eq_zero_left this
        have hne0 : wt u ≠ 0 := by
          intro h0; rw [h0, add_zero, neg_zero] at hwz; exact hzu (hwz.trans h0.symm)
        exact ⟨u, v, z, hE, h1, h2, h3, hne0, hvu, hwz, hzu⟩
      by_cases h1 : wt a0 = wt b0
      · exact hmk a0 b0 c0 rfl hab0 hbc0 hac0 hsum0 h1.symm
          (fun h => hall_ne ⟨h1, h1.symm.trans h.symm⟩)
      · by_cases h2 : wt a0 = wt c0
        · exact hmk a0 c0 b0 (by ext x; simp; tauto) hac0 hbc0.symm hab0
            (by abel_nf at hsum0 ⊢; exact hsum0) h2.symm (fun h => h1 h.symm)
        · have h3 : wt b0 = wt c0 := by
            by_contra h3; exact hnot_distinct ⟨h1, h2, h3⟩
          exact hmk b0 c0 a0 (by ext x; simp; tauto) hbc0 hac0.symm hab0.symm
            (by abel_nf at hsum0 ⊢; exact hsum0) h3.symm h1
    obtain ⟨u, v, z, hE, huv, hvz, huz, hu0, hvu, hzu, hzne⟩ := hpair
    rw [hE]
    have hfilt_eq :
        (T2.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {u, v, z}) =
          {(u, v, z), (v, u, z)} := by
      ext ⟨x, y, w'⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hT2, hEq⟩
        obtain ⟨_, hxy, hyw, hxw, _, hwy, _⟩ := Finset.mem_filter.mp hT2
        have hx_m : x ∈ ({u, v, z} : Finset V) := hEq ▸ (by simp)
        have hy_m : y ∈ ({u, v, z} : Finset V) := hEq ▸ (by simp)
        have hw_m : w' ∈ ({u, v, z} : Finset V) := hEq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_m hy_m hw_m
        have hxy_ne : x ≠ y := hxy.ne
        have hyw_ne : y ≠ w' := hyw.ne
        have hxw_ne : x ≠ w' := hxw.ne
        rcases hx_m with rfl | rfl | rfl <;> rcases hy_m with rfl | rfl | rfl <;>
          rcases hw_m with rfl | rfl | rfl
        all_goals
          try exact (hxy_ne rfl).elim
          try exact (hyw_ne rfl).elim
          try exact (hxw_ne rfl).elim
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact absurd hwy hzne
        · exact Or.inr ⟨rfl, rfl, rfl⟩
        · exact absurd (hwy.trans hvu) hzne
        · exact absurd hwy.symm hzne
        · exact absurd (hvu.symm.trans hwy).symm hzne
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvz, huz, hu0, hvu, hzu⟩, rfl⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, huz, hvz,
            hvu.symm ▸ hu0, hvu.symm, hvu.symm ▸ hzu⟩, by ext a; simp; tauto⟩
    rw [hfilt_eq, Finset.card_insert_of_notMem (by simp [huv.ne]), Finset.card_singleton]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Type-3 Exact 6-Fold Counting Identity (`main.tex:510-511`)**:
Each unordered Type-3 zero-weight triangle (all three weights `0`) is counted `3! = 6` times. -/
theorem countType3Alg_eq_six_mul {V W : Type*} [Fintype V]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : SimpleGraph V) (wt : V → W) :
    countType3Alg G wt = 6 * (zeroTriType3 G wt).card := by
  classical
  let T3 : Finset (V × V × V) :=
    Finset.univ.filter fun p : V × V × V =>
      G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2 ∧
      wt p.1 = 0 ∧ wt p.2.1 = 0 ∧ wt p.2.2 = 0
  have halg_eq : countType3Alg G wt = T3.card := by
    unfold countType3Alg
    rw [TripartiteGraph.triangleCount_eq_card]
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1.1, p.2.2.1)) ?_ ?_ ?_
    · intro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ hm
      obtain ⟨_, hxy, hyz, hxz⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz, hxz,
        (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2⟩
    · intro ⟨⟨x1, _⟩, ⟨y1, _⟩, ⟨z1, _⟩⟩ _ ⟨⟨x2, _⟩, ⟨y2, _⟩, ⟨z2, _⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
    · intro ⟨x, y, z⟩ hm
      obtain ⟨_, hxy, hyz, hxz, hwx, hwy, hwz⟩ := Finset.mem_filter.mp hm
      exact ⟨(⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩⟩,
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy⟩⟩,
        ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hyz, hxz⟩, rfl⟩
  rw [halg_eq]
  have hmaps : ∀ p ∈ T3, ({p.1, p.2.1, p.2.2} : Finset V) ∈ zeroTriType3 G wt := by
    intro ⟨x, y, z⟩ hp
    obtain ⟨_, hxy, hyz, hxz, hwx, hwy, hwz⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨mem_zeroTriangleFinset_iff.mpr
      ⟨isThreeClique_iff.mpr ⟨x, y, z, hxy, hyz, hxz, rfl⟩,
        by rw [sum_triple_wt hxy.ne hxz.ne hyz.ne wt, hwx, hwy, hwz]; simp⟩, ?_⟩
    simp [Finset.image_insert, hwx, hwy, hwz]
  have hfib : ∀ s ∈ zeroTriType3 G wt,
      (T3.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = s).card = 6 := by
    intro s hs
    obtain ⟨hs0, hcard1⟩ := Finset.mem_filter.mp hs
    obtain ⟨hcl, hsum⟩ := mem_zeroTriangleFinset_iff.mp hs0
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := isThreeClique_iff.mp hcl
    have hsum0 : wt a + wt b + wt c = 0 := by
      rw [← sum_triple_wt hab.ne hac.ne hbc.ne wt]; exact hsum
    have himg : ({a, b, c} : Finset V).image wt = {wt a, wt b, wt c} := by
      simp [Finset.image_insert]
    rw [himg] at hcard1
    have hwa_wb : wt a = wt b := by
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hcard1
      have h1 : wt a ∈ ({w0} : Finset W) := hw0 ▸ (by simp)
      have h2 : wt b ∈ ({w0} : Finset W) := hw0 ▸ (by simp)
      simp only [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
    have hwa_wc : wt a = wt c := by
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hcard1
      have h1 : wt a ∈ ({w0} : Finset W) := hw0 ▸ (by simp)
      have h2 : wt c ∈ ({w0} : Finset W) := hw0 ▸ (by simp)
      simp only [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
    have hwa0 : wt a = 0 := by
      rw [← hwa_wb, ← hwa_wc] at hsum0
      rcases lt_trichotomy (wt a) 0 with hlt | heq | hgt
      · have : wt a + wt a + wt a < 0 + 0 + 0 := add_lt_add (add_lt_add hlt hlt) hlt
        rw [hsum0, add_zero, add_zero] at this; exact (lt_irrefl _ this).elim
      · exact heq
      · have : 0 + 0 + 0 < wt a + wt a + wt a := add_lt_add (add_lt_add hgt hgt) hgt
        rw [hsum0, add_zero, add_zero] at this; exact (lt_irrefl _ this).elim
    have hwb0 : wt b = 0 := hwa_wb.symm.trans hwa0
    have hwc0 : wt c = 0 := hwa_wc.symm.trans hwa0
    have hfilt_eq :
        (T3.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) =
          {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hT3, hEq⟩
        obtain ⟨_, hxy, hyz, hxz, _, _, _⟩ := Finset.mem_filter.mp hT3
        have hx_m : x ∈ ({a, b, c} : Finset V) := hEq ▸ (by simp)
        have hy_m : y ∈ ({a, b, c} : Finset V) := hEq ▸ (by simp)
        have hz_m : z ∈ ({a, b, c} : Finset V) := hEq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_m hy_m hz_m
        have hxy_ne : x ≠ y := hxy.ne
        have hyz_ne : y ≠ z := hyz.ne
        have hxz_ne : x ≠ z := hxz.ne
        rcases hx_m with rfl | rfl | rfl <;> rcases hy_m with rfl | rfl | rfl <;>
          rcases hz_m with rfl | rfl | rfl
        all_goals
          try exact (hxy_ne rfl).elim
          try exact (hyz_ne rfl).elim
          try exact (hxz_ne rfl).elim
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc, hac, hwa0, hwb0, hwc0⟩, rfl⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hbc.symm, hab, hwa0, hwc0, hwb0⟩,
            by ext u; simp; tauto⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm, hac, hbc, hwb0, hwa0, hwc0⟩,
            by ext u; simp; tauto⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hac.symm, hab.symm,
            hwb0, hwc0, hwa0⟩, by ext u; simp; tauto⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm, hab, hbc.symm,
            hwc0, hwa0, hwb0⟩, by ext u; simp; tauto⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.symm, hab.symm, hac.symm,
            hwc0, hwb0, hwa0⟩, by ext u; simp; tauto⟩
    rw [hfilt_eq]
    have hab_ne : a ≠ b := hab.ne
    have hac_ne : a ≠ c := hac.ne
    have hbc_ne : b ≠ c := hbc.ne
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, hbc_ne]),
      Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, hbc_ne]),
      Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, hbc_ne, hbc_ne.symm]),
      Finset.card_insert_of_notMem (by simp [hab_ne, hbc_ne, hbc_ne.symm]),
      Finset.card_insert_of_notMem (by simp [hab_ne]),
      Finset.card_singleton]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Section 4 — Counting Weighted Triangles (Exact Formula, `main.tex:501-525`)**:
The exact number of unordered zero-weight triangles equals `c₁ / 3 + c₂ / 2 + c₃ / 6`. -/
theorem counting_nwt_exact {V W : Type*} [Fintype V]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (G : SimpleGraph V) (wt : V → W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt) :
    zeroTriangleCount G wt =
      countType1Alg G wt order / 3 + countType2Alg G wt / 2 + countType3Alg G wt / 6 := by
  rw [zeroTriangleCount_partition G wt,
    countType1Alg_eq_three_mul G wt order horder_nodup horder_mem,
    countType2Alg_eq_two_mul G wt,
    countType3Alg_eq_six_mul G wt]
  omega

/-- **Section 4 — Counting Weighted Triangles (Runtime Bound, `main.tex:504, 511, 520-523`)**:
Under Assumption 2 (`IsMMMonotone MM`) and `1 ≤ MM 1`, the combined matrix-multiplication cost of
counting Type-1, Type-2, and Type-3 zero-weight triangles is at most `8 * MM(n)` (`= O(MM(n))`). -/
theorem counting_nwt_cost_le {V W : Type*} [Fintype V]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (wt : V → W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt)
    (MM : ℕ → ℕ) (hMM : IsMMMonotone MM) (hMM1 : 1 ≤ MM 1) (hV : 1 ≤ Fintype.card V) :
    let n := Fintype.card V
    let cost1 := ∑ w ∈ weightSet wt,
      (n + ((strictGreedyWeightParts wt order w).map fun P =>
        2 * ((partZ wt w P 0).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum)
    let cost2 := ∑ w ∈ (weightSet wt).erase 0,
      ((partX wt (-(w + w))).card / weightFreq wt w + 1) * MM (weightFreq wt w)
    let cost3 := if (partX wt 0).card = 0 then 0 else MM (partX wt 0).card
    cost1 + cost2 + cost3 ≤ 8 * MM n := by
  classical
  intro n cost1 cost2 cost3
  have hn_eq : n = Fintype.card V := rfl
  have hcost1 : cost1 ≤ 5 * MM n := by
    have hlin : ∑ _w ∈ weightSet wt, n ≤ MM n := by
      rw [Finset.sum_const, smul_eq_mul]
      have hcardW : (weightSet wt).card ≤ n := Finset.card_image_le.trans_eq Finset.card_univ
      calc (weightSet wt).card * n ≤ n * n := Nat.mul_le_mul_right n hcardW
        _ = n ^ 2 := (sq n).symm
        _ ≤ MM n := hMM.sq_le hMM1 hV
    have hper : ∀ w ∈ weightSet wt,
        ((strictGreedyWeightParts wt order w).map fun P =>
          2 * ((partZ wt w P 0).card / weightFreq wt w + 1)).sum ≤
        4 * (n / weightFreq wt w) := by
      intro w hw
      have hf_pos : 0 < weightFreq wt w := weightFreq_pos_of_mem hw
      have hf_le : weightFreq wt w ≤ n := weightFreq_le_card wt w
      have hlight_props : ∀ p ∈ strictLightWeightPairs wt order w,
          1 ≤ p.2 ∧ p.2 ≤ weightFreq wt w := by
        intro p hp
        unfold strictLightWeightPairs at hp
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hp
        obtain ⟨hw'_ord, hw'_lt⟩ := List.mem_filter.mp hw'
        exact ⟨weightFreq_pos_of_mem ((horder_mem w').mp hw'_ord),
          freqLt_le_freq (of_decide_eq_true hw'_lt)⟩
      have hsum_le : pairFreqSum (strictLightWeightPairs wt order w) ≤ n := by
        unfold strictLightWeightPairs
        rw [pairFreqSum_map_pair]
        have hnd := horder_nodup.filter (fun w' => decide (freqLt wt w' w))
        rw [← List.sum_toFinset _ hnd]
        calc ∑ w' ∈ (order.filter fun w' => decide (freqLt wt w' w)).toFinset, weightFreq wt w'
          _ ≤ ∑ w' ∈ weightSet wt, weightFreq wt w' :=
              Finset.sum_le_sum_of_subset fun w' hw' =>
                (horder_mem w').mp (List.mem_filter.mp (List.mem_toFinset.mp hw')).1
          _ = n := sum_weightFreq wt
      have hlen_mul : (strictGreedyWeightParts wt order w).length * weightFreq wt w ≤ n := by
        simp only [strictGreedyWeightParts, List.length_map]
        by_cases h2 :
            2 ≤ (greedyPartition (weightFreq wt w) (strictLightWeightPairs wt order w)).length
        · have hge_f : weightFreq wt w ≤ pairFreqSum (strictLightWeightPairs wt order w) := by
            have h0 := (greedyPartition_nonlast_and_adj_gt (weightFreq wt w)
              (strictLightWeightPairs wt order w) hlight_props 0 (by omega)).1
            have hle_sum : pairFreqSum ((greedyPartition (weightFreq wt w)
                (strictLightWeightPairs wt order w))[0]'(by omega)) ≤
                pairFreqSum (strictLightWeightPairs wt order w) := by
              rw [← greedyPartition_sum_eq (weightFreq wt w) (strictLightWeightPairs wt order w)]
              exact List.single_le_sum (fun x _ => Nat.zero_le x) _
                (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
            omega
          exact (greedyPartition_length_mul_le _ _ hlight_props hge_f).trans hsum_le
        · have hle1 :
              (greedyPartition (weightFreq wt w) (strictLightWeightPairs wt order w)).length ≤
                1 := by
            omega
          calc (greedyPartition (weightFreq wt w) (strictLightWeightPairs wt order w)).length *
                weightFreq wt w
            _ ≤ 1 * weightFreq wt w := Nat.mul_le_mul_right _ hle1
            _ = weightFreq wt w := Nat.one_mul _
            _ ≤ n := hf_le
      have hpw := strictGreedyWeightParts_pairwise_disjoint wt order horder_nodup w
      have hsumZ : ((strictGreedyWeightParts wt order w).map fun P => (partZ wt w P 0).card).sum ≤
          n := sum_card_partZ_le wt w 0 (strictGreedyWeightParts wt order w) hpw
      have hlen_le : (strictGreedyWeightParts wt order w).length ≤ n / weightFreq wt w :=
        (Nat.le_div_iff_mul_le hf_pos).mpr hlen_mul
      have hsum_div : ∀ (Ls : List (Finset W)),
          (Ls.map fun P => (partZ wt w P 0).card / weightFreq wt w).sum ≤
            (Ls.map fun P => (partZ wt w P 0).card).sum / weightFreq wt w := by
        intro Ls
        induction Ls with
        | nil => simp
        | cons P Ps ih =>
          simp only [List.map_cons, List.sum_cons]
          have hda : (partZ wt w P 0).card / weightFreq wt w +
              (Ps.map fun Q => (partZ wt w Q 0).card).sum / weightFreq wt w ≤
              ((partZ wt w P 0).card + (Ps.map fun Q => (partZ wt w Q 0).card).sum) /
                weightFreq wt w := Nat.div_add_div_le_add_div
          omega
      have hsplit : ∀ (Ls : List (Finset W)),
          (Ls.map fun P => 2 * ((partZ wt w P 0).card / weightFreq wt w + 1)).sum =
            2 * (Ls.map fun P => (partZ wt w P 0).card / weightFreq wt w).sum + 2 * Ls.length := by
        intro Ls
        induction Ls with
        | nil => simp
        | cons P Ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
      rw [hsplit]
      have h1 : ((strictGreedyWeightParts wt order w).map fun P =>
          (partZ wt w P 0).card / weightFreq wt w).sum ≤ n / weightFreq wt w :=
        (hsum_div _).trans (Nat.div_le_div_right hsumZ)
      omega
    have hmul_sum : ∀ (w : W) (Ls : List (Finset W)),
        (Ls.map fun P => 2 * ((partZ wt w P 0).card / weightFreq wt w + 1) *
          MM (weightFreq wt w)).sum =
        (Ls.map fun P => 2 * ((partZ wt w P 0).card / weightFreq wt w + 1)).sum *
          MM (weightFreq wt w) := by
      intro w Ls
      induction Ls with
      | nil => simp
      | cons P Ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hmm_mul :
        (∑ w ∈ weightSet wt, ((strictGreedyWeightParts wt order w).map fun P =>
          2 * ((partZ wt w P 0).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum) * n ≤
        4 * MM n * n := by
      rw [Finset.sum_mul]
      calc ∑ w ∈ weightSet wt,
              ((strictGreedyWeightParts wt order w).map fun P =>
                2 * ((partZ wt w P 0).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum * n
        _ ≤ ∑ w ∈ weightSet wt, 4 * weightFreq wt w * MM n := by
            refine Finset.sum_le_sum fun w hw => ?_
            rw [hmul_sum]
            have hcalls := hper w hw
            have hmono := hMM.natDiv_mul_le (weightFreq_pos_of_mem hw) (weightFreq_le_card wt w)
            calc ((strictGreedyWeightParts wt order w).map fun P =>
                    2 * ((partZ wt w P 0).card / weightFreq wt w + 1)).sum *
                    MM (weightFreq wt w) * n
              _ ≤ 4 * (n / weightFreq wt w) * MM (weightFreq wt w) * n := by gcongr
              _ = 4 * ((n / weightFreq wt w) * MM (weightFreq wt w) * n) := by ring
              _ ≤ 4 * (weightFreq wt w * MM n) := Nat.mul_le_mul_left 4 hmono
              _ = 4 * weightFreq wt w * MM n := by ring
        _ = 4 * (∑ w ∈ weightSet wt, weightFreq wt w) * MM n := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = 4 * MM n * n := by rw [sum_weightFreq wt]; ring
    have hmm := Nat.le_of_mul_le_mul_right hmm_mul (by omega)
    dsimp only [cost1]
    rw [Finset.sum_add_distrib]; omega
  have hcost2 : cost2 ≤ 2 * MM n := by
    have hsumZ2 : ∑ w ∈ (weightSet wt).erase 0, (partX wt (-(w + w))).card ≤ n := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_univ _
      · intro w1 _ w2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 : wt v = -(w1 + w1) := (Finset.mem_filter.mp hv1).2
        have h2 : wt v = -(w2 + w2) := (Finset.mem_filter.mp hv2).2
        exact hne (neg_two_mul_injective (h1.symm.trans h2))
    have hmul2 : cost2 * n ^ 2 ≤ 2 * MM n * n ^ 2 := by
      dsimp only [cost2]
      rw [Finset.sum_mul]
      have hterm2 : ∀ w ∈ (weightSet wt).erase 0,
          ((partX wt (-(w + w))).card / weightFreq wt w + 1) * MM (weightFreq wt w) * n ^ 2 ≤
          ((partX wt (-(w + w))).card + weightFreq wt w) * n * MM n := by
        intro w hw
        have hwW : w ∈ weightSet wt := Finset.mem_of_mem_erase hw
        have hf_pos : 1 ≤ weightFreq wt w := weightFreq_pos_of_mem hwW
        have hf_le : weightFreq wt w ≤ n := weightFreq_le_card wt w
        have hmono : MM (weightFreq wt w) * n ^ 2 ≤ MM n * (weightFreq wt w) ^ 2 :=
          isMMMonotone_iff_nat.mp hMM hf_pos hf_le
        have hdiv : ((partX wt (-(w + w))).card / weightFreq wt w) * weightFreq wt w ≤
            (partX wt (-(w + w))).card := Nat.div_mul_le_self _ _
        calc ((partX wt (-(w + w))).card / weightFreq wt w + 1) * MM (weightFreq wt w) * n ^ 2
          _ = ((partX wt (-(w + w))).card / weightFreq wt w + 1) * (MM (weightFreq wt w) * n ^ 2) :=
              by ring
          _ ≤ ((partX wt (-(w + w))).card / weightFreq wt w + 1) *
                (MM n * (weightFreq wt w) ^ 2) := Nat.mul_le_mul_left _ hmono
          _ = (((partX wt (-(w + w))).card / weightFreq wt w) * weightFreq wt w + weightFreq wt w) *
                weightFreq wt w * MM n := by ring
          _ ≤ ((partX wt (-(w + w))).card + weightFreq wt w) * n * MM n := by gcongr
      calc ∑ w ∈ (weightSet wt).erase 0,
              ((partX wt (-(w + w))).card / weightFreq wt w + 1) * MM (weightFreq wt w) * n ^ 2
        _ ≤ ∑ w ∈ (weightSet wt).erase 0,
              ((partX wt (-(w + w))).card + weightFreq wt w) * n * MM n := Finset.sum_le_sum hterm2
        _ = ((∑ w ∈ (weightSet wt).erase 0, (partX wt (-(w + w))).card) +
              (∑ w ∈ (weightSet wt).erase 0, weightFreq wt w)) * n * MM n := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib]
        _ ≤ (n + n) * n * MM n := by
            have hwf : ∑ w ∈ (weightSet wt).erase 0, weightFreq wt w ≤ n :=
              (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans_eq (sum_weightFreq wt)
            gcongr
        _ = 2 * MM n * n ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul2 (by positivity)
  have hcost3 : cost3 ≤ MM n := by
    dsimp only [cost3]
    split_ifs with h0
    · exact Nat.zero_le _
    · exact hMM.mono (by omega) (weightFreq_le_card wt 0)
  omega

/-- Concrete non-vacuity witness for Section 4 Counting Weighted Triangles on `K₇` with weights
`[0, 0, 0, 1, 1, -1, -2]`, containing all three zero-weight triangle types simultaneously:
Type 1 (`{0, 3, 5}`), Type 2 (`{3, 4, 6}`), and Type 3 (`{0, 1, 2}`). -/
theorem counting_nwt_witness :
    let G : SimpleGraph (Fin 7) := ⊤
    let wt : Fin 7 → ℤ := ![0, 0, 0, 1, 1, -1, -2]
    let order : List ℤ := [-2, -1, 0, 1]
    0 < (zeroTriType1 G wt).card ∧
    0 < (zeroTriType2 G wt).card ∧
    0 < (zeroTriType3 G wt).card ∧
    zeroTriangleCount G wt =
      countType1Alg G wt order / 3 + countType2Alg G wt / 2 + countType3Alg G wt / 6 := by
  classical
  intro G wt order
  have hmem : ∀ w' : ℤ, w' ∈ order ↔ w' ∈ weightSet wt := by
    intro w'
    rw [mem_weightSet]
    simp only [order, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨6, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [wt]
  refine ⟨?_, ?_, ?_, counting_nwt_exact G wt order (by decide) hmem⟩
  · refine Finset.card_pos.mpr ⟨{(0 : Fin 7), 3, 5}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine mem_zeroTriangleFinset_iff.mpr
        ⟨isThreeClique_iff.mpr ⟨0, 3, 5, by decide, by decide, by decide, rfl⟩, ?_⟩
      rw [sum_triple_wt (by decide) (by decide) (by decide) wt]; decide
    · exact card_image_triple_eq_three.mpr ⟨by decide, by decide, by decide⟩
  · refine Finset.card_pos.mpr ⟨{(3 : Fin 7), 4, 6}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine mem_zeroTriangleFinset_iff.mpr
        ⟨isThreeClique_iff.mpr ⟨3, 4, 6, by decide, by decide, by decide, rfl⟩, ?_⟩
      rw [sum_triple_wt (by decide) (by decide) (by decide) wt]; decide
    · have himg : ({(3 : Fin 7), 4, 6} : Finset (Fin 7)).image wt = {1, -2} := by
        ext x; simp [wt]
      rw [himg]; decide
  · refine Finset.card_pos.mpr ⟨{(0 : Fin 7), 1, 2}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine mem_zeroTriangleFinset_iff.mpr
        ⟨isThreeClique_iff.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩, ?_⟩
      rw [sum_triple_wt (by decide) (by decide) (by decide) wt]; decide
    · have himg : ({(0 : Fin 7), 1, 2} : Finset (Fin 7)).image wt = {0} := by
        ext x; simp [wt]
      rw [himg]; decide

end Papers.arxiv_2605_08588
