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
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Extensions (Part 2): Larger Subgraph Patterns and Sparse Graphs

Formalizes the last two extensions from Section 4 ("Additional Remarks", `main.tex:527-539`) of
Shyan Akmal and Nick Fischer, *Node-Weighted Triangles: Faster and Simpler* (`arXiv:2605.08588`):

* **Larger Subgraph Patterns (`main.tex:527-532`)**: `tripartite_nwt_correct_and_cost`,
  `hasZeroWeightSubgraph_iff_blowup`, and `pattern_nwt_cost_le` reduce zero-weight `k`-vertex
  `H`-detection (`k ≥ 3`) to `n^{k % 3}` balanced tripartite `NWT` instances on `n^{k / 3}`
  vertices per part, with total cost `≤ 10 * n^{k % 3} * MM(n^{k / 3})`.
* **Sparse Graphs (`main.tex:534-539`)**: `sparse_nwt_decomp`, `sparse_nwt_cost_le`,
  `sparse_nwt_exponent_bound`, and `sparse_nwt_omega_two` establish the [AYZ1997]/[CL2009]
  degree-threshold reduction in `O(m * Δ + MM(2m/Δ))`, achieving `O(m^{2ω/(ω+1)})` whenever
  `MM(n) = O(n^ω)` (`ω ≥ 2`), and `O(m^{4/3})` when `ω = 2`.
-/

public section

namespace Papers.arxiv_2605_08588

open Finset

/-! ### 1. Larger Subgraph Patterns (Section 4, `main.tex:527-532`) -/

private theorem tripartite_half_cost_le {X Y Z W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup W] [DecidableEq W]
    (wtX : X → W) (wtY : Y → W) (wtZ : Z → W)
    (ordY : List W) (hnd : ordY.Nodup) (hmem : ∀ w', w' ∈ ordY ↔ w' ∈ weightSet wtY)
    (m : ℕ) (hm : 1 ≤ m) (hX : Fintype.card X = m) (hY : Fintype.card Y = m)
    (hZ : Fintype.card Z = m)
    (MM : ℕ → ℕ) (hMM : IsMMMonotone MM) (hMM1 : 1 ≤ MM 1) :
    ∑ w ∈ weightSet wtX,
      (m + (((greedyPartition (weightFreq wtX w)
        ((ordY.filter fun w' => decide (weightFreq wtY w' ≤ weightFreq wtX w)).map
          fun w' => (w', weightFreq wtY w'))).map fun P => (P.map Prod.fst).toFinset).map fun P =>
          2 * ((partZ wtZ w P 0).card / weightFreq wtX w + 1) * MM (weightFreq wtX w)).sum) ≤
      5 * MM m := by
  have hlin : ∑ _w ∈ weightSet wtX, m ≤ MM m := by
    rw [Finset.sum_const, smul_eq_mul]
    have hc : (weightSet wtX).card ≤ m := hX ▸ Finset.card_image_le.trans_eq Finset.card_univ
    calc (weightSet wtX).card * m ≤ m * m := Nat.mul_le_mul_right m hc
      _ = m ^ 2 := (sq m).symm
      _ ≤ MM m := hMM.sq_le hMM1 hm
  have hper : ∀ w ∈ weightSet wtX,
      (((greedyPartition (weightFreq wtX w)
        ((ordY.filter fun w' => decide (weightFreq wtY w' ≤ weightFreq wtX w)).map
          fun w' => (w', weightFreq wtY w'))).map fun P => (P.map Prod.fst).toFinset).map fun P =>
          2 * ((partZ wtZ w P 0).card / weightFreq wtX w + 1)).sum ≤
      4 * (m / weightFreq wtX w) := by
    intro w hw
    set f := weightFreq wtX w
    set xs := (ordY.filter fun w' => decide (weightFreq wtY w' ≤ f)).map
      fun w' => (w', weightFreq wtY w')
    set Ps := (greedyPartition f xs).map fun P => (P.map Prod.fst).toFinset
    have hf_pos : 0 < f := weightFreq_pos_of_mem hw
    have hf_le : f ≤ m := hX ▸ weightFreq_le_card wtX w
    have hxs_nd : (xs.map Prod.fst).Nodup := by
      dsimp only [xs]; rw [List.map_map]
      have hc : (Prod.fst ∘ fun x => (x, weightFreq wtY x)) = id := rfl
      rw [hc, List.map_id]; exact hnd.filter _
    have hxs_props : ∀ p ∈ xs, 1 ≤ p.2 ∧ p.2 ≤ f := by
      intro p hp
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hw'
      exact ⟨weightFreq_pos_of_mem ((hmem w').mp h1), of_decide_eq_true h2⟩
    have hsum_le : pairFreqSum xs ≤ m := by
      dsimp only [xs]
      rw [pairFreqSum_map_pair, ← List.sum_toFinset _ (hnd.filter _)]
      calc ∑ w' ∈ (ordY.filter fun w' => decide (weightFreq wtY w' ≤ f)).toFinset,
            weightFreq wtY w'
        _ ≤ ∑ w' ∈ weightSet wtY, weightFreq wtY w' :=
            Finset.sum_le_sum_of_subset fun w' hw' =>
              (hmem w').mp (List.mem_filter.mp (List.mem_toFinset.mp hw')).1
        _ = m := hY ▸ sum_weightFreq wtY
    have hlen_mul : Ps.length * f ≤ m := by
      simp only [Ps, List.length_map]
      by_cases h2 : 2 ≤ (greedyPartition f xs).length
      · have hge_f : f ≤ pairFreqSum xs := by
          have h0 := (greedyPartition_nonlast_and_adj_gt f xs hxs_props 0 (by omega)).1
          have hle := List.single_le_sum (fun x _ => Nat.zero_le x)
            (pairFreqSum ((greedyPartition f xs)[0]'(by omega)))
            (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
          rw [greedyPartition_sum_eq] at hle; omega
        exact (greedyPartition_length_mul_le f xs hxs_props hge_f).trans hsum_le
      · have hle1 : (greedyPartition f xs).length ≤ 1 := by omega
        calc (greedyPartition f xs).length * f ≤ 1 * f := Nat.mul_le_mul_right f hle1
          _ = f := Nat.one_mul f
          _ ≤ m := hf_le
    have hpw : Ps.Pairwise Disjoint := by
      have hflat : ((greedyPartition f xs).map (List.map Prod.fst)).flatten.Nodup := by
        rw [← List.map_flatten, greedyPartition_flatten]; exact hxs_nd
      have haux : ∀ (Ls : List (List W)), Ls.flatten.Nodup →
          (Ls.map List.toFinset).Pairwise Disjoint := by
        intro Ls hL
        induction Ls with
        | nil => simp
        | cons U Us ih =>
          rw [List.flatten_cons, List.nodup_append] at hL
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun V' hV' => ?_, ih hL.2.1⟩
          obtain ⟨V'', hV'', rfl⟩ := List.mem_map.mp hV'
          rw [Finset.disjoint_left]
          intro u huU huV
          exact hL.2.2 u (List.mem_toFinset.mp huU) u
            (List.mem_flatten.mpr ⟨V'', hV'', List.mem_toFinset.mp huV⟩) rfl
      have hm' : Ps = ((greedyPartition f xs).map (List.map Prod.fst)).map List.toFinset := by
        simp [Ps]
      rw [hm']; exact haux _ hflat
    have hsumZ : (Ps.map fun P => (partZ wtZ w P 0).card).sum ≤ m :=
      hZ ▸ sum_card_partZ_le wtZ w 0 Ps hpw
    have hlen_le : Ps.length ≤ m / f := (Nat.le_div_iff_mul_le hf_pos).mpr hlen_mul
    have hsum_div : ∀ (Ls : List (Finset W)),
        (Ls.map fun P => (partZ wtZ w P 0).card / f).sum ≤
          (Ls.map fun P => (partZ wtZ w P 0).card).sum / f := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons P Qs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hda : (partZ wtZ w P 0).card / f + (Qs.map fun Q => (partZ wtZ w Q 0).card).sum / f ≤
            ((partZ wtZ w P 0).card + (Qs.map fun Q => (partZ wtZ w Q 0).card).sum) / f :=
          Nat.div_add_div_le_add_div
        omega
    have hsplit : ∀ (Ls : List (Finset W)),
        (Ls.map fun P => 2 * ((partZ wtZ w P 0).card / f + 1)).sum =
          2 * (Ls.map fun P => (partZ wtZ w P 0).card / f).sum + 2 * Ls.length := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons P Qs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hsplit]
    have h1 := (hsum_div Ps).trans (Nat.div_le_div_right hsumZ)
    omega
  have hmul_sum : ∀ (f : ℕ) (w : W) (Ls : List (Finset W)),
      (Ls.map fun P => 2 * ((partZ wtZ w P 0).card / f + 1) * MM f).sum =
      (Ls.map fun P => 2 * ((partZ wtZ w P 0).card / f + 1)).sum * MM f := by
    intro f w Ls
    induction Ls with
    | nil => simp
    | cons P Qs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hmm_mul :
      (∑ w ∈ weightSet wtX, (((greedyPartition (weightFreq wtX w)
        ((ordY.filter fun w' => decide (weightFreq wtY w' ≤ weightFreq wtX w)).map
          fun w' => (w', weightFreq wtY w'))).map fun P => (P.map Prod.fst).toFinset).map fun P =>
          2 * ((partZ wtZ w P 0).card / weightFreq wtX w + 1) * MM (weightFreq wtX w)).sum) * m ≤
      4 * MM m * m := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ w ∈ weightSet wtX, 4 * weightFreq wtX w * MM m := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [hmul_sum]
          have hcalls := hper w hw
          have hmono := hMM.natDiv_mul_le (weightFreq_pos_of_mem hw)
            (hX ▸ weightFreq_le_card wtX w)
          calc _ ≤ 4 * (m / weightFreq wtX w) * MM (weightFreq wtX w) * m := by gcongr
            _ = 4 * ((m / weightFreq wtX w) * MM (weightFreq wtX w) * m) := by ring
            _ ≤ 4 * (weightFreq wtX w * MM m) := Nat.mul_le_mul_left 4 hmono
            _ = 4 * weightFreq wtX w * MM m := by ring
      _ = 4 * (∑ w ∈ weightSet wtX, weightFreq wtX w) * MM m := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 4 * MM m * m := by rw [sum_weightFreq wtX, hX]; ring
  have hmm := Nat.le_of_mul_le_mul_right hmm_mul (by omega)
  rw [Finset.sum_add_distrib]; omega

/-- **Balanced Tripartite NWT Algorithm**:
On any tripartite graph `H` on `(A, B, C)` with `|A| = |B| = |C| = m`, running Akmal–Fischer's
greedy-partition algorithm in two orientations (`A`-heavy and `B`-heavy) decides
`H.HasZeroTriangle wtA wtB wtC` in `≤ 10 * MM(m)` total cost under `IsMMMonotone MM`. -/
theorem tripartite_nwt_correct_and_cost {A B C W : Type*}
    [Fintype A] [Fintype B] [Fintype C] [AddCommGroup W] [DecidableEq W]
    (H : TripartiteGraph A B C) (wtA : A → W) (wtB : B → W) (wtC : C → W)
    (ordB : List W) (hordB_nd : ordB.Nodup) (hordB_mem : ∀ w', w' ∈ ordB ↔ w' ∈ weightSet wtB)
    (ordA : List W) (hordA_nd : ordA.Nodup) (hordA_mem : ∀ w', w' ∈ ordA ↔ w' ∈ weightSet wtA)
    (m : ℕ) (hm : 1 ≤ m) (hA : Fintype.card A = m) (hB : Fintype.card B = m)
    (hC : Fintype.card C = m)
    (MM : ℕ → ℕ) (hMM : IsMMMonotone MM) (hMM1 : 1 ≤ MM 1) :
    let partsB (w : W) :=
      (greedyPartition (weightFreq wtA w)
        ((ordB.filter fun w' => decide (weightFreq wtB w' ≤ weightFreq wtA w)).map
          fun w' => (w', weightFreq wtB w'))).map fun P => (P.map Prod.fst).toFinset
    let partsA (w : W) :=
      (greedyPartition (weightFreq wtB w)
        ((ordA.filter fun w' => decide (weightFreq wtA w' ≤ weightFreq wtB w)).map
          fun w' => (w', weightFreq wtA w'))).map fun P => (P.map Prod.fst).toFinset
    (H.HasZeroTriangle wtA wtB wtC ↔
      (∃ w ∈ weightSet wtA, ∃ P ∈ partsB w,
        ∃ (a : partX wtA w) (b : partY wtB P) (c : partZ wtC w P 0),
          H.adjXY a.1 b.1 ∧ (H.adjYZ b.1 c.1 ∧ w + wtB b.1 + wtC c.1 = 0) ∧ H.adjXZ a.1 c.1) ∨
      (∃ w ∈ weightSet wtB, ∃ P ∈ partsA w,
        ∃ (b : partX wtB w) (a : partY wtA P) (c : partZ wtC w P 0),
          H.adjXY a.1 b.1 ∧ (H.adjXZ a.1 c.1 ∧ w + wtA a.1 + wtC c.1 = 0) ∧ H.adjYZ b.1 c.1)) ∧
    (∑ w ∈ weightSet wtA, (m + ((partsB w).map fun P =>
        2 * ((partZ wtC w P 0).card / weightFreq wtA w + 1) * MM (weightFreq wtA w)).sum)) +
    (∑ w ∈ weightSet wtB, (m + ((partsA w).map fun P =>
        2 * ((partZ wtC w P 0).card / weightFreq wtB w + 1) * MM (weightFreq wtB w)).sum)) ≤
      10 * MM m := by
  intro partsB partsA
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨a, b, c, hab, hbc, hac, hsum⟩
      rcases le_total (weightFreq wtB (wtB b)) (weightFreq wtA (wtA a)) with hle | hle
      · left
        have hwa : wtA a ∈ weightSet wtA := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        have hwb : wtB b ∈ weightSet wtB := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        let xsB := (ordB.filter fun w' => decide (weightFreq wtB w' ≤ weightFreq wtA (wtA a))).map
          fun w' => (w', weightFreq wtB w')
        have hp : (wtB b, weightFreq wtB (wtB b)) ∈ xsB :=
          List.mem_map.mpr ⟨wtB b, List.mem_filter.mpr
            ⟨(hordB_mem _).mpr hwb, decide_eq_true hle⟩, rfl⟩
        rw [← greedyPartition_flatten (weightFreq wtA (wtA a)) xsB, List.mem_flatten] at hp
        obtain ⟨PL, hPL, hmemPL⟩ := hp
        have hwbP : wtB b ∈ (PL.map Prod.fst).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmemPL, rfl⟩)
        refine ⟨wtA a, hwa, (PL.map Prod.fst).toFinset, List.mem_map.mpr ⟨PL, hPL, rfl⟩,
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwbP⟩⟩,
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hab, ⟨hbc, hsum⟩, hac⟩
        have : (0 : W) - (wtA a + wtC c) = wtB b := by rw [← hsum]; abel
        rwa [this]
      · right
        have hwa : wtA a ∈ weightSet wtA := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
        have hwb : wtB b ∈ weightSet wtB := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        let xsA := (ordA.filter fun w' => decide (weightFreq wtA w' ≤ weightFreq wtB (wtB b))).map
          fun w' => (w', weightFreq wtA w')
        have hp : (wtA a, weightFreq wtA (wtA a)) ∈ xsA :=
          List.mem_map.mpr ⟨wtA a, List.mem_filter.mpr
            ⟨(hordA_mem _).mpr hwa, decide_eq_true hle⟩, rfl⟩
        rw [← greedyPartition_flatten (weightFreq wtB (wtB b)) xsA, List.mem_flatten] at hp
        obtain ⟨PL, hPL, hmemPL⟩ := hp
        have hwaP : wtA a ∈ (PL.map Prod.fst).toFinset :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmemPL, rfl⟩)
        refine ⟨wtB b, hwb, (PL.map Prod.fst).toFinset, List.mem_map.mpr ⟨PL, hPL, rfl⟩,
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwaP⟩⟩,
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hab,
          ⟨hac, by abel_nf at hsum ⊢; exact hsum⟩, hbc⟩
        have : (0 : W) - (wtB b + wtC c) = wtA a := by rw [← hsum]; abel
        rwa [this]
    · rintro (⟨w, _, P, _, a, b, c, hab, ⟨hbc, hsum⟩, hac⟩ |
        ⟨w, _, P, _, b, a, c, hab, ⟨hac, hsum⟩, hbc⟩)
      · have hwa : wtA a.1 = w := (Finset.mem_filter.mp a.2).2
        exact ⟨a.1, b.1, c.1, hab, hbc, hac, hwa.symm ▸ hsum⟩
      · have hwb : wtB b.1 = w := (Finset.mem_filter.mp b.2).2
        exact ⟨a.1, b.1, c.1, hab, hbc, hac, by rw [hwb]; abel_nf at hsum ⊢; exact hsum⟩
  · have h1 := tripartite_half_cost_le wtA wtB wtC ordB hordB_nd hordB_mem m hm hA hB hC MM hMM hMM1
    have h2 := tripartite_half_cost_le wtB wtA wtC ordA hordA_nd hordA_mem m hm hB hA hC MM hMM hMM1
    exact (Nat.add_le_add h1 h2).trans (by omega)

/-- Embedding of block `0` (size `k / 3`) into `Fin k`. -/
@[expose] def patternIdxA {k : ℕ} (i : Fin (k / 3)) : Fin k := ⟨i.val, by omega⟩
/-- Embedding of block `1` (size `k / 3`) into `Fin k`. -/
@[expose] def patternIdxB {k : ℕ} (i : Fin (k / 3)) : Fin k := ⟨k / 3 + i.val, by omega⟩
/-- Embedding of block `2` (size `k / 3`) into `Fin k`. -/
@[expose] def patternIdxC {k : ℕ} (i : Fin (k / 3)) : Fin k := ⟨2 * (k / 3) + i.val, by omega⟩
/-- Embedding of the remainder block (size `k % 3`) into `Fin k`. -/
@[expose] def patternIdxR {k : ℕ} (i : Fin (k % 3)) : Fin k := ⟨3 * (k / 3) + i.val, by omega⟩

theorem patternIdxA_val {k : ℕ} (i : Fin (k / 3)) : (patternIdxA i).val = i.val := rfl

theorem patternIdxB_val {k : ℕ} (i : Fin (k / 3)) : (patternIdxB i).val = k / 3 + i.val := rfl

theorem patternIdxC_val {k : ℕ} (i : Fin (k / 3)) : (patternIdxC i).val = 2 * (k / 3) + i.val :=
  rfl

theorem patternIdxR_val {k : ℕ} (i : Fin (k % 3)) : (patternIdxR i).val = 3 * (k / 3) + i.val :=
  rfl

/-- Internal validity of a `q`-tuple `f : Fin (k / 3) → V` for part `idx` with respect to fixed
remainder vertices `fixed : Fin (k % 3) → V`. -/
@[expose] def PatternBlockValid {V : Type*} {k : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin k))
    (idx : Fin (k / 3) → Fin k) (fixed : Fin (k % 3) → V) (f : Fin (k / 3) → V) : Prop :=
  Function.Injective f ∧
  (∀ i j : Fin (k / 3), H.Adj (idx i) (idx j) → G.Adj (f i) (f j)) ∧
  (∀ (i : Fin (k / 3)) (r : Fin (k % 3)), f i ≠ fixed r) ∧
  (∀ (i : Fin (k / 3)) (r : Fin (k % 3)), H.Adj (idx i) (patternIdxR r) → G.Adj (f i) (fixed r))

/-- Cross-part compatibility between two blocks `f` and `g`. -/
@[expose] def PatternBlockCross {V : Type*} {k : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin k))
    (idx1 idx2 : Fin (k / 3) → Fin k) (f g : Fin (k / 3) → V) : Prop :=
  (∀ i j : Fin (k / 3), f i ≠ g j) ∧
  (∀ i j : Fin (k / 3), H.Adj (idx1 i) (idx2 j) → G.Adj (f i) (g j))

/-- Tripartite blowup graph on `n^{k / 3}` vertices per part for a fixed `r`-tuple `fixed`
(Section 4, "Larger Subgraph Patterns", `main.tex:527-532`). -/
@[expose] def patternBlowupTripartite {V : Type*} {k : ℕ}
    (G : SimpleGraph V) (H : SimpleGraph (Fin k))
    (fixed : Fin (k % 3) → V) :
    TripartiteGraph (Fin (k / 3) → V) (Fin (k / 3) → V) (Fin (k / 3) → V) where
  edgesXY := { p |
    PatternBlockValid G H patternIdxA fixed p.1 ∧
    PatternBlockValid G H patternIdxB fixed p.2 ∧
    PatternBlockCross G H patternIdxA patternIdxB p.1 p.2 }
  edgesYZ := { p |
    PatternBlockValid G H patternIdxB fixed p.1 ∧
    PatternBlockValid G H patternIdxC fixed p.2 ∧
    PatternBlockCross G H patternIdxB patternIdxC p.1 p.2 }
  edgesXZ := { p |
    PatternBlockValid G H patternIdxA fixed p.1 ∧
    PatternBlockValid G H patternIdxC fixed p.2 ∧
    PatternBlockCross G H patternIdxA patternIdxC p.1 p.2 }

/-- **Section 4 — Larger Subgraph Patterns (Reduction Equivalence, `main.tex:527-532`)**:
A zero-weight copy of a `k`-vertex pattern `H` (`k ≥ 3`) exists in `(G, wt)` iff for some valid
`(k % 3)`-tuple `fixed : Fin (k % 3) → V`, the tripartite blowup graph on `n^{k / 3}` vertices per
part has a zero-weight triangle. -/
theorem hasZeroWeightSubgraph_iff_blowup {V W : Type*} [AddCommGroup W] {k : ℕ}
    (G : SimpleGraph V) (wt : V → W) (H : SimpleGraph (Fin k)) :
    HasZeroWeightSubgraph G wt H ↔
      ∃ fixed : Fin (k % 3) → V,
        Function.Injective fixed ∧
        (∀ i j : Fin (k % 3), H.Adj (patternIdxR i) (patternIdxR j) →
          G.Adj (fixed i) (fixed j)) ∧
        (patternBlowupTripartite G H fixed).HasZeroTriangle
          (fun fA => (∑ i : Fin (k / 3), wt (fA i)) + ∑ r : Fin (k % 3), wt (fixed r))
          (fun fB => ∑ i : Fin (k / 3), wt (fB i))
          (fun fC => ∑ i : Fin (k / 3), wt (fC i)) := by
  let q := k / 3
  let r := k % 3
  have hk_eq : 3 * q + r = k := by omega
  have hsum_split : ∀ g : Fin k → W,
      ∑ t : Fin k, g t =
        (∑ i : Fin q, g (patternIdxA i)) + (∑ i : Fin q, g (patternIdxB i)) +
        (∑ i : Fin q, g (patternIdxC i)) + (∑ j : Fin r, g (patternIdxR j)) := by
    intro g
    let f : ℕ → W := fun x => if hx : x < k then g ⟨x, hx⟩ else 0
    have hfin : ∑ t : Fin k, g t = ∑ x ∈ Finset.range k, f x := by
      rw [← Fin.sum_univ_eq_sum_range f]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [f, t.isLt]
    have hrange : Finset.range k = Finset.range (q + q + q + r) := by
      congr 1; omega
    rw [hfin, hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have hA : ∑ x ∈ Finset.range q, f x = ∑ i : Fin q, g (patternIdxA i) := by
      rw [← Fin.sum_univ_eq_sum_range f]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, patternIdxA, show i.val < k by omega]
    have hB : ∑ x ∈ Finset.range q, f (q + x) = ∑ i : Fin q, g (patternIdxB i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => f (q + x))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, patternIdxB, q, show k / 3 + i.val < k by omega]
    have hC : ∑ x ∈ Finset.range q, f (q + q + x) = ∑ i : Fin q, g (patternIdxC i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => f (q + q + x))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : q + q + i.val = 2 * (k / 3) + i.val := by omega
      have hlt : 2 * (k / 3) + i.val < k := by omega
      simp [f, patternIdxC, h2, hlt]
    have hR : ∑ x ∈ Finset.range r, f (q + q + q + x) = ∑ j : Fin r, g (patternIdxR j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => f (q + q + q + x))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : q + q + q + j.val = 3 * (k / 3) + j.val := by omega
      have hlt : 3 * (k / 3) + j.val < k := by omega
      simp [f, patternIdxR, h3, hlt]
    rw [hA, hB, hC, hR]
  constructor
  · rintro ⟨f, hadj, hsum⟩
    let fixed : Fin r → V := fun j => f (patternIdxR j)
    let fA : Fin q → V := fun i => f (patternIdxA i)
    let fB : Fin q → V := fun i => f (patternIdxB i)
    let fC : Fin q → V := fun i => f (patternIdxC i)
    refine ⟨fixed, fun i j h => Fin.ext (by
        have := congrArg Fin.val (f.injective h); simp [patternIdxR] at this; omega),
      fun i j h => hadj _ _ h, fA, fB, fC, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨fun i j h => Fin.ext (by
          have := congrArg Fin.val (f.injective h); simp [patternIdxA] at this; omega),
        fun i j h => hadj _ _ h,
        fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxA, patternIdxR] at this; omega,
        fun i j h => hadj _ _ h⟩,
      ⟨fun i j h => Fin.ext (by
          have := congrArg Fin.val (f.injective h); simp [patternIdxB] at this; omega),
        fun i j h => hadj _ _ h,
        fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxB, patternIdxR] at this; omega,
        fun i j h => hadj _ _ h⟩,
      ⟨fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxA, patternIdxB] at this; omega,
        fun i j h => hadj _ _ h⟩⟩
    · refine ⟨⟨fun i j h => Fin.ext (by
          have := congrArg Fin.val (f.injective h); simp [patternIdxB] at this; omega),
        fun i j h => hadj _ _ h,
        fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxB, patternIdxR] at this; omega,
        fun i j h => hadj _ _ h⟩,
      ⟨fun i j h => Fin.ext (by
          have := congrArg Fin.val (f.injective h); simp [patternIdxC] at this; omega),
        fun i j h => hadj _ _ h,
        fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxC, patternIdxR] at this; omega,
        fun i j h => hadj _ _ h⟩,
      ⟨fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxB, patternIdxC] at this; omega,
        fun i j h => hadj _ _ h⟩⟩
    · refine ⟨⟨fun i j h => Fin.ext (by
          have := congrArg Fin.val (f.injective h); simp [patternIdxA] at this; omega),
        fun i j h => hadj _ _ h,
        fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxA, patternIdxR] at this; omega,
        fun i j h => hadj _ _ h⟩,
      ⟨fun i j h => Fin.ext (by
          have := congrArg Fin.val (f.injective h); simp [patternIdxC] at this; omega),
        fun i j h => hadj _ _ h,
        fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxC, patternIdxR] at this; omega,
        fun i j h => hadj _ _ h⟩,
      ⟨fun i j h => by
          have := congrArg Fin.val (f.injective h); simp [patternIdxA, patternIdxC] at this; omega,
        fun i j h => hadj _ _ h⟩⟩
    · have hs := hsum_split (fun t => wt (f t))
      rw [hsum] at hs
      have : (∑ i : Fin q, wt (fA i)) + (∑ j : Fin r, wt (fixed j)) +
          (∑ i : Fin q, wt (fB i)) + (∑ i : Fin q, wt (fC i)) =
          (∑ i : Fin q, wt (f (patternIdxA i))) + (∑ i : Fin q, wt (f (patternIdxB i))) +
          (∑ i : Fin q, wt (f (patternIdxC i))) + (∑ j : Fin r, wt (f (patternIdxR j))) := by
        dsimp [fA, fB, fC, fixed]; abel
      rw [this, ← hs]
  · rintro ⟨fixed, hfix_inj, hfix_adj, fA, fB, fC, ⟨hVA, hVB, hAB⟩, ⟨_, hVC, hBC⟩, ⟨_, _, hAC⟩,
      hsum⟩
    let fn : Fin k → V := fun t =>
      if h1 : t.val < q then fA ⟨t.val, h1⟩
      else if h2 : t.val < 2 * q then fB ⟨t.val - q, by omega⟩
      else if h3 : t.val < 3 * q then fC ⟨t.val - 2 * q, by omega⟩
      else fixed ⟨t.val - 3 * q, by omega⟩
    have hfnA : ∀ i : Fin q, fn (patternIdxA i) = fA i := fun i => by
      dsimp [fn, patternIdxA]; simp [i.isLt]
    have hfnB : ∀ i : Fin q, fn (patternIdxB i) = fB i := fun i => by
      dsimp [fn, patternIdxB]
      have h1 : ¬(q + i.val < q) := by omega
      have h2 : q + i.val < 2 * q := by omega
      simp [q, h1, h2]
    have hfnC : ∀ i : Fin q, fn (patternIdxC i) = fC i := fun i => by
      dsimp [fn, patternIdxC]
      have h1 : ¬(2 * q + i.val < q) := by omega
      have h2 : ¬(2 * q + i.val < 2 * q) := by omega
      have h3 : 2 * q + i.val < 3 * q := by omega
      simp [q, h1, h2, h3]
    have hfnR : ∀ j : Fin r, fn (patternIdxR j) = fixed j := fun j => by
      dsimp [fn, patternIdxR]
      have h1 : ¬(3 * q + j.val < q) := by omega
      have h2 : ¬(3 * q + j.val < 2 * q) := by omega
      have h3 : ¬(3 * q + j.val < 3 * q) := by omega
      simp [q, h1, h2, h3]
    have hfn_inj : Function.Injective fn := by
      intro u v huv
      dsimp only [fn] at huv
      split_ifs at huv with hu1 hv1 hv2 hv3 hu2 hv1' hv2' hv3' hu3 hv1'' hv2'' hv3''
      all_goals try (exfalso; first
        | exact hAB.1 _ _ huv | exact hAB.1 _ _ huv.symm
        | exact hAC.1 _ _ huv | exact hAC.1 _ _ huv.symm
        | exact hBC.1 _ _ huv | exact hBC.1 _ _ huv.symm
        | exact hVA.2.2.1 _ _ huv | exact hVA.2.2.1 _ _ huv.symm
        | exact hVB.2.2.1 _ _ huv | exact hVB.2.2.1 _ _ huv.symm
        | exact hVC.2.2.1 _ _ huv | exact hVC.2.2.1 _ _ huv.symm)
      · have h := congrArg Fin.val (hVA.1 huv); dsimp only at h; exact Fin.ext (by omega)
      · have h := congrArg Fin.val (hVB.1 huv); dsimp only at h; exact Fin.ext (by omega)
      · have h := congrArg Fin.val (hVC.1 huv); dsimp only at h; exact Fin.ext (by omega)
      · have h := congrArg Fin.val (hfix_inj huv); dsimp only at h; exact Fin.ext (by omega)
    have hfn_adj : ∀ u v : Fin k, H.Adj u v → G.Adj (fn u) (fn v) := by
      intro u v huv
      have hcase : ∀ t : Fin k,
          (∃ i : Fin q, t = patternIdxA i) ∨ (∃ i : Fin q, t = patternIdxB i) ∨
          (∃ i : Fin q, t = patternIdxC i) ∨ (∃ j : Fin r, t = patternIdxR j) := by
        intro t
        by_cases h1 : t.val < q
        · exact Or.inl ⟨⟨t.val, h1⟩, Fin.ext rfl⟩
        · by_cases h2 : t.val < 2 * q
          · exact Or.inr (Or.inl ⟨⟨t.val - q, by omega⟩,
              Fin.ext (by simp [patternIdxB, q]; omega)⟩)
          · by_cases h3 : t.val < 3 * q
            · exact Or.inr (Or.inr (Or.inl ⟨⟨t.val - 2 * q, by omega⟩,
                Fin.ext (by simp [patternIdxC, q]; omega)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨⟨t.val - 3 * q, by omega⟩,
                Fin.ext (by simp [patternIdxR, q]; omega)⟩))
      rcases hcase u with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases hcase v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hfnA, hfnA]; exact hVA.2.1 i j huv
      · rw [hfnA, hfnB]; exact hAB.2 i j huv
      · rw [hfnA, hfnC]; exact hAC.2 i j huv
      · rw [hfnA, hfnR]; exact hVA.2.2.2 i j huv
      · rw [hfnB, hfnA]; exact (hAB.2 j i huv.symm).symm
      · rw [hfnB, hfnB]; exact hVB.2.1 i j huv
      · rw [hfnB, hfnC]; exact hBC.2 i j huv
      · rw [hfnB, hfnR]; exact hVB.2.2.2 i j huv
      · rw [hfnC, hfnA]; exact (hAC.2 j i huv.symm).symm
      · rw [hfnC, hfnB]; exact (hBC.2 j i huv.symm).symm
      · rw [hfnC, hfnC]; exact hVC.2.1 i j huv
      · rw [hfnC, hfnR]; exact hVC.2.2.2 i j huv
      · rw [hfnR, hfnA]; exact (hVA.2.2.2 j i huv.symm).symm
      · rw [hfnR, hfnB]; exact (hVB.2.2.2 j i huv.symm).symm
      · rw [hfnR, hfnC]; exact (hVC.2.2.2 j i huv.symm).symm
      · rw [hfnR, hfnR]; exact hfix_adj i j huv
    refine ⟨⟨fn, hfn_inj⟩, hfn_adj, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [hsum_split (fun t => wt (fn t))]
    simp only [hfnA, hfnB, hfnC, hfnR]
    dsimp only [q, r] at hsum ⊢
    abel_nf at hsum ⊢; exact hsum

/-- **Section 4 — Larger Subgraph Patterns (Exact Cost Bound, `main.tex:530-532`)**:
Summing the balanced tripartite `NWT` cost (`≤ 10 * MM(n^{k/3})` per choice of `fixed`) over all
`n^{k % 3}` choices of `fixed : Fin (k % 3) → Fin n` yields total cost
`10 * n^{k % 3} * MM(n^{k / 3})`. -/
theorem pattern_nwt_cost_le {k : ℕ} (n : ℕ) (MM : ℕ → ℕ) :
    (Fintype.card (Fin (k % 3) → Fin n)) * (10 * MM (Fintype.card (Fin (k / 3) → Fin n))) =
      10 * n ^ (k % 3) * MM (n ^ (k / 3)) := by
  simp [Fintype.card_fin]
  ring

/-! ### 2. Sparse Graphs (Section 4, `main.tex:534-539`, [AYZ1997], [CL2009]) -/

/-- Low-degree vertices `{v ∈ V : deg(v) ≤ Δ}` (`AYZ1997`, `CL2009`). -/
@[expose] def lowDegVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Finset V :=
  Finset.univ.filter fun v => G.degree v ≤ Δ

/-- High-degree vertices `{v ∈ V : deg(v) > Δ}` (`AYZ1997`, `CL2009`). -/
@[expose] def highDegVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : Finset V :=
  Finset.univ.filter fun v => Δ < G.degree v

/-- **Sparse-Graph Low/High-Degree Decomposition (`main.tex:535-539`)**:
A zero-weight triangle either contains a low-degree vertex `v` (`deg v ≤ Δ`, detectable by testing
pairs of neighbors of `v`) or lies entirely inside the induced subgraph on `highDegVerts G Δ`. -/
theorem sparse_nwt_decomp {V W : Type*} [Fintype V] [AddCommGroup W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (wt : V → W) (Δ : ℕ) :
    HasZeroTriangle G wt ↔
      (∃ v ∈ lowDegVerts G Δ, ∃ u ∈ G.neighborFinset v, ∃ w ∈ G.neighborFinset v,
        G.Adj u w ∧ wt v + wt u + wt w = 0) ∨
      HasZeroTriangle (G.induce (highDegVerts G Δ : Set V)) (fun x => wt x.1) := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hsum⟩
    by_cases hx : G.degree x ≤ Δ
    · exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
        y, (G.mem_neighborFinset x y).mpr hxy, z, (G.mem_neighborFinset x z).mpr hxz, hyz, hsum⟩
    · by_cases hy : G.degree y ≤ Δ
      · exact Or.inl ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩,
          x, (G.mem_neighborFinset y x).mpr hxy.symm, z, (G.mem_neighborFinset y z).mpr hyz, hxz,
          by abel_nf at hsum ⊢; exact hsum⟩
      · by_cases hz : G.degree z ≤ Δ
        · exact Or.inl ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
            x, (G.mem_neighborFinset z x).mpr hxz.symm, y, (G.mem_neighborFinset z y).mpr hyz.symm,
            hxy, by abel_nf at hsum ⊢; exact hsum⟩
        · right
          have hxH : x ∈ (highDegVerts G Δ : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hyH : y ∈ (highDegVerts G Δ : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hzH : z ∈ (highDegVerts G Δ : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          exact ⟨⟨x, hxH⟩, ⟨y, hyH⟩, ⟨z, hzH⟩, hxy, hyz, hxz, hsum⟩
  · rintro (⟨v, _, u, hu, w, hw, huw, hsum⟩ | ⟨x, y, z, hxy, hyz, hxz, hsum⟩)
    · exact ⟨v, u, w, (G.mem_neighborFinset v u).mp hu, huw,
        (G.mem_neighborFinset v w).mp hw, hsum⟩
    · exact ⟨x.1, y.1, z.1, hxy, hyz, hxz, hsum⟩

/-- High-degree vertex count bound: `|H| * Δ ≤ 2 * m` (so `|H| ≤ 2 * m / Δ`). -/
theorem card_highDegVerts_mul_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    (highDegVerts G Δ).card * Δ ≤ 2 * G.edgeFinset.card := by
  have h1 : (highDegVerts G Δ).card * Δ ≤ ∑ v ∈ highDegVerts G Δ, G.degree v := by
    calc (highDegVerts G Δ).card * Δ = ∑ _v ∈ highDegVerts G Δ, Δ := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ highDegVerts G Δ, G.degree v :=
          Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
  have h2 : ∑ v ∈ highDegVerts G Δ, G.degree v ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [G.sum_degrees_eq_twice_card_edges] at h2
  exact h1.trans h2

/-- Low-degree neighbor-pair enumeration cost: `∑_{v ∈ L} deg(v)^2 ≤ 2 * m * Δ`. -/
theorem lowDeg_scan_cost_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    ∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2 ≤ 2 * G.edgeFinset.card * Δ := by
  calc ∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2
    _ ≤ ∑ v ∈ lowDegVerts G Δ, G.degree v * Δ := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hle : G.degree v ≤ Δ := (Finset.mem_filter.mp hv).2
        rw [sq]; exact Nat.mul_le_mul_left _ hle
    _ = (∑ v ∈ lowDegVerts G Δ, G.degree v) * Δ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ v : V, G.degree v) * Δ :=
        Nat.mul_le_mul_right Δ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    _ = 2 * G.edgeFinset.card * Δ := by rw [G.sum_degrees_eq_twice_card_edges]

/-- **Sparse-Graph General Runtime Bound (`main.tex:535-539`)**:
For any threshold `Δ ≥ 1` on an `m`-edge graph, combining low-degree neighbor-pair scanning with
Theorem 1 on the induced high-degree subgraph takes total cost
`≤ 2 * m * Δ + 5 * MM(max 1 (2 * m / Δ))`. -/
theorem sparse_nwt_cost_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (MM : ℕ → ℕ) (hMM : IsMMMonotone MM) :
    (∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) +
      (if (highDegVerts G Δ).card = 0 then 0 else 5 * MM (highDegVerts G Δ).card) ≤
      2 * G.edgeFinset.card * Δ + 5 * MM (max 1 (2 * G.edgeFinset.card / Δ)) := by
  have hlow := lowDeg_scan_cost_le G Δ
  have hhigh : (if (highDegVerts G Δ).card = 0 then 0 else 5 * MM (highDegVerts G Δ).card) ≤
      5 * MM (max 1 (2 * G.edgeFinset.card / Δ)) := by
    split_ifs with h0
    · exact Nat.zero_le _
    · have hle : (highDegVerts G Δ).card ≤ 2 * G.edgeFinset.card / Δ :=
        (Nat.le_div_iff_mul_le hΔ).mpr (card_highDegVerts_mul_le G Δ)
      exact Nat.mul_le_mul_left 5 (hMM.mono (by omega) (hle.trans (le_max_right _ _)))
  omega

/-- **Section 4 — Sparse Graphs Exponent Bound (`main.tex:535-539`, [AYZ1997, Thm 3.5],
[CL2009, Cor 5])**:
Whenever `MM(n) ≤ C * n^ω` (`ω ≥ 2`, `C > 0`), choosing `Δ = ⌊m^((ω - 1)/(ω + 1))⌋₊` solves
sparse `NWT` on an `m`-edge graph (`m ≥ 1`) in `≤ (4 + 5 * C * 4^ω) * m^(2ω / (ω + 1))` time. -/
theorem sparse_nwt_exponent_bound (MM : ℕ → ℕ) {ω : ℝ}
    (hExp : HasMMExponentBound MM ω) (hMM : IsMMMonotone MM) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ G.edgeFinset.card →
      ∃ Δ : ℕ, 1 ≤ Δ ∧
        (((∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) +
          (if (highDegVerts G Δ).card = 0 then 0 else 5 * MM (highDegVerts G Δ).card) : ℕ) : ℝ) ≤
          K * (G.edgeFinset.card : ℝ) ^ (2 * ω / (ω + 1)) := by
  obtain ⟨hω, C, hC_pos, hC⟩ := hExp
  refine ⟨4 + 5 * C * (4 : ℝ) ^ ω, by positivity, fun {V} _ G _ hm => ?_⟩
  set m := G.edgeFinset.card
  have hmR_pos : (0 : ℝ) < m := by positivity
  have hmR_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hω1_pos : (0 : ℝ) < ω + 1 := by linarith
  let α : ℝ := (ω - 1) / (ω + 1)
  have hα_nonneg : 0 ≤ α := div_nonneg (by linarith) hω1_pos.le
  have hpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow hmR_ge1 hα_nonneg
  let Δ : ℕ := ⌊(m : ℝ) ^ α⌋₊
  have hΔ_ge1 : 1 ≤ Δ := Nat.le_floor (by simpa using hpow_ge1)
  have hΔ_le : (Δ : ℝ) ≤ (m : ℝ) ^ α := Nat.floor_le (by positivity)
  have hΔ_gt : (m : ℝ) ^ α / 2 ≤ (Δ : ℝ) := by
    have hlt : (m : ℝ) ^ α < (Δ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
    linarith
  refine ⟨Δ, hΔ_ge1, ?_⟩
  have hcomb := sparse_nwt_cost_le G Δ hΔ_ge1 MM hMM
  have hcombR : (((∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) +
      (if (highDegVerts G Δ).card = 0 then 0 else 5 * MM (highDegVerts G Δ).card) : ℕ) : ℝ) ≤
      2 * (m : ℝ) * (Δ : ℝ) + 5 * (MM (max 1 (2 * m / Δ)) : ℝ) := by
    exact_mod_cast hcomb
  have hterm1 : 2 * (m : ℝ) * (Δ : ℝ) ≤ 4 * (m : ℝ) ^ (2 * ω / (ω + 1)) := by
    have hexp1 : (m : ℝ) * (m : ℝ) ^ α = (m : ℝ) ^ (2 * ω / (ω + 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hmR_pos]
      congr 1; dsimp [α]; field_simp; ring
    have : 2 * (m : ℝ) * (Δ : ℝ) ≤ 2 * ((m : ℝ) * (m : ℝ) ^ α) := by nlinarith
    rw [hexp1] at this
    have : (0 : ℝ) ≤ (m : ℝ) ^ (2 * ω / (ω + 1)) := by positivity
    linarith
  have hmax_le : ((max 1 (2 * m / Δ) : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) := by
    have hdiv_le : ((2 * m / Δ : ℕ) : ℝ) ≤ 2 * (m : ℝ) / (Δ : ℝ) := by
      have hΔ_pos : (0 : ℝ) < Δ := by positivity
      rw [le_div_iff₀ hΔ_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * m) Δ
    have hratio : 2 * (m : ℝ) / (Δ : ℝ) ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) := by
      have hΔ_pos : (0 : ℝ) < Δ := by positivity
      rw [div_le_iff₀ hΔ_pos]
      have hexp2 : (m : ℝ) ^ (2 / (ω + 1)) * (m : ℝ) ^ α = (m : ℝ) := by
        rw [← Real.rpow_add hmR_pos]
        have : 2 / (ω + 1) + α = 1 := by dsimp [α]; field_simp; ring
        rw [this, Real.rpow_one]
      calc 2 * (m : ℝ) = 2 * ((m : ℝ) ^ (2 / (ω + 1)) * (m : ℝ) ^ α) := by rw [hexp2]
        _ = 4 * (m : ℝ) ^ (2 / (ω + 1)) * ((m : ℝ) ^ α / 2) := by ring
        _ ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) * (Δ : ℝ) :=
            mul_le_mul_of_nonneg_left hΔ_gt (by positivity)
    have h1_le : (1 : ℝ) ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ (2 / (ω + 1)) :=
        Real.one_le_rpow hmR_ge1 (div_nonneg (by norm_num) hω1_pos.le)
      linarith
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1_le (hdiv_le.trans hratio)
  have hterm2 : 5 * (MM (max 1 (2 * m / Δ)) : ℝ) ≤
      5 * C * (4 : ℝ) ^ ω * (m : ℝ) ^ (2 * ω / (ω + 1)) := by
    have hMM_le := hC (max 1 (2 * m / Δ)) (le_max_left _ _)
    have hpow_le : ((max 1 (2 * m / Δ) : ℕ) : ℝ) ^ ω ≤
        (4 * (m : ℝ) ^ (2 / (ω + 1))) ^ ω :=
      Real.rpow_le_rpow (by positivity) hmax_le (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hmR_pos.le] at hpow_le
    have hexp3 : 2 / (ω + 1) * ω = 2 * ω / (ω + 1) := by ring
    rw [hexp3] at hpow_le
    nlinarith
  calc (((∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) +
        (if (highDegVerts G Δ).card = 0 then 0 else 5 * MM (highDegVerts G Δ).card) : ℕ) : ℝ)
    _ ≤ 2 * (m : ℝ) * (Δ : ℝ) + 5 * (MM (max 1 (2 * m / Δ)) : ℝ) := hcombR
    _ ≤ 4 * (m : ℝ) ^ (2 * ω / (ω + 1)) +
        5 * C * (4 : ℝ) ^ ω * (m : ℝ) ^ (2 * ω / (ω + 1)) := add_le_add hterm1 hterm2
    _ = (4 + 5 * C * (4 : ℝ) ^ ω) * (m : ℝ) ^ (2 * ω / (ω + 1)) := by ring

/-- **Section 4 — Sparse Graphs at `ω = 2` (`main.tex:538-539`)**:
When `MM(n) = O(n^2)`, Akmal–Fischer eliminates the `2^{Θ(√log m)}` factor of [VW2013] and
achieves exact `O(m^{4/3})` time on `m`-edge graphs. -/
theorem sparse_nwt_omega_two (MM : ℕ → ℕ)
    (hExp : HasMMExponentBound MM 2) (hMM : IsMMMonotone MM) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ G.edgeFinset.card →
      ∃ Δ : ℕ, 1 ≤ Δ ∧
        (((∑ v ∈ lowDegVerts G Δ, (G.degree v) ^ 2) +
          (if (highDegVerts G Δ).card = 0 then 0 else 5 * MM (highDegVerts G Δ).card) : ℕ) : ℝ) ≤
          K * (G.edgeFinset.card : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨K, hK, h⟩ := sparse_nwt_exponent_bound MM hExp hMM
  refine ⟨K, hK, fun {V} _ G _ hm => ?_⟩
  have heq : (2 * (2 : ℝ)) / ((2 : ℝ) + 1) = (4 : ℝ) / 3 := by norm_num
  simpa only [heq] using h G hm

end Papers.arxiv_2605_08588
