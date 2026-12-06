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
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exploration of Bounded-Treewidth Temporal Graphs (Section 4, Theorem 2)

This module formalizes the bounded-treewidth application of Section 4 (`main.tex:414-422`) of
*"Exploration of Always $S$-Connected Temporal Graphs"* (`arXiv:2602.19657v1`), reusing the
`SimpleGraph.TreeDecomposition`, `SimpleGraph.treewidth`, `SimpleGraph.minDegree_le_treewidth`, and
`SimpleGraph.NiceTreeDecomposition` API from `CslibFrontier`:

* `sum_degree_le_two_mul_treewidth` and `avgDegree_le_two_mul_treewidth` — graphs of treewidth `k`
  have average degree at most `2 * k`.
* `exists_strictDivision_of_treewidth_general` and `exists_strictDivision_of_treewidth` —
  Generalization of Lemma 4.4 of Erlebach et al. (`main.tex:416-418`): every graph of treewidth at
  most `k ≥ 1` admits a strict `(r, 6k)`-division (in particular for `r = ⌈n^(2/3)⌉`).
* `treewidth_exploration` and `treewidth_exploration_eq` — Theorem 2 (`thm:treewidth_exploration`,
  `main.tex:134-137`, `420-422`): single-agent exploration in `O(n^(4/3) * k^(5.5) * log^(2.5) n)`
  snapshots (via the sharper `O(n^(4/3) * k^(4.5) * log^(1.5) n)` bound).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section TreewidthAverageDegree

/-- Sum of vertex degrees in a finite graph is at most `2 * treewidth(G) * |V|`. -/
theorem sum_degree_le_two_mul_treewidth {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v : V, G.degree v) ≤ 2 * G.treewidth * Fintype.card V := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → (∑ v : W, H.degree v) ≤ 2 * H.treewidth * n by
    exact h (Fintype.card V) G rfl
  intro n
  induction n with
  | zero =>
    intro W _ H _ hcard
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    simp
  | succ n ih =>
    intro W _ H _ hcard
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := H.exists_minimal_degree_vertex
    have hdeg_v₀ : H.degree v₀ ≤ H.treewidth := hv₀.symm ▸ H.minDegree_le_treewidth
    let W' := {x : W // x ≠ v₀}
    let H' : SimpleGraph W' := H.induce ({v₀}ᶜ : Set W)
    have hcard' : Fintype.card W' = n := by
      have h1 : Fintype.card W' = (Finset.univ.erase v₀).card := by
        simp [W']
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]
      omega
    have htw' : H'.treewidth ≤ H.treewidth :=
      SimpleGraph.treewidth_le_of_hom (SimpleGraph.Embedding.induce ({v₀}ᶜ : Set W)).toHom
        Subtype.val_injective
    have hih := ih H' hcard'
    -- Compare degree sums: removing `v₀` drops `∑ deg` by `2 * deg(v₀)`.
    have hdeg_split : ∀ x : W',
        H.degree x.val = H'.degree x + (if H.Adj x.val v₀ then 1 else 0) := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      let N' : Finset W := (H'.neighborFinset x).image Subtype.val
      have hN'_card : N'.card = (H'.neighborFinset x).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      by_cases hadj : H.Adj x.val v₀
      · simp only [hadj, ite_true]
        have hEq : H.neighborFinset x.val = insert v₀ N' := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image, N']
          constructor
          · intro hxy
            by_cases hy : y = v₀
            · exact Or.inl hy
            · exact Or.inr ⟨⟨y, hy⟩, hxy, rfl⟩
          · rintro (rfl | ⟨⟨y, _⟩, hxy, rfl⟩)
            · exact hadj
            · exact hxy
        have hv₀_not : v₀ ∉ N' := by
          simp only [Finset.mem_image, N', not_exists, not_and]
          intro y _ h; exact y.property h
        rw [hEq, Finset.card_insert_of_notMem hv₀_not, hN'_card]
      · simp only [hadj, ite_false, add_zero]
        have hEq : H.neighborFinset x.val = N' := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, N']
          constructor
          · intro hxy
            have hy : y ≠ v₀ := fun h ↦ hadj (h ▸ hxy)
            exact ⟨⟨y, hy⟩, hxy, rfl⟩
          · rintro ⟨⟨y, _⟩, hxy, rfl⟩
            exact hxy
        rw [hEq, hN'_card]
    have hsum_adj : (∑ x : W', if H.Adj x.val v₀ then 1 else 0) = H.degree v₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hx).2.symm
      · intro a _ b _ h; exact Subtype.ext h
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact ⟨⟨y, hy.ne'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.symm⟩, rfl⟩
    have hsum_eq : (∑ v : W, H.degree v) = (∑ x : W', H'.degree x) + 2 * H.degree v₀ := by
      have hsplit_v₀ : (∑ v : W, H.degree v) =
          H.degree v₀ + ∑ v ∈ Finset.univ.erase v₀, H.degree v :=
        (Finset.add_sum_erase Finset.univ (fun v ↦ H.degree v) (Finset.mem_univ v₀)).symm
      have hbij : (∑ v ∈ Finset.univ.erase v₀, H.degree v) = ∑ x : W', H.degree x.val := by
        symm
        refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro y hy; exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hsplit_v₀, hbij]
      have hsum_x : (∑ x : W', H.degree x.val) =
          (∑ x : W', H'.degree x) + ∑ x : W', (if H.Adj x.val v₀ then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ hdeg_split x
      rw [hsum_x, hsum_adj]
      omega
    have h1 : 2 * H'.treewidth * n ≤ 2 * H.treewidth * n := by gcongr
    have h2 : 2 * H.treewidth * (n + 1) = 2 * H.treewidth * n + 2 * H.treewidth := by ring
    omega

/-- The average degree of any temporal graph on a nonempty vertex set is at most
`2 * treewidth(U(G))`. -/
theorem avgDegree_le_two_mul_treewidth {V : Type u} [Fintype V] [Nonempty V] {T : ℕ}
    (G : TemporalGraph V T) :
    G.avgDegree ≤ 2 * (G.underlying.treewidth : ℝ) := by
  classical
  have hsum_eq := TemporalGraph.sum_degree_underlying_eq G
  have hsum_le : (∑ v : V, (G.underlying.degree v : ℝ)) ≤
      2 * (G.underlying.treewidth : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast sum_degree_le_two_mul_treewidth G.underlying
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

end TreewidthAverageDegree

section NiceTreeDivision

variable {V : Type u} [DecidableEq V]

/-- Subtree edge-coverage invariant: every edge of `G` with an endpoint forgotten inside `T`
(`u ∈ T.subtreeVerts \ T.bag`) is covered by some bag in `T`. -/
private def SubtreeEdgeCovered (G : SimpleGraph V) (T : SimpleGraph.NiceTree V) : Prop :=
  ∀ u ∈ T.subtreeVerts \ T.bag, ∀ w : V, G.Adj u w → T.CoversFinset {u, w}

private lemma subtreeEdgeCovered_adj_mem {G : SimpleGraph V} {T : SimpleGraph.NiceTree V}
    (hcov : SubtreeEdgeCovered G T) {u w : V} (hu : u ∈ T.subtreeVerts \ T.bag)
    (hadj : G.Adj u w) : w ∈ T.subtreeVerts := by
  have h := SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts (hcov u hu w hadj)
  exact h (by simp)

private lemma subtreeEdgeCovered_introduce {G : SimpleGraph V} {v : V}
    {child : SimpleGraph.NiceTree V} (hv : v ∉ child.subtreeVerts)
    (hcov : SubtreeEdgeCovered G (.introduce v child)) :
    SubtreeEdgeCovered G child := by
  intro u hu w hadj
  have hu_mem : u ∈ child.subtreeVerts := (Finset.mem_sdiff.mp hu).1
  have hu_nbag : u ∉ child.bag := (Finset.mem_sdiff.mp hu).2
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu_mem)
  have hu_par : u ∈ (SimpleGraph.NiceTree.introduce v child).subtreeVerts \
      (SimpleGraph.NiceTree.introduce v child).bag := by
    simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
      Finset.mem_insert]
    exact ⟨Or.inr hu_mem, by push Not; exact ⟨huv, hu_nbag⟩⟩
  rcases hcov u hu_par w hadj with hbag | hch
  · exfalso
    have hu_in : u ∈ insert v child.bag := hbag (by simp)
    rcases Finset.mem_insert.mp hu_in with rfl | h
    · exact huv rfl
    · exact hu_nbag h
  · exact hch

private lemma subtreeEdgeCovered_forget {G : SimpleGraph V} {v : V}
    {child : SimpleGraph.NiceTree V} (hcov : SubtreeEdgeCovered G (.forget v child)) :
    SubtreeEdgeCovered G child := by
  intro u hu w hadj
  have hu_mem : u ∈ child.subtreeVerts := (Finset.mem_sdiff.mp hu).1
  have hu_nbag : u ∉ child.bag := (Finset.mem_sdiff.mp hu).2
  have hu_par : u ∈ (SimpleGraph.NiceTree.forget v child).subtreeVerts \
      (SimpleGraph.NiceTree.forget v child).bag := by
    simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
      Finset.mem_erase]
    exact ⟨hu_mem, fun h ↦ hu_nbag h.2⟩
  rcases hcov u hu_par w hadj with hbag | hch
  · exfalso
    have hu_in : u ∈ child.bag.erase v := hbag (by simp)
    exact hu_nbag (Finset.mem_of_mem_erase hu_in)
  · exact hch

private lemma subtreeEdgeCovered_join_left {G : SimpleGraph V}
    {left right : SimpleGraph.NiceTree V}
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    (hcov : SubtreeEdgeCovered G (.join left right)) :
    SubtreeEdgeCovered G left := by
  intro u hu w hadj
  have hu_mem : u ∈ left.subtreeVerts := (Finset.mem_sdiff.mp hu).1
  have hu_nbag : u ∉ left.bag := (Finset.mem_sdiff.mp hu).2
  have hu_par : u ∈ (SimpleGraph.NiceTree.join left right).subtreeVerts \
      (SimpleGraph.NiceTree.join left right).bag := by
    simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
      Finset.mem_union]
    exact ⟨Or.inl hu_mem, hu_nbag⟩
  rcases hcov u hu_par w hadj with hbag | hL | hR
  · exact absurd (hbag (by simp)) hu_nbag
  · exact hL
  · exfalso
    have huR : u ∈ right.subtreeVerts :=
      SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hR (by simp)
    exact Finset.disjoint_left.mp hdisj hu huR

private lemma subtreeEdgeCovered_join_right {G : SimpleGraph V}
    {left right : SimpleGraph.NiceTree V} (hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    (hcov : SubtreeEdgeCovered G (.join left right)) :
    SubtreeEdgeCovered G right := by
  have hdisjR := SimpleGraph.NiceTree.disjoint_join_right hbag hdisj
  intro u hu w hadj
  have hu_mem : u ∈ right.subtreeVerts := (Finset.mem_sdiff.mp hu).1
  have hu_nbag : u ∉ right.bag := (Finset.mem_sdiff.mp hu).2
  have hu_par : u ∈ (SimpleGraph.NiceTree.join left right).subtreeVerts \
      (SimpleGraph.NiceTree.join left right).bag := by
    simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
      Finset.mem_union]
    exact ⟨Or.inr hu_mem, hbag ▸ hu_nbag⟩
  rcases hcov u hu_par w hadj with hbag' | hL | hR
  · exact absurd (hbag' (by simp)) (hbag ▸ hu_nbag)
  · exfalso
    have huL : u ∈ left.subtreeVerts :=
      SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hL (by simp)
    exact Finset.disjoint_left.mp hdisjR hu huL
  · exact hR

/-- Bottom-up structural recursion state on a `NiceTree` node `T` for building a strict
`(r, 3 * (k + 1))`-division. -/
private structure NiceDivState (G : SimpleGraph V) (T : SimpleGraph.NiceTree V) (r k : ℕ) where
  S : Finset V
  regs : List (Finset V)
  rem : Finset V
  P : Finset V
  a : ℕ
  b : ℕ
  S_sub : S ⊆ T.subtreeVerts
  P_sub : P ⊆ S
  P_card : P.card ≤ k + 1
  S_inter_bag : S ∩ T.bag ⊆ P
  rem_sub : rem ⊆ T.subtreeVerts \ T.bag
  rem_disj_S : Disjoint rem S
  rem_card : rem.card < r
  regs_sub : ∀ R ∈ regs, R ⊆ T.subtreeVerts \ T.bag
  regs_disj_S : ∀ R ∈ regs, Disjoint R S
  regs_disj_rem : ∀ R ∈ regs, Disjoint R rem
  regs_pairwise : regs.Pairwise Disjoint
  regs_card : ∀ R ∈ regs, R.card ≤ r
  regs_bdry : ∀ R ∈ regs, ∃ B_R : Finset V, B_R ⊆ S ∧ B_R.card ≤ 3 * (k + 1) ∧
    ∀ u ∈ R, ∀ w : V, G.Adj u w → w ∈ R ∪ B_R
  rem_bdry : ∀ u ∈ rem, ∀ w : V, G.Adj u w → w ∈ rem ∪ T.bag ∪ P
  S_shield : ∀ w ∈ S \ P, ∀ u : V, (u ∈ T.bag \ S ∨ u ∈ rem) → ¬ G.Adj w u
  cover : ∀ v ∈ T.subtreeVerts \ T.bag, v ∈ S ∨ v ∈ rem ∨ ∃ R ∈ regs, v ∈ R
  S_card : S.card ≤ (a + b) * (k + 1)
  regs_len : regs.length ≤ 2 * a + b
  a_bound : r * a ≤ ((T.subtreeVerts \ T.bag) \ rem).card
  b_bound : b + (if P.Nonempty then 1 else 0) ≤ a

/-- Core bottom-up recursion on `NiceTree V` producing a `NiceDivState`. -/
private noncomputable def buildNiceDivState (G : SimpleGraph V) (r k : ℕ) (hr : 1 ≤ r) :
    ∀ (T : SimpleGraph.NiceTree V),
      T.LocalValid → T.maxBagCard ≤ k + 1 → SubtreeEdgeCovered G T →
      NiceDivState G T r k
  | .leaf, _, _, _ =>
    { S := ∅, regs := [], rem := ∅, P := ∅, a := 0, b := 0
      S_sub := Finset.Subset.rfl, P_sub := Finset.Subset.rfl
      P_card := by simp, S_inter_bag := by simp
      rem_sub := Finset.Subset.rfl, rem_disj_S := Finset.disjoint_empty_left _
      rem_card := by simp; omega
      regs_sub := by simp, regs_disj_S := by simp, regs_disj_rem := by simp
      regs_pairwise := List.Pairwise.nil, regs_card := by simp, regs_bdry := by simp
      rem_bdry := by simp, S_shield := by simp
      cover := fun _ hx ↦ by simp [SimpleGraph.NiceTree.subtreeVerts] at hx
      S_card := by simp, regs_len := by simp, a_bound := by simp, b_bound := by simp }
  | .introduce v child, hval, hmax, hcov =>
    let st := buildNiceDivState G r k hr child hval.2
      (le_trans (le_max_right _ _) hmax) (subtreeEdgeCovered_introduce hval.1 hcov)
    have hv_not : v ∉ child.subtreeVerts := hval.1
    have hF_eq : (SimpleGraph.NiceTree.introduce v child).subtreeVerts \
        (SimpleGraph.NiceTree.introduce v child).bag = child.subtreeVerts \ child.bag := by
      ext x
      simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
        Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact ⟨hx, fun h ↦ hnot (Or.inr h)⟩
      · rintro ⟨hx, hnot⟩
        exact ⟨Or.inr hx, fun h ↦ by
          rcases h with rfl | h'
          · exact hv_not hx
          · exact hnot h'⟩
    { S := st.S, regs := st.regs, rem := st.rem, P := st.P, a := st.a, b := st.b
      S_sub := st.S_sub.trans (Finset.subset_insert v _)
      P_sub := st.P_sub, P_card := st.P_card
      S_inter_bag := by
        intro x hx
        simp only [SimpleGraph.NiceTree.bag, Finset.mem_inter, Finset.mem_insert] at hx
        rcases hx.2 with rfl | hxB
        · exact absurd (st.S_sub hx.1) hv_not
        · exact st.S_inter_bag (Finset.mem_inter.mpr ⟨hx.1, hxB⟩)
      rem_sub := hF_eq.symm ▸ st.rem_sub
      rem_disj_S := st.rem_disj_S, rem_card := st.rem_card
      regs_sub := fun R hR ↦ hF_eq.symm ▸ st.regs_sub R hR
      regs_disj_S := st.regs_disj_S, regs_disj_rem := st.regs_disj_rem
      regs_pairwise := st.regs_pairwise, regs_card := st.regs_card, regs_bdry := st.regs_bdry
      rem_bdry := fun u hu w hadj ↦ by
        have hw := st.rem_bdry u hu w hadj
        simp only [SimpleGraph.NiceTree.bag, Finset.mem_union, Finset.mem_insert] at hw ⊢
        tauto
      S_shield := fun w hw u hu hadj ↦ by
        rcases hu with huB | huR
        · simp only [SimpleGraph.NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert] at huB
          rcases huB.1 with rfl | huC
          · have hw_F : w ∈ child.subtreeVerts \ child.bag := by
              rw [Finset.mem_sdiff] at hw ⊢
              exact ⟨st.S_sub hw.1, fun hb ↦ hw.2 (st.S_inter_bag (Finset.mem_inter.mpr ⟨hw.1,
                hb⟩))⟩
            have hv_ch := subtreeEdgeCovered_adj_mem
              (subtreeEdgeCovered_introduce hv_not hcov) hw_F hadj
            exact hv_not hv_ch
          · exact st.S_shield w hw u (Or.inl (Finset.mem_sdiff.mpr ⟨huC, huB.2⟩)) hadj
        · exact st.S_shield w hw u (Or.inr huR) hadj
      cover := fun x hx ↦ st.cover x (hF_eq ▸ hx)
      S_card := st.S_card, regs_len := st.regs_len
      a_bound := hF_eq.symm ▸ st.a_bound, b_bound := st.b_bound }
  | .forget v child, hval, hmax, hcov =>
    let st := buildNiceDivState G r k hr child hval.2
      (le_trans (le_max_right _ _) hmax) (subtreeEdgeCovered_forget hcov)
    have hv_bag : v ∈ child.bag := hval.1
    have hbag_card : (child.bag.erase v).card ≤ k + 1 := le_trans (le_max_left _ _) hmax
    have hF_eq : (SimpleGraph.NiceTree.forget v child).subtreeVerts \
        (SimpleGraph.NiceTree.forget v child).bag = insert v (child.subtreeVerts \ child.bag) := by
      ext x
      simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hnot⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hx, fun hb ↦ hnot ⟨hxv, hb⟩⟩
      · rintro (rfl | ⟨hx, hnot⟩)
        · exact ⟨child.bag_subset_subtreeVerts hv_bag, fun h ↦ h.1 rfl⟩
        · exact ⟨hx, fun h ↦ hnot h.2⟩
    if hvS : v ∈ st.S then
      have hvP : v ∈ st.P := st.S_inter_bag (Finset.mem_inter.mpr ⟨hvS, hv_bag⟩)
      { S := st.S, regs := st.regs, rem := st.rem, P := st.P, a := st.a, b := st.b
        S_sub := st.S_sub, P_sub := st.P_sub, P_card := st.P_card
        S_inter_bag := fun x hx ↦
          st.S_inter_bag (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).2⟩)
        rem_sub := by
          rw [hF_eq]; exact st.rem_sub.trans (Finset.subset_insert v _)
        rem_disj_S := st.rem_disj_S, rem_card := st.rem_card
        regs_sub := fun R hR ↦ by
          rw [hF_eq]; exact (st.regs_sub R hR).trans (Finset.subset_insert v _)
        regs_disj_S := st.regs_disj_S, regs_disj_rem := st.regs_disj_rem
        regs_pairwise := st.regs_pairwise, regs_card := st.regs_card, regs_bdry := st.regs_bdry
        rem_bdry := fun u hu w hadj ↦ by
          have hw := st.rem_bdry u hu w hadj
          simp only [SimpleGraph.NiceTree.bag, Finset.mem_union, Finset.mem_erase] at hw ⊢
          rcases hw with (h1 | h2) | h3
          · exact Or.inl (Or.inl h1)
          · by_cases hwv : w = v
            · exact Or.inr (hwv ▸ hvP)
            · exact Or.inl (Or.inr ⟨hwv, h2⟩)
          · exact Or.inr h3
        S_shield := fun w hw u hu hadj ↦ by
          rcases hu with huB | huR
          · exact st.S_shield w hw u
              (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp huB).1,
                (Finset.mem_sdiff.mp huB).2⟩)) hadj
          · exact st.S_shield w hw u (Or.inr huR) hadj
        cover := fun x hx ↦ by
          rw [hF_eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl hvS
          · exact st.cover x hx'
        S_card := st.S_card, regs_len := st.regs_len
        a_bound := by
          refine st.a_bound.trans (Finset.card_le_card ?_)
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          rw [hF_eq]
          exact ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩
        b_bound := st.b_bound }
    else
      let rem' : Finset V := insert v st.rem
      have hv_not_rem : v ∉ st.rem := fun h ↦ (Finset.mem_sdiff.mp (st.rem_sub h)).2 hv_bag
      have hrem'_card : rem'.card = st.rem.card + 1 := Finset.card_insert_of_notMem hv_not_rem
      have hrem'_bdry : ∀ u ∈ rem', ∀ w : V, G.Adj u w →
          w ∈ rem' ∪ child.bag.erase v ∪ st.P := by
        intro u hu w hadj
        rcases Finset.mem_insert.mp hu with huv | huR
        · rw [huv] at hadj
          have hv_F : v ∈ (SimpleGraph.NiceTree.forget v child).subtreeVerts \
              (SimpleGraph.NiceTree.forget v child).bag := by
            rw [hF_eq]; exact Finset.mem_insert_self v _
          have hw_sub : w ∈ child.subtreeVerts := subtreeEdgeCovered_adj_mem hcov hv_F hadj
          by_cases hw_bag : w ∈ child.bag.erase v
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw_bag)
          · have hw_F : w ∈ (SimpleGraph.NiceTree.forget v child).subtreeVerts \
                (SimpleGraph.NiceTree.forget v child).bag :=
              Finset.mem_sdiff.mpr ⟨hw_sub, hw_bag⟩
            rw [hF_eq] at hw_F
            rcases Finset.mem_insert.mp hw_F with rfl | hw_ch
            · exact absurd hadj (G.loopless.irrefl w)
            · rcases st.cover w hw_ch with hwS | hwRem | ⟨R, hR, hwR⟩
              · by_cases hwP : w ∈ st.P
                · exact Finset.mem_union_right _ hwP
                · exfalso
                  exact st.S_shield w (Finset.mem_sdiff.mpr ⟨hwS, hwP⟩) v
                    (Or.inl (Finset.mem_sdiff.mpr ⟨hv_bag, hvS⟩)) hadj.symm
              · exact Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_insert_of_mem hwRem))
              · exfalso
                obtain ⟨B_R, hBS, _, hBR⟩ := st.regs_bdry R hR
                have hv_in := hBR w hwR v hadj.symm
                rcases Finset.mem_union.mp hv_in with hvR | hvB
                · exact (Finset.mem_sdiff.mp (st.regs_sub R hR hvR)).2 hv_bag
                · exact hvS (hBS hvB)
        · have hw := st.rem_bdry u huR w hadj
          simp only [rem', Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hw ⊢
          rcases hw with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inr h1))
          · by_cases hwv : w = v
            · exact Or.inl (Or.inl (Or.inl hwv))
            · exact Or.inl (Or.inr ⟨hwv, h2⟩)
          · exact Or.inr h3
      if hlt : rem'.card < r then
        { S := st.S, regs := st.regs, rem := rem', P := st.P, a := st.a, b := st.b
          S_sub := st.S_sub, P_sub := st.P_sub, P_card := st.P_card
          S_inter_bag := fun x hx ↦
            st.S_inter_bag (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
              Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).2⟩)
          rem_sub := by rw [hF_eq]; exact Finset.insert_subset_insert v st.rem_sub
          rem_disj_S := Finset.disjoint_insert_left.mpr ⟨hvS, st.rem_disj_S⟩
          rem_card := hlt
          regs_sub := fun R hR ↦ by
            rw [hF_eq]; exact (st.regs_sub R hR).trans (Finset.subset_insert v _)
          regs_disj_S := st.regs_disj_S
          regs_disj_rem := fun R hR ↦
            Finset.disjoint_insert_right.mpr
              ⟨fun h ↦ (Finset.mem_sdiff.mp (st.regs_sub R hR h)).2 hv_bag, st.regs_disj_rem R hR⟩
          regs_pairwise := st.regs_pairwise, regs_card := st.regs_card, regs_bdry := st.regs_bdry
          rem_bdry := hrem'_bdry
          S_shield := fun w hw u hu hadj ↦ by
            apply st.S_shield w hw u _ hadj
            rcases hu with huB | huR
            · exact Or.inl (Finset.mem_sdiff.mpr
                ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp huB).1, (Finset.mem_sdiff.mp huB).2⟩)
            · rcases Finset.mem_insert.mp huR with rfl | huR'
              · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv_bag, hvS⟩)
              · exact Or.inr huR'
          cover := fun x hx ↦ by
            rw [hF_eq] at hx
            rcases Finset.mem_insert.mp hx with hxv | hx'
            · rw [hxv]; exact Or.inr (Or.inl (Finset.mem_insert_self v _))
            · rcases st.cover x hx' with h1 | h2 | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h2))
              · exact Or.inr (Or.inr h3)
          S_card := st.S_card, regs_len := st.regs_len
          a_bound := by
            refine st.a_bound.trans (Finset.card_le_card ?_)
            intro x hx
            rw [Finset.mem_sdiff] at hx ⊢
            rw [hF_eq]
            refine ⟨Finset.mem_insert_of_mem hx.1, ?_⟩
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hrem
            · exact (Finset.mem_sdiff.mp hx.1).2 hv_bag
            · exact hx.2 hrem
          b_bound := st.b_bound }
      else
        -- Heavy cut: `rem'.card = r`; seal `rem'` by adding `T.bag = child.bag.erase v` to `S`.
        let Bnew : Finset V := child.bag.erase v
        let Snew : Finset V := st.S ∪ Bnew
        have hrem'_eq_r : rem'.card = r := by have := st.rem_card; omega
        have hrem'_disj_B : Disjoint rem' Bnew := by
          refine Finset.disjoint_left.mpr fun x hxR hxB ↦ ?_
          rcases Finset.mem_insert.mp hxR with rfl | hxR'
          · exact (Finset.mem_erase.mp hxB).1 rfl
          · exact (Finset.mem_sdiff.mp (st.rem_sub hxR')).2 (Finset.mem_of_mem_erase hxB)
        have hregs_disj_B : ∀ R ∈ st.regs, Disjoint R Bnew := fun R hR ↦
          Finset.disjoint_left.mpr fun x hxR hxB ↦
            (Finset.mem_sdiff.mp (st.regs_sub R hR hxR)).2 (Finset.mem_of_mem_erase hxB)
        { S := Snew, regs := rem' :: st.regs, rem := ∅, P := Bnew, a := st.a + 1, b := st.b
          S_sub := Finset.union_subset st.S_sub
            ((Finset.erase_subset v _).trans child.bag_subset_subtreeVerts)
          P_sub := Finset.subset_union_right
          P_card := hbag_card
          S_inter_bag := Finset.inter_subset_right
          rem_sub := Finset.empty_subset _, rem_disj_S := Finset.disjoint_empty_left _
          rem_card := by simp; omega
          regs_sub := fun R hR ↦ by
            rw [hF_eq]
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact Finset.insert_subset_insert v st.rem_sub
            · exact (st.regs_sub R hR').trans (Finset.subset_insert v _)
          regs_disj_S := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_insert_left.mpr ⟨hvS, st.rem_disj_S⟩, hrem'_disj_B⟩
            · exact Finset.disjoint_union_right.mpr ⟨st.regs_disj_S R hR', hregs_disj_B R hR'⟩
          regs_disj_rem := fun _ _ ↦ Finset.disjoint_empty_right _
          regs_pairwise := List.pairwise_cons.mpr
            ⟨fun R hR ↦ (Finset.disjoint_insert_right.mpr
                ⟨fun h ↦ (Finset.mem_sdiff.mp (st.regs_sub R hR h)).2 hv_bag,
                  st.regs_disj_rem R hR⟩).symm,
              st.regs_pairwise⟩
          regs_card := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · omega
            · exact st.regs_card R hR'
          regs_bdry := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · refine ⟨Bnew ∪ st.P, Finset.union_subset Finset.subset_union_right
                (st.P_sub.trans Finset.subset_union_left), ?_, ?_⟩
              · have := Finset.card_union_le Bnew st.P
                have := st.P_card
                dsimp only [Bnew] at *
                omega
              · intro u hu w hadj
                have hw := hrem'_bdry u hu w hadj
                simp only [Bnew, Finset.mem_union] at hw ⊢
                tauto
            · obtain ⟨B_R, hBS, hBc, hBR⟩ := st.regs_bdry R hR'
              exact ⟨B_R, hBS.trans Finset.subset_union_left, hBc, hBR⟩
          rem_bdry := by simp
          S_shield := by
            intro w _ u hu
            rcases hu with huB | huR
            · exfalso
              exact (Finset.mem_sdiff.mp huB).2
                (Finset.mem_union_right _ (Finset.mem_sdiff.mp huB).1)
            · simp at huR
          cover := fun x hx ↦ by
            rw [hF_eq] at hx
            rcases Finset.mem_insert.mp hx with hxv | hx'
            · rw [hxv]
              exact Or.inr (Or.inr ⟨rem', List.mem_cons_self .., Finset.mem_insert_self v _⟩)
            · rcases st.cover x hx' with h1 | h2 | ⟨R, hR, hxR⟩
              · exact Or.inl (Finset.mem_union_left _ h1)
              · exact Or.inr (Or.inr ⟨rem', List.mem_cons_self .., Finset.mem_insert_of_mem h2⟩)
              · exact Or.inr (Or.inr ⟨R, List.mem_cons_of_mem _ hR, hxR⟩)
          S_card := by
            have h1 := Finset.card_union_le st.S Bnew
            have h2 := st.S_card
            have h3 : (st.a + 1 + st.b) * (k + 1) = (st.a + st.b) * (k + 1) + (k + 1) := by ring
            dsimp only [Snew, Bnew] at *
            omega
          regs_len := by simp only [List.length_cons]; have := st.regs_len; omega
          a_bound := by
            have hdisj : Disjoint ((child.subtreeVerts \ child.bag) \ st.rem) rem' := by
              refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
              rcases Finset.mem_insert.mp h2 with rfl | h2'
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2 hv_bag
              · exact (Finset.mem_sdiff.mp h1).2 h2'
            have hsub : ((child.subtreeVerts \ child.bag) \ st.rem) ∪ rem' ⊆
                (SimpleGraph.NiceTree.forget v child).subtreeVerts \
                  (SimpleGraph.NiceTree.forget v child).bag := by
              rw [hF_eq]
              exact Finset.union_subset (Finset.sdiff_subset.trans (Finset.subset_insert v _))
                (Finset.insert_subset_insert v st.rem_sub)
            have hcard_le := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, hrem'_eq_r] at hcard_le
            simp only [Finset.sdiff_empty]
            have hmul : r * (st.a + 1) = r * st.a + r := by ring
            have := st.a_bound
            omega
          b_bound := by
            have := st.b_bound
            split_ifs at this ⊢ <;> omega }
  | .join left right, hval, hmax, hcov =>
    have hbag_eq : left.bag = right.bag := hval.1
    have hdisjL : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts := hval.2.1
    have hdisjR : Disjoint (right.subtreeVerts \ right.bag) left.subtreeVerts :=
      SimpleGraph.NiceTree.disjoint_join_right hbag_eq hdisjL
    have hbag_card : left.bag.card ≤ k + 1 := le_trans (le_max_left _ _) hmax
    have hmaxL : left.maxBagCard ≤ k + 1 :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmax)
    have hmaxR : right.maxBagCard ≤ k + 1 :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmax)
    have hcovL := subtreeEdgeCovered_join_left hdisjL hcov
    have hcovR := subtreeEdgeCovered_join_right hbag_eq hdisjL hcov
    let stL := buildNiceDivState G r k hr left hval.2.2.1 hmaxL hcovL
    let stR := buildNiceDivState G r k hr right hval.2.2.2 hmaxR hcovR
    have hFL_disj_FR : Disjoint (left.subtreeVerts \ left.bag) (right.subtreeVerts \ right.bag) :=
      hdisjL.mono_right Finset.sdiff_subset
    have hF_eq : (SimpleGraph.NiceTree.join left right).subtreeVerts \
        (SimpleGraph.NiceTree.join left right).bag =
        (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
      ext x
      simp only [SimpleGraph.NiceTree.subtreeVerts, SimpleGraph.NiceTree.bag, Finset.mem_sdiff,
        Finset.mem_union, hbag_eq]
      tauto
    have hremL_disj_SR : Disjoint stL.rem stR.S :=
      hdisjL.mono stL.rem_sub stR.S_sub
    have hremR_disj_SL : Disjoint stR.rem stL.S :=
      hdisjR.mono stR.rem_sub stL.S_sub
    have hremL_disj_remR : Disjoint stL.rem stR.rem :=
      hFL_disj_FR.mono stL.rem_sub stR.rem_sub
    have hregsL_disj_SR : ∀ R ∈ stL.regs, Disjoint R stR.S := fun R hR ↦
      hdisjL.mono (stL.regs_sub R hR) stR.S_sub
    have hregsR_disj_SL : ∀ R ∈ stR.regs, Disjoint R stL.S := fun R hR ↦
      hdisjR.mono (stR.regs_sub R hR) stL.S_sub
    have hregsL_disj_remR : ∀ R ∈ stL.regs, Disjoint R stR.rem := fun R hR ↦
      hFL_disj_FR.mono (stL.regs_sub R hR) stR.rem_sub
    have hregsR_disj_remL : ∀ R ∈ stR.regs, Disjoint R stL.rem := fun R hR ↦
      hFL_disj_FR.symm.mono (stR.regs_sub R hR) stL.rem_sub
    have hregs_pw : (stL.regs ++ stR.regs).Pairwise Disjoint :=
      List.pairwise_append.mpr ⟨stL.regs_pairwise, stR.regs_pairwise, fun R₁ h₁ R₂ h₂ ↦
        hFL_disj_FR.mono (stL.regs_sub R₁ h₁) (stR.regs_sub R₂ h₂)⟩
    let Scomb : Finset V := stL.S ∪ stR.S
    let remComb : Finset V := stL.rem ∪ stR.rem
    -- Helper: vertices in `F(left)` have no edge to `F(right)`, and vice versa.
    have hno_LR : ∀ u ∈ left.subtreeVerts \ left.bag, ∀ v ∈ right.subtreeVerts \ right.bag,
        ¬ G.Adj u v := fun u hu v hv hadj ↦
      Finset.disjoint_left.mp hdisjR hv (subtreeEdgeCovered_adj_mem hcovL hu hadj)
    if hbig : r ≤ remComb.card then
      -- Case 4c (Heavy cut): emit `stL.rem` and `stR.rem` separately and cut at `left.bag`.
      let Snew : Finset V := Scomb ∪ left.bag
      have hremL_disj_B : Disjoint stL.rem left.bag :=
        Finset.disjoint_left.mpr fun x hx hb ↦ (Finset.mem_sdiff.mp (stL.rem_sub hx)).2 hb
      have hremR_disj_B : Disjoint stR.rem left.bag :=
        Finset.disjoint_left.mpr fun x hx hb ↦
          (Finset.mem_sdiff.mp (stR.rem_sub hx)).2 (hbag_eq ▸ hb)
      have hregs_disj_B : ∀ R ∈ stL.regs ++ stR.regs, Disjoint R left.bag := by
        intro R hR
        rcases List.mem_append.mp hR with hL | hR'
        · exact Finset.disjoint_left.mpr fun x hx hb ↦
            (Finset.mem_sdiff.mp (stL.regs_sub R hL hx)).2 hb
        · exact Finset.disjoint_left.mpr fun x hx hb ↦
            (Finset.mem_sdiff.mp (stR.regs_sub R hR' hx)).2 (hbag_eq ▸ hb)
      { S := Snew, regs := stL.rem :: stR.rem :: (stL.regs ++ stR.regs), rem := ∅, P := left.bag
        a := stL.a + stR.a + 1, b := stL.b + stR.b
        S_sub := Finset.union_subset
          (Finset.union_subset (stL.S_sub.trans Finset.subset_union_left)
            (stR.S_sub.trans Finset.subset_union_right))
          (left.bag_subset_subtreeVerts.trans Finset.subset_union_left)
        P_sub := Finset.subset_union_right, P_card := hbag_card
        S_inter_bag := Finset.inter_subset_right
        rem_sub := Finset.empty_subset _, rem_disj_S := Finset.disjoint_empty_left _
        rem_card := by simp; omega
        regs_sub := fun R hR ↦ by
          rw [hF_eq]
          rcases List.mem_cons.mp hR with rfl | hR1
          · exact stL.rem_sub.trans Finset.subset_union_left
          · rcases List.mem_cons.mp hR1 with rfl | hR2
            · exact stR.rem_sub.trans Finset.subset_union_right
            · rcases List.mem_append.mp hR2 with hL | hR'
              · exact (stL.regs_sub R hL).trans Finset.subset_union_left
              · exact (stR.regs_sub R hR').trans Finset.subset_union_right
        regs_disj_S := fun R hR ↦ by
          rcases List.mem_cons.mp hR with rfl | hR1
          · exact Finset.disjoint_union_right.mpr
              ⟨Finset.disjoint_union_right.mpr ⟨stL.rem_disj_S, hremL_disj_SR⟩, hremL_disj_B⟩
          · rcases List.mem_cons.mp hR1 with rfl | hR2
            · exact Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_union_right.mpr ⟨hremR_disj_SL, stR.rem_disj_S⟩, hremR_disj_B⟩
            · refine Finset.disjoint_union_right.mpr ⟨?_, hregs_disj_B R hR2⟩
              rcases List.mem_append.mp hR2 with hL | hR'
              · exact Finset.disjoint_union_right.mpr ⟨stL.regs_disj_S R hL, hregsL_disj_SR R hL⟩
              · exact Finset.disjoint_union_right.mpr ⟨hregsR_disj_SL R hR', stR.regs_disj_S R hR'⟩
        regs_disj_rem := fun _ _ ↦ Finset.disjoint_empty_right _
        regs_pairwise := List.pairwise_cons.mpr ⟨fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact hremL_disj_remR
            · rcases List.mem_append.mp hR' with hL | hR''
              · exact (stL.regs_disj_rem R hL).symm
              · exact (hregsR_disj_remL R hR'').symm,
          List.pairwise_cons.mpr ⟨fun R hR ↦ by
            rcases List.mem_append.mp hR with hL | hR''
            · exact (hregsL_disj_remR R hL).symm
            · exact (stR.regs_disj_rem R hR'').symm, hregs_pw⟩⟩
        regs_card := fun R hR ↦ by
          rcases List.mem_cons.mp hR with rfl | hR1
          · exact le_of_lt stL.rem_card
          · rcases List.mem_cons.mp hR1 with rfl | hR2
            · exact le_of_lt stR.rem_card
            · rcases List.mem_append.mp hR2 with hL | hR'
              · exact stL.regs_card R hL
              · exact stR.regs_card R hR'
        regs_bdry := fun R hR ↦ by
          rcases List.mem_cons.mp hR with rfl | hR1
          · refine ⟨left.bag ∪ stL.P, Finset.union_subset Finset.subset_union_right
              (stL.P_sub.trans (Finset.subset_union_left.trans Finset.subset_union_left)), ?_, ?_⟩
            · have := Finset.card_union_le left.bag stL.P; have := stL.P_card; omega
            · intro u hu w hadj
              have hw := stL.rem_bdry u hu w hadj
              simp only [Finset.mem_union] at hw ⊢; tauto
          · rcases List.mem_cons.mp hR1 with rfl | hR2
            · refine ⟨left.bag ∪ stR.P, Finset.union_subset Finset.subset_union_right
                (stR.P_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)), ?_,
                  ?_⟩
              · have := Finset.card_union_le left.bag stR.P; have := stR.P_card; omega
              · intro u hu w hadj
                have hw := stR.rem_bdry u hu w hadj
                rw [← hbag_eq] at hw
                simp only [Finset.mem_union] at hw ⊢; tauto
            · rcases List.mem_append.mp hR2 with hL | hR'
              · obtain ⟨B_R, hBS, hBc, hBR⟩ := stL.regs_bdry R hL
                exact ⟨B_R, hBS.trans (Finset.subset_union_left.trans Finset.subset_union_left),
                  hBc, hBR⟩
              · obtain ⟨B_R, hBS, hBc, hBR⟩ := stR.regs_bdry R hR'
                exact ⟨B_R, hBS.trans (Finset.subset_union_right.trans Finset.subset_union_left),
                  hBc, hBR⟩
        rem_bdry := by simp
        S_shield := fun _ _ _ hu ↦ by
          rcases hu with huB | huR
          · exact absurd (Finset.mem_union_right _ (Finset.mem_sdiff.mp huB).1)
              (Finset.mem_sdiff.mp huB).2
          · simp at huR
        cover := fun x hx ↦ by
          rw [hF_eq] at hx
          rcases Finset.mem_union.mp hx with hxL | hxR
          · rcases stL.cover x hxL with h1 | h2 | ⟨R, hR, hxR'⟩
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
            · exact Or.inr (Or.inr ⟨stL.rem, List.mem_cons_self .., h2⟩)
            · exact Or.inr (Or.inr ⟨R, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_left _ hR)), hxR'⟩)
          · rcases stR.cover x hxR with h1 | h2 | ⟨R, hR, hxR'⟩
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
            · exact Or.inr (Or.inr ⟨stR.rem, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2⟩)
            · exact Or.inr (Or.inr ⟨R, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ hR)), hxR'⟩)
        S_card := by
          have h1 := Finset.card_union_le Scomb left.bag
          have h2 := Finset.card_union_le stL.S stR.S
          have hL := stL.S_card; have hR := stR.S_card
          have hmul : (stL.a + stR.a + 1 + (stL.b + stR.b)) * (k + 1) =
              (stL.a + stL.b) * (k + 1) + (stR.a + stR.b) * (k + 1) + (k + 1) := by ring
          dsimp only [Snew, Scomb] at *
          omega
        regs_len := by
          simp only [List.length_cons, List.length_append]
          have := stL.regs_len; have := stR.regs_len; omega
        a_bound := by
          let A1 := (left.subtreeVerts \ left.bag) \ stL.rem
          let A2 := (right.subtreeVerts \ right.bag) \ stR.rem
          have hd12 : Disjoint A1 A2 := hFL_disj_FR.mono Finset.sdiff_subset Finset.sdiff_subset
          have hd13 : Disjoint A1 remComb := Finset.disjoint_union_right.mpr
            ⟨Finset.sdiff_disjoint, hFL_disj_FR.mono Finset.sdiff_subset stR.rem_sub⟩
          have hd23 : Disjoint A2 remComb := Finset.disjoint_union_right.mpr
            ⟨hFL_disj_FR.symm.mono Finset.sdiff_subset stL.rem_sub, Finset.sdiff_disjoint⟩
          have hsub : (A1 ∪ A2) ∪ remComb ⊆
              (SimpleGraph.NiceTree.join left right).subtreeVerts \
                (SimpleGraph.NiceTree.join left right).bag := by
            rw [hF_eq]
            exact Finset.union_subset
              (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
                (Finset.sdiff_subset.trans Finset.subset_union_right))
              (Finset.union_subset (stL.rem_sub.trans Finset.subset_union_left)
                (stR.rem_sub.trans Finset.subset_union_right))
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            Finset.card_union_of_disjoint hd12] at hcard_le
          simp only [Finset.sdiff_empty]
          have hmul : r * (stL.a + stR.a + 1) = r * stL.a + r * stR.a + r := by ring
          have := stL.a_bound; have := stR.a_bound
          dsimp only [A1, A2, remComb] at *
          omega
        b_bound := by
          have hL := stL.b_bound; have hR := stR.b_bound
          split_ifs at hL hR ⊢ <;> omega }
    else
      have hremComb_lt : remComb.card < r := by omega
      if hboth : stL.P.Nonempty ∧ stR.P.Nonempty then
        -- Case 4d (Merge cut): both branches have active portals; merge `remComb` as one region
        -- and cut at `left.bag`.
        let Snew : Finset V := Scomb ∪ left.bag
        have hremComb_disj_B : Disjoint remComb left.bag := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun x hx hb ↦ (Finset.mem_sdiff.mp (stL.rem_sub hx)).2 hb,
           Finset.disjoint_left.mpr fun x hx hb ↦
             (Finset.mem_sdiff.mp (stR.rem_sub hx)).2 (hbag_eq ▸ hb)⟩
        have hregs_disj_B : ∀ R ∈ stL.regs ++ stR.regs, Disjoint R left.bag := by
          intro R hR
          rcases List.mem_append.mp hR with hL | hR'
          · exact Finset.disjoint_left.mpr fun x hx hb ↦
              (Finset.mem_sdiff.mp (stL.regs_sub R hL hx)).2 hb
          · exact Finset.disjoint_left.mpr fun x hx hb ↦
              (Finset.mem_sdiff.mp (stR.regs_sub R hR' hx)).2 (hbag_eq ▸ hb)
        { S := Snew, regs := remComb :: (stL.regs ++ stR.regs), rem := ∅, P := left.bag
          a := stL.a + stR.a, b := stL.b + stR.b + 1
          S_sub := Finset.union_subset
            (Finset.union_subset (stL.S_sub.trans Finset.subset_union_left)
              (stR.S_sub.trans Finset.subset_union_right))
            (left.bag_subset_subtreeVerts.trans Finset.subset_union_left)
          P_sub := Finset.subset_union_right, P_card := hbag_card
          S_inter_bag := Finset.inter_subset_right
          rem_sub := Finset.empty_subset _, rem_disj_S := Finset.disjoint_empty_left _
          rem_card := by simp; omega
          regs_sub := fun R hR ↦ by
            rw [hF_eq]
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact Finset.union_subset (stL.rem_sub.trans Finset.subset_union_left)
                (stR.rem_sub.trans Finset.subset_union_right)
            · rcases List.mem_append.mp hR' with hL | hR''
              · exact (stL.regs_sub R hL).trans Finset.subset_union_left
              · exact (stR.regs_sub R hR'').trans Finset.subset_union_right
          regs_disj_S := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_right.mpr ⟨stL.rem_disj_S, hremL_disj_SR⟩,
                   Finset.disjoint_union_right.mpr ⟨hremR_disj_SL, stR.rem_disj_S⟩⟩,
                  hremComb_disj_B⟩
            · refine Finset.disjoint_union_right.mpr ⟨?_, hregs_disj_B R hR'⟩
              rcases List.mem_append.mp hR' with hL | hR''
              · exact Finset.disjoint_union_right.mpr ⟨stL.regs_disj_S R hL, hregsL_disj_SR R hL⟩
              · exact Finset.disjoint_union_right.mpr
                  ⟨hregsR_disj_SL R hR'', stR.regs_disj_S R hR''⟩
          regs_disj_rem := fun _ _ ↦ Finset.disjoint_empty_right _
          regs_pairwise := List.pairwise_cons.mpr ⟨fun R hR ↦ by
              rcases List.mem_append.mp hR with hL | hR'
              · exact Finset.disjoint_union_left.mpr
                  ⟨(stL.regs_disj_rem R hL).symm, (hregsL_disj_remR R hL).symm⟩
              · exact Finset.disjoint_union_left.mpr
                  ⟨(hregsR_disj_remL R hR').symm, (stR.regs_disj_rem R hR').symm⟩,
            hregs_pw⟩
          regs_card := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact le_of_lt hremComb_lt
            · rcases List.mem_append.mp hR' with hL | hR''
              · exact stL.regs_card R hL
              · exact stR.regs_card R hR''
          regs_bdry := fun R hR ↦ by
            rcases List.mem_cons.mp hR with rfl | hR'
            · refine ⟨left.bag ∪ stL.P ∪ stR.P,
                Finset.union_subset
                  (Finset.union_subset Finset.subset_union_right
                    (stL.P_sub.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
                  (stR.P_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)),
                ?_, ?_⟩
              · have h1 := Finset.card_union_le (left.bag ∪ stL.P) stR.P
                have h2 := Finset.card_union_le left.bag stL.P
                have := stL.P_card; have := stR.P_card; omega
              · intro u hu w hadj
                rcases Finset.mem_union.mp hu with huL | huR
                · have hw := stL.rem_bdry u huL w hadj
                  simp only [remComb, Finset.mem_union] at hw ⊢; tauto
                · have hw := stR.rem_bdry u huR w hadj
                  rw [← hbag_eq] at hw
                  simp only [remComb, Finset.mem_union] at hw ⊢; tauto
            · rcases List.mem_append.mp hR' with hL | hR''
              · obtain ⟨B_R, hBS, hBc, hBR⟩ := stL.regs_bdry R hL
                exact ⟨B_R, hBS.trans (Finset.subset_union_left.trans Finset.subset_union_left),
                  hBc, hBR⟩
              · obtain ⟨B_R, hBS, hBc, hBR⟩ := stR.regs_bdry R hR''
                exact ⟨B_R, hBS.trans (Finset.subset_union_right.trans Finset.subset_union_left),
                  hBc, hBR⟩
          rem_bdry := by simp
          S_shield := fun _ _ _ hu ↦ by
            rcases hu with huB | huR
            · exact absurd (Finset.mem_union_right _ (Finset.mem_sdiff.mp huB).1)
                (Finset.mem_sdiff.mp huB).2
            · simp at huR
          cover := fun x hx ↦ by
            rw [hF_eq] at hx
            rcases Finset.mem_union.mp hx with hxL | hxR
            · rcases stL.cover x hxL with h1 | h2 | ⟨R, hR, hxR'⟩
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
              · exact Or.inr (Or.inr ⟨remComb, List.mem_cons_self .., Finset.mem_union_left _ h2⟩)
              · exact Or.inr (Or.inr ⟨R, List.mem_cons_of_mem _ (List.mem_append_left _ hR), hxR'⟩)
            · rcases stR.cover x hxR with h1 | h2 | ⟨R, hR, hxR'⟩
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
              · exact Or.inr (Or.inr ⟨remComb, List.mem_cons_self .., Finset.mem_union_right _ h2⟩)
              · exact Or.inr (Or.inr ⟨R, List.mem_cons_of_mem _ (List.mem_append_right _ hR), hxR'⟩)
          S_card := by
            have h1 := Finset.card_union_le Scomb left.bag
            have h2 := Finset.card_union_le stL.S stR.S
            have hL := stL.S_card; have hR := stR.S_card
            have hmul : (stL.a + stR.a + (stL.b + stR.b + 1)) * (k + 1) =
                (stL.a + stL.b) * (k + 1) + (stR.a + stR.b) * (k + 1) + (k + 1) := by ring
            dsimp only [Snew, Scomb] at *
            omega
          regs_len := by
            simp only [List.length_cons, List.length_append]
            have := stL.regs_len; have := stR.regs_len; omega
          a_bound := by
            let A1 := (left.subtreeVerts \ left.bag) \ stL.rem
            let A2 := (right.subtreeVerts \ right.bag) \ stR.rem
            have hd12 : Disjoint A1 A2 := hFL_disj_FR.mono Finset.sdiff_subset Finset.sdiff_subset
            have hsub : A1 ∪ A2 ⊆ (SimpleGraph.NiceTree.join left right).subtreeVerts \
                (SimpleGraph.NiceTree.join left right).bag := by
              rw [hF_eq]
              exact Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
                (Finset.sdiff_subset.trans Finset.subset_union_right)
            have hcard_le := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hd12] at hcard_le
            simp only [Finset.sdiff_empty]
            have hmul : r * (stL.a + stR.a) = r * stL.a + r * stR.a := by ring
            have := stL.a_bound; have := stR.a_bound
            dsimp only [A1, A2] at *
            omega
          b_bound := by
            have hL := stL.b_bound; have hR := stR.b_bound
            simp only [hboth.1, hboth.2, ite_true] at hL hR
            split_ifs <;> omega }
      else
        -- Case 4a/4b: at most one branch has a nonempty portal, and `remComb.card < r`; no cut!
        let Pnew : Finset V := stL.P ∪ stR.P
        have hP_or : stL.P = ∅ ∨ stR.P = ∅ := by
          by_contra h
          push Not at h
          exact hboth h
        have hP_card : Pnew.card ≤ k + 1 := by
          rcases hP_or with hL | hR
          · simp [Pnew, hL, stR.P_card]
          · simp [Pnew, hR, stL.P_card]
        { S := Scomb, regs := stL.regs ++ stR.regs, rem := remComb, P := Pnew
          a := stL.a + stR.a, b := stL.b + stR.b
          S_sub := Finset.union_subset (stL.S_sub.trans Finset.subset_union_left)
            (stR.S_sub.trans Finset.subset_union_right)
          P_sub := Finset.union_subset (stL.P_sub.trans Finset.subset_union_left)
            (stR.P_sub.trans Finset.subset_union_right)
          P_card := hP_card
          S_inter_bag := fun x hx ↦ by
            simp only [SimpleGraph.NiceTree.bag, Finset.mem_inter, Finset.mem_union, Scomb,
              Pnew] at hx ⊢
            rcases hx.1 with hxL | hxR
            · exact Or.inl (stL.S_inter_bag (Finset.mem_inter.mpr ⟨hxL, hx.2⟩))
            · exact Or.inr (stR.S_inter_bag (Finset.mem_inter.mpr ⟨hxR, hbag_eq ▸ hx.2⟩))
          rem_sub := by
            rw [hF_eq]
            exact Finset.union_subset (stL.rem_sub.trans Finset.subset_union_left)
              (stR.rem_sub.trans Finset.subset_union_right)
          rem_disj_S := Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨stL.rem_disj_S, hremL_disj_SR⟩,
             Finset.disjoint_union_right.mpr ⟨hremR_disj_SL, stR.rem_disj_S⟩⟩
          rem_card := hremComb_lt
          regs_sub := fun R hR ↦ by
            rw [hF_eq]
            rcases List.mem_append.mp hR with hL | hR'
            · exact (stL.regs_sub R hL).trans Finset.subset_union_left
            · exact (stR.regs_sub R hR').trans Finset.subset_union_right
          regs_disj_S := fun R hR ↦ by
            rcases List.mem_append.mp hR with hL | hR'
            · exact Finset.disjoint_union_right.mpr ⟨stL.regs_disj_S R hL, hregsL_disj_SR R hL⟩
            · exact Finset.disjoint_union_right.mpr ⟨hregsR_disj_SL R hR', stR.regs_disj_S R hR'⟩
          regs_disj_rem := fun R hR ↦ by
            rcases List.mem_append.mp hR with hL | hR'
            · exact Finset.disjoint_union_right.mpr ⟨stL.regs_disj_rem R hL, hregsL_disj_remR R hL⟩
            · exact Finset.disjoint_union_right.mpr ⟨hregsR_disj_remL R hR',
              stR.regs_disj_rem R hR'⟩
          regs_pairwise := hregs_pw
          regs_card := fun R hR ↦ by
            rcases List.mem_append.mp hR with hL | hR'
            · exact stL.regs_card R hL
            · exact stR.regs_card R hR'
          regs_bdry := fun R hR ↦ by
            rcases List.mem_append.mp hR with hL | hR'
            · obtain ⟨B_R, hBS, hBc, hBR⟩ := stL.regs_bdry R hL
              exact ⟨B_R, hBS.trans Finset.subset_union_left, hBc, hBR⟩
            · obtain ⟨B_R, hBS, hBc, hBR⟩ := stR.regs_bdry R hR'
              exact ⟨B_R, hBS.trans Finset.subset_union_right, hBc, hBR⟩
          rem_bdry := fun u hu w hadj ↦ by
            rcases Finset.mem_union.mp hu with huL | huR
            · have hw := stL.rem_bdry u huL w hadj
              simp only [SimpleGraph.NiceTree.bag, remComb, Pnew, Finset.mem_union] at hw ⊢; tauto
            · have hw := stR.rem_bdry u huR w hadj
              rw [← hbag_eq] at hw
              simp only [SimpleGraph.NiceTree.bag, remComb, Pnew, Finset.mem_union] at hw ⊢; tauto
          S_shield := fun w hw u hu hadj ↦ by
            rw [Finset.mem_sdiff] at hw
            have hwNotL : w ∉ stL.P := fun h ↦ hw.2 (Finset.mem_union_left _ h)
            have hwNotR : w ∉ stR.P := fun h ↦ hw.2 (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp hw.1 with hwL | hwR
            · have hwFL : w ∈ left.subtreeVerts \ left.bag := Finset.mem_sdiff.mpr
                ⟨stL.S_sub hwL, fun hb ↦ hwNotL (stL.S_inter_bag (Finset.mem_inter.mpr ⟨hwL, hb⟩))⟩
              rcases hu with huB | huR
              · rw [Finset.mem_sdiff] at huB
                exact stL.S_shield w (Finset.mem_sdiff.mpr ⟨hwL, hwNotL⟩) u
                  (Or.inl (Finset.mem_sdiff.mpr ⟨huB.1, fun h ↦ huB.2 (Finset.mem_union_left _ h)⟩))
                  hadj
              · rcases Finset.mem_union.mp huR with huRL | huRR
                · exact stL.S_shield w (Finset.mem_sdiff.mpr ⟨hwL, hwNotL⟩) u (Or.inr huRL) hadj
                · exact hno_LR w hwFL u (stR.rem_sub huRR) hadj
            · have hwFR : w ∈ right.subtreeVerts \ right.bag := Finset.mem_sdiff.mpr
                ⟨stR.S_sub hwR, fun hb ↦ hwNotR (stR.S_inter_bag (Finset.mem_inter.mpr ⟨hwR, hb⟩))⟩
              rcases hu with huB | huR
              · rw [Finset.mem_sdiff] at huB
                exact stR.S_shield w (Finset.mem_sdiff.mpr ⟨hwR, hwNotR⟩) u
                  (Or.inl (Finset.mem_sdiff.mpr
                    ⟨hbag_eq ▸ huB.1, fun h ↦ huB.2 (Finset.mem_union_right _ h)⟩)) hadj
              · rcases Finset.mem_union.mp huR with huRL | huRR
                · exact hno_LR u (stL.rem_sub huRL) w hwFR hadj.symm
                · exact stR.S_shield w (Finset.mem_sdiff.mpr ⟨hwR, hwNotR⟩) u (Or.inr huRR) hadj
          cover := fun x hx ↦ by
            rw [hF_eq] at hx
            rcases Finset.mem_union.mp hx with hxL | hxR
            · rcases stL.cover x hxL with h1 | h2 | ⟨R, hR, hxR'⟩
              · exact Or.inl (Finset.mem_union_left _ h1)
              · exact Or.inr (Or.inl (Finset.mem_union_left _ h2))
              · exact Or.inr (Or.inr ⟨R, List.mem_append_left _ hR, hxR'⟩)
            · rcases stR.cover x hxR with h1 | h2 | ⟨R, hR, hxR'⟩
              · exact Or.inl (Finset.mem_union_right _ h1)
              · exact Or.inr (Or.inl (Finset.mem_union_right _ h2))
              · exact Or.inr (Or.inr ⟨R, List.mem_append_right _ hR, hxR'⟩)
          S_card := by
            have h1 := Finset.card_union_le stL.S stR.S
            have hL := stL.S_card; have hR := stR.S_card
            have hmul : (stL.a + stR.a + (stL.b + stR.b)) * (k + 1) =
                (stL.a + stL.b) * (k + 1) + (stR.a + stR.b) * (k + 1) := by ring
            dsimp only [Scomb] at *
            omega
          regs_len := by
            simp only [List.length_append]
            have := stL.regs_len; have := stR.regs_len; omega
          a_bound := by
            let A1 := (left.subtreeVerts \ left.bag) \ stL.rem
            let A2 := (right.subtreeVerts \ right.bag) \ stR.rem
            have hd12 : Disjoint A1 A2 := hFL_disj_FR.mono Finset.sdiff_subset Finset.sdiff_subset
            have hsub : A1 ∪ A2 ⊆
                ((SimpleGraph.NiceTree.join left right).subtreeVerts \
                  (SimpleGraph.NiceTree.join left right).bag) \ remComb := by
              intro x hx
              rw [Finset.mem_sdiff, hF_eq]
              rcases Finset.mem_union.mp hx with h1 | h2
              · rw [Finset.mem_sdiff] at h1
                refine ⟨Finset.mem_union_left _ h1.1, fun hrem ↦ ?_⟩
                rcases Finset.mem_union.mp hrem with hL | hR
                · exact h1.2 hL
                · exact Finset.disjoint_left.mp hFL_disj_FR h1.1 (stR.rem_sub hR)
              · rw [Finset.mem_sdiff] at h2
                refine ⟨Finset.mem_union_right _ h2.1, fun hrem ↦ ?_⟩
                rcases Finset.mem_union.mp hrem with hL | hR
                · exact Finset.disjoint_left.mp hFL_disj_FR (stL.rem_sub hL) h2.1
                · exact h2.2 hR
            have hcard_le := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hd12] at hcard_le
            have hmul : r * (stL.a + stR.a) = r * stL.a + r * stR.a := by ring
            have := stL.a_bound; have := stR.a_bound
            dsimp only [A1, A2] at *
            omega
          b_bound := by
            have hL := stL.b_bound; have hR := stR.b_bound
            rcases hP_or with hLe | hRe
            · simp only [Pnew, hLe, Finset.empty_union, Finset.not_nonempty_empty,
              ite_false] at hL ⊢
              split_ifs at hR ⊢ <;> omega
            · simp only [Pnew, hRe, Finset.union_empty, Finset.not_nonempty_empty,
              ite_false] at hR ⊢
              split_ifs at hL ⊢ <;> omega }

end NiceTreeDivision

section TreewidthMain

/-- Generalization of Lemma 4.4 of Erlebach et al. (`main.tex:416-418`), arbitrary `1 ≤ r ≤ n`:
every finite graph of treewidth at most `k` (`k ≥ 1`) admits a strict `(r, 6k)`-division with
strictness constant `4`. -/
theorem exists_strictDivision_of_treewidth_general {V : Type u} [Fintype V]
    (G : SimpleGraph V) {r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V)
    (htw : G.treewidth ≤ k) :
    ∃ D : RBDivision G r (6 * k), D.IsStrict 4 := by
  classical
  obtain ⟨_, TD, hTD_w⟩ := G.exists_width_eq_treewidth
  obtain ⟨N, hNw, _⟩ := TD.exists_niceTreeDecomposition
  have hmax : N.tree.maxBagCard ≤ k + 1 :=
    (SimpleGraph.NiceTreeDecomposition.width_le_iff N).mp (hNw.trans (hTD_w ▸ htw))
  have hcov : SubtreeEdgeCovered G N.tree := fun u _ w hadj ↦ N.exists_adj_mem_bag hadj
  let st := buildNiceDivState G r k hr N.tree N.localValid hmax hcov
  have hF_univ : N.tree.subtreeVerts \ N.tree.bag = Finset.univ := by
    ext v; simp [N.bag_root, N.exists_mem_bag v]
  let allRegsList : List (Finset V) := st.rem :: st.regs
  have hall_pw : allRegsList.Pairwise Disjoint :=
    List.pairwise_cons.mpr ⟨fun R hR ↦ (st.regs_disj_rem R hR).symm, st.regs_pairwise⟩
  have hall_disj : ∀ R₁ ∈ allRegsList, ∀ R₂ ∈ allRegsList, R₁ ≠ R₂ → Disjoint R₁ R₂ := by
    intro R₁ h₁ R₂ h₂ hne
    have hpw : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
        ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
      intro L hL
      induction L with
      | nil => simp
      | cons X xs ih =>
        obtain ⟨hX, hxs⟩ := List.pairwise_cons.mp hL
        intro A hA B hB hne'
        rcases List.mem_cons.mp hA with rfl | hA' <;>
          rcases List.mem_cons.mp hB with rfl | hB'
        · exact absurd rfl hne'
        · exact hX B hB'
        · exact (hX A hA').symm
        · exact ih hxs A hA' B hB' hne'
    exact hpw allRegsList hall_pw R₁ h₁ R₂ h₂ hne
  have hall_bdry : ∀ R ∈ allRegsList, ∃ B_R : Finset V, B_R ⊆ st.S ∧ B_R.card ≤ 3 * (k + 1) ∧
      ∀ u ∈ R, ∀ w : V, G.Adj u w → w ∈ R ∪ B_R := by
    intro R hR
    rcases List.mem_cons.mp hR with rfl | hR'
    · refine ⟨st.P, st.P_sub, by have := st.P_card; omega, fun u hu w hadj ↦ ?_⟩
      have hw := st.rem_bdry u hu w hadj
      simpa [N.bag_root] using hw
    · exact st.regs_bdry R hR'
  have hall_disj_S : ∀ R ∈ allRegsList, Disjoint R st.S := by
    intro R hR
    rcases List.mem_cons.mp hR with rfl | hR'
    · exact st.rem_disj_S
    · exact st.regs_disj_S R hR'
  let D : RBDivision G r (6 * k) :=
    { sep := st.S
      regions := allRegsList.toFinset
      disjoint_sep := fun R hR ↦ hall_disj_S R (List.mem_toFinset.mp hR)
      pairwise_disjoint := fun R₁ h₁ R₂ h₂ hne ↦
        hall_disj R₁ (List.mem_toFinset.mp h₁) R₂ (List.mem_toFinset.mp h₂) hne
      cover := fun v hvS ↦ by
        have hvF : v ∈ N.tree.subtreeVerts \ N.tree.bag := by rw [hF_univ]; exact Finset.mem_univ v
        rcases st.cover v hvF with h1 | h2 | ⟨R, hR, hvR⟩
        · exact absurd h1 hvS
        · exact ⟨st.rem, List.mem_toFinset.mpr (List.mem_cons_self ..), h2⟩
        · exact ⟨R, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hR), hvR⟩
      card_region_le := fun R hR ↦ by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hR) with rfl | hR'
        · exact le_of_lt st.rem_card
        · exact st.regs_card R hR'
      card_boundary_le := fun R hR ↦ by
        obtain ⟨B_R, _, hBc, hBR⟩ := hall_bdry R (List.mem_toFinset.mp hR)
        have hsub : regionBoundary G st.S R ⊆ B_R := by
          intro s hs
          obtain ⟨hsS, u, huR, hadj⟩ := mem_regionBoundary_iff.mp hs
          rcases Finset.mem_union.mp (hBR u huR s hadj) with hsR | hsB
          · exact absurd hsS (Finset.disjoint_left.mp (hall_disj_S R (List.mem_toFinset.mp hR)) hsR)
          · exact hsB
        calc (regionBoundary G st.S R).card ≤ B_R.card := Finset.card_le_card hsub
          _ ≤ 3 * (k + 1) := hBc
          _ ≤ 6 * k := by omega
      no_cross_edges := fun R₁ h₁ R₂ h₂ hne u hu v hv hadj ↦ by
        obtain ⟨B_R, hBS, _, hBR⟩ := hall_bdry R₁ (List.mem_toFinset.mp h₁)
        rcases Finset.mem_union.mp (hBR u hu v hadj) with hv1 | hvB
        · exact Finset.disjoint_left.mp
            (hall_disj R₁ (List.mem_toFinset.mp h₁) R₂ (List.mem_toFinset.mp h₂) hne) hv1 hv
        · exact Finset.disjoint_left.mp
            (hall_disj_S R₂ (List.mem_toFinset.mp h₂)) hv (hBS hvB) }
  refine ⟨D, ?_⟩
  rw [RBDivision.isStrict_iff]
  set n := Fintype.card V
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_le : r * st.a ≤ n := by
    have h1 := st.a_bound
    have h2 : ((N.tree.subtreeVerts \ N.tree.bag) \ st.rem).card ≤ n := by
      rw [hF_univ]; exact Finset.card_le_univ _
    omega
  have hb_le_a : st.b ≤ st.a := by have := st.b_bound; split_ifs at this <;> omega
  have ha_real : (st.a : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_rpos]
    have hnat : (r : ℝ) * (st.a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le
    linarith
  have h1_le_nr : (1 : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
    rw [one_le_div hr_rpos]; exact_mod_cast hrn
  constructor
  · have hlen : D.regions.card ≤ 1 + 3 * st.a := by
      have h1 : D.regions.card ≤ allRegsList.length := List.toFinset_card_le _
      have h2 : allRegsList.length = st.regs.length + 1 := rfl
      have h3 := st.regs_len
      omega
    have hlen_r : (D.regions.card : ℝ) ≤ 1 + 3 * (st.a : ℝ) := by exact_mod_cast hlen
    have hsplit : 4 * (n : ℝ) / (r : ℝ) = (n : ℝ) / (r : ℝ) + 3 * ((n : ℝ) / (r : ℝ)) := by ring
    linarith
  · have hsep_nat : D.sep.card ≤ 2 * st.a * (k + 1) := by
      have h1 := st.S_card
      have h2 : (st.a + st.b) * (k + 1) ≤ 2 * st.a * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (by omega)
      exact h1.trans h2
    have hsep_r : (D.sep.card : ℝ) ≤ 2 * (st.a : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hsep_nat
    have hk1 : ((k : ℝ) + 1) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc (D.sep.card : ℝ) ≤ 2 * (st.a : ℝ) * ((k : ℝ) + 1) := hsep_r
      _ ≤ 2 * ((n : ℝ) / (r : ℝ)) * (2 * (k : ℝ)) :=
          mul_le_mul (by linarith) hk1 (by positivity) (by positivity)
      _ = 4 * (n : ℝ) / (r : ℝ) * (k : ℝ) := by ring
      _ ≤ 4 * (n : ℝ) / (r : ℝ) * ((6 * k : ℕ) : ℝ) := by
          push_cast
          have hnn : 0 ≤ 4 * (n : ℝ) / (r : ℝ) * (k : ℝ) := by positivity
          linarith

/-- Lemma (Generalization of Lemma 4.4 of Erlebach et al., `main.tex:416-418`):
every finite graph on `n ≥ 1` vertices of treewidth at most `k ≥ 1` admits a strict
`(⌈n^(2/3)⌉, 6k)`-division (with strictness constant `4`). -/
theorem exists_strictDivision_of_treewidth {V : Type u} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hn : 1 ≤ Fintype.card V) (hk : 1 ≤ k) (htw : G.treewidth ≤ k) :
    ∃ D : RBDivision G (Nat.ceil ((Fintype.card V : ℝ) ^ ((2 : ℝ) / 3))) (6 * k), D.IsStrict 4 := by
  set n := Fintype.card V
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have hrpow_le_n : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hr1 : 1 ≤ Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have hle : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 0 := by
      have := Nat.le_ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
      rw [h0, Nat.cast_zero] at this
      exact this
    linarith
  have hrn : Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3)) ≤ n := Nat.ceil_le.mpr hrpow_le_n
  exact exists_strictDivision_of_treewidth_general G hk hr1 hrn htw

/-- Theorem 2 (`thm:treewidth_exploration`, `main.tex:134-137` and `main.tex:420-422`):
there exists an absolute constant `C > 0` such that any always-connected temporal graph on `n ≥ 2`
vertices whose underlying graph has treewidth at most `k` (`k ≥ 1`) can be explored by a single
agent in `C * n^(4/3) * k^(11/2) * (log n)^(5/2)` snapshots. -/
theorem treewidth_exploration :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T k : ℕ} (G : TemporalGraph V T),
        2 ≤ Fintype.card V →
        1 ≤ k →
        G.underlying.treewidth ≤ k →
        G.IsAlwaysConnected →
        C * ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3)) * ((k : ℝ) ^ ((11 : ℝ) / 2)) *
          (Real.log (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)) ≤ (T : ℝ) →
        G.IsSingleAgentExplorable := by
  obtain ⟨C₀, hC₀_pos, hsingle⟩ :=
    exploration_of_strictDivision_single_agent_sharp.{u} 4 (by norm_num)
  refine ⟨100000 * C₀, by linarith, ?_⟩
  intro V _ T k G hn2 hk1 htw hconn hT
  set n := Fintype.card V
  set r := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 3))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_r1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    exact h12.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  obtain ⟨D, hstrict⟩ := exists_strictDivision_of_treewidth G.underlying (by omega) hk1 htw
  have hr_ge : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (r : ℝ) := Nat.le_ceil _
  have hr1 : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, Nat.cast_zero] at hr_ge; linarith
  have hr_le_n : r ≤ n := by
    apply Nat.ceil_le.mpr
    calc (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hr_le_2 : (r : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
    have h2 : (r : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsqrt_r : Real.sqrt (r : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsq : Real.sqrt (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((n : ℝ) ^ ((2 : ℝ) / 3)),
        ← Real.rpow_mul (le_of_lt hn_pos)]
      have h2le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      have heq : (2 : ℝ) / 3 * (1 / 2) = 1 / 3 := by norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (le_of_lt hn_pos) _)
    exact (Real.sqrt_le_sqrt hr_le_2).trans hsq
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hΔ_le : G.avgDegree ≤ 2 * (k : ℝ) :=
    (avgDegree_le_two_mul_treewidth G).trans (by exact_mod_cast Nat.mul_le_mul_left 2 htw)
  have hsqrt_Δ : Real.sqrt G.avgDegree ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : Real.sqrt (2 * (k : ℝ)) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (k : ℝ)]
      have h2le : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    exact (Real.sqrt_le_sqrt hΔ_le).trans h1
  have hsqrt_L : Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have hpow_r : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow_r
      rwa [Real.log_pow] at h1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    have hLr : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      have hmono : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hr_le_n)
      have hnat : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        push_cast; nlinarith
      exact hmono.trans hnat
    calc Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ)
        ≤ Real.sqrt (4 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hLr
      _ = Real.sqrt 4 * Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log (n : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn43 : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]
    congr 1; norm_num
  have hk92 : (k : ℝ) ^ 4 * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) ^ ((11 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (k : ℝ) 4, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hk_r1 (by norm_num)
  have hlog52 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
      2 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h32 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (le_of_lt hlogn_pos) (by norm_num)]
      congr 1; norm_num
    have hsplit : Real.log (n : ℝ) ^ ((5 : ℝ) / 2) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
      rw [← Real.rpow_add_one' (le_of_lt hlogn_pos) (by norm_num)]
      congr 1; norm_num
    rw [h32, hsplit]
    have hnn : 0 ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hlogn_pos) _
    nlinarith
  have hterm1 : (n : ℝ) * Real.sqrt (r : ℝ) * ((6 * k : ℕ) : ℝ) ^ 4 * Real.sqrt G.avgDegree *
      Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
      20736 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ ((11 : ℝ) / 2) *
        (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by
    have h6k : ((6 * k : ℕ) : ℝ) ^ 4 = 1296 * (k : ℝ) ^ 4 := by push_cast; ring
    rw [h6k]
    calc (n : ℝ) * Real.sqrt (r : ℝ) * (1296 * (k : ℝ) ^ 4) * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) * (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) * (1296 * (k : ℝ) ^ 4) *
            (2 * (k : ℝ) ^ ((1 : ℝ) / 2)) * (2 * Real.sqrt (Real.log (n : ℝ))) * Real.log (n : ℝ)
              := by
          gcongr
      _ = 10368 * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) * ((k : ℝ) ^ 4 * (k : ℝ) ^ ((1 : ℝ) / 2)) *
            (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
      _ ≤ 10368 * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((k : ℝ) ^ ((11 : ℝ) / 2)) *
            (2 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by
          rw [hn43]
          gcongr
      _ = 20736 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ ((11 : ℝ) / 2) *
            (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by ring
  have hterm2 : (n : ℝ) ^ 2 * ((6 * k : ℕ) : ℝ) * Real.log (n : ℝ) / (r : ℝ) ≤
      24 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ ((11 : ℝ) / 2) *
        (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by
    have hn2r : (n : ℝ) ^ 2 / (r : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have hrp : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
      calc (n : ℝ) ^ 2 / (r : ℝ) ≤ (n : ℝ) ^ 2 / (n : ℝ) ^ ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_left (by positivity) hrp hr_ge
        _ = (n : ℝ) ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
            congr 1; norm_num
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ ((11 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk_r1 (by norm_num : (1 : ℝ) ≤ 11 / 2)
    have hlog_le : Real.log (n : ℝ) ≤ 4 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by
      have h1 : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
        have hsq : ((1 / 4 : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        have h12 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
          by_contra hlt; push Not at hlt
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
          exact absurd (sq_lt_sq' (by linarith) hlt) (not_lt.mpr hsq)
        exact h12.trans (Real.rpow_le_rpow (by norm_num) hlogn_ge (by norm_num))
      have h52 : Real.log (n : ℝ) ^ ((5 : ℝ) / 2) =
          Real.log (n : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (le_of_lt hlogn_pos) (by norm_num)]
        congr 1; norm_num
      rw [h52]
      nlinarith
    push_cast
    calc (n : ℝ) ^ 2 * (6 * (k : ℝ)) * Real.log (n : ℝ) / (r : ℝ)
        = 6 * ((n : ℝ) ^ 2 / (r : ℝ)) * (k : ℝ) * Real.log (n : ℝ) := by ring
      _ ≤ 6 * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((k : ℝ) ^ ((11 : ℝ) / 2)) *
            (4 * (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by gcongr
      _ = 24 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ ((11 : ℝ) / 2) *
            (Real.log (n : ℝ) ^ ((5 : ℝ) / 2))) := by ring
  apply hsingle G D hn2 hr1 (by omega) hconn hstrict
  have hnn : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ ((11 : ℝ) / 2) *
      (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by positivity
  calc C₀ * ((n : ℝ) * Real.sqrt (r : ℝ) * ((6 * k : ℕ) : ℝ) ^ 4 * Real.sqrt G.avgDegree *
          Real.sqrt ((Nat.log 2 r + 1 : ℕ) : ℝ) * Real.log (n : ℝ) +
        (n : ℝ) ^ 2 * ((6 * k : ℕ) : ℝ) * Real.log (n : ℝ) / (r : ℝ))
      ≤ C₀ * (100000 * ((n : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ ((11 : ℝ) / 2) *
          (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
        linarith
    _ = 100000 * C₀ * ((n : ℝ) ^ ((4 : ℝ) / 3)) * ((k : ℝ) ^ ((11 : ℝ) / 2)) *
          (Real.log (n : ℝ) ^ ((5 : ℝ) / 2)) := by ring
    _ ≤ (T : ℝ) := hT

/-- Exact-treewidth form of Theorem 2 (`thm:treewidth_exploration`, `main.tex:420-422`):
for any always-connected temporal graph on `n ≥ 2` vertices with lifetime `T ≥ 1`, its underlying
graph automatically has `treewidth ≥ 1`, so no separate `1 ≤ k` hypothesis is needed. -/
theorem treewidth_exploration_eq :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T : ℕ} (G : TemporalGraph V T),
        1 ≤ T →
        2 ≤ Fintype.card V →
        G.IsAlwaysConnected →
        C * ((Fintype.card V : ℝ) ^ ((4 : ℝ) / 3)) *
          ((G.underlying.treewidth : ℝ) ^ ((11 : ℝ) / 2)) *
          (Real.log (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2)) ≤ (T : ℝ) →
        G.IsSingleAgentExplorable := by
  obtain ⟨C, hC_pos, hmain⟩ := treewidth_exploration.{u}
  refine ⟨C, hC_pos, fun {V} _ {T} G hT1 hn2 hconn hT ↦ ?_⟩
  have htw1 : 1 ≤ G.underlying.treewidth := by
    by_contra h0
    have htw0 : G.underlying.treewidth = 0 := by omega
    have hbot : G.underlying = ⊥ := SimpleGraph.treewidth_eq_zero_iff.mp htw0
    rw [TemporalGraph.isAlwaysConnected_iff] at hconn
    have hconnU : G.underlying.Connected :=
      (hconn ⟨0, by omega⟩).mono (G.le_underlying ⟨0, by omega⟩)
    obtain ⟨v₁, v₂, hne⟩ : ∃ v₁ v₂ : V, v₁ ≠ v₂ := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr hall
      omega
    obtain ⟨p⟩ := hconnU v₁ v₂
    cases p with
    | nil => exact hne rfl
    | cons hadj _ => rw [hbot] at hadj; exact hadj
  exact hmain G hn2 htw1 le_rfl hconn hT

end TreewidthMain

end Papers.arxiv_2602_19657
end
