module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v1), https://arxiv.org/abs/2610.02681v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PositiveDiscrepancy
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2610_02681.GraphDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cluster Editing Bound and Balanced Clique Partitions

This module formalizes the pure graph-editing results from Section 3 of Leyou Xu and Bo Zhou,
*Positive discrepancy of graphs far from Turán graphs* (`arXiv:2610.02681v1`), under standard Lean
axioms:

* `clusterEditDist_le_three_mul_sqrt_card_mul_inducedP3Count`: greedy closed-neighborhood clique
  extraction bounding $\mathrm{ed}_c(G) \le 3 \sqrt{n \, p_3(G)}$
  (Lemma 3.2).
* `clusterEditDist_le_sub_card_mul_add_induce`: vertex-subset isolation bound
  $\mathrm{ed}_c(G) \le (n - |U|) n + \mathrm{ed}_c(G[U])$ used in the proof of Theorem 1.2.
* `balancedClusterEditDist_le_of_clusterEditDist_le`: balancing component sizes of a union of
  cliques to bound $\mathrm{ed}_{bc}(G) \le t + \frac{4 \mathcal{E} n}{k + 1} + \frac{n^2}{k + 1}$
  whenever $\mathcal{E} < \frac{(k + 1) n}{4}$ (Lemma 3.6).
-/

public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2610_02681

/-! ### 1. Shared Incident-Pair and Closed-Neighborhood Helpers -/

/-- Any set of unordered pairs `E` in which every pair contains at least one vertex from `A` has
cardinality at most `#A * Fintype.card V`. -/
private theorem card_sym2_incident_le {V : Type*} [Fintype V]
    (E : Finset (Sym2 V)) (A : Finset V) (hE : ∀ e ∈ E, ∃ a ∈ A, a ∈ e) :
    #E ≤ #A * Fintype.card V := by
  classical
  have hsub : E ⊆ (A ×ˢ (Finset.univ : Finset V)).image (fun p ↦ s(p.1, p.2)) := by
    intro e he
    obtain ⟨a, haA, hae⟩ := hE e he
    rcases e with ⟨u, v⟩
    simp only [Sym2.mem_iff] at hae
    simp only [mem_image, mem_product, mem_univ, and_true, Prod.exists]
    rcases hae with hau | hav
    · subst hau; exact ⟨a, v, haA, rfl⟩
    · subst hav; exact ⟨a, u, haA, Sym2.eq_swap⟩
  calc
    #E ≤ #((A ×ˢ (Finset.univ : Finset V)).image (fun p ↦ s(p.1, p.2))) := card_le_card hsub
    _ ≤ #(A ×ˢ (Finset.univ : Finset V)) := card_image_le
    _ = #A * Fintype.card V := by rw [card_product, card_univ]

/-! ### 2. Greedy Cluster-Editing Bound -/

/-- Number of induced $P_3$ subsets of `H` containing a given vertex `u`. -/
private noncomputable def inducedP3Through {W : Type*} [Fintype W] (H : SimpleGraph W)
    (u : W) : ℕ := by
  classical
  exact #(Finset.univ.filter fun U : Finset W ↦ IsInducedP3 H U ∧ u ∈ U)

/-- Double-counting identity $\sum_{u \in W} p_3(u) = 3 \, p_3(H)$. -/
private theorem sum_inducedP3Through_eq_three_mul {W : Type*} [Fintype W] (H : SimpleGraph W) :
    ∑ u : W, inducedP3Through H u = 3 * inducedP3Count H := by
  classical
  have hpoint : ∀ u : W, inducedP3Through H u =
      ∑ U ∈ Finset.univ.filter (IsInducedP3 H), if u ∈ U then 1 else 0 := by
    intro u
    unfold inducedP3Through
    rw [sum_boole, Nat.cast_id, filter_filter]
  simp_rw [hpoint]
  rw [sum_comm]
  have hcard : ∀ U ∈ Finset.univ.filter (IsInducedP3 H),
      (∑ u : W, if u ∈ U then (1 : ℕ) else 0) = 3 := by
    intro U hU
    have hp3 : IsInducedP3 H U := (mem_filter.mp hU).2
    have hU3 : #U = 3 := (isInducedP3_def H U).mp hp3 |>.1
    have hsum : (∑ u : W, if u ∈ U then (1 : ℕ) else 0) = #U := by
      rw [sum_boole, Nat.cast_id]
      apply congrArg Finset.card
      ext u
      simp
    rw [hsum, hU3]
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm, inducedP3Count_def]

/-- Graph obtained by turning a vertex subset `C` into an isolated clique and replacing the
induced subgraph on `Cᶜ` by `K'`. -/
private def spliceClique {W : Type*} (C : Finset W)
    (K' : SimpleGraph ↥((C : Set W)ᶜ)) : SimpleGraph W where
  Adj x y := (x ∈ C ∧ y ∈ C ∧ x ≠ y) ∨
    ∃ (hx : x ∉ (C : Set W)) (hy : y ∉ (C : Set W)), K'.Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx, hy, hne⟩ | ⟨hx, hy, hadj⟩
    · exact Or.inl ⟨hy, hx, hne.symm⟩
    · exact Or.inr ⟨hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨hx, _, hadj⟩
    · exact hne rfl
    · exact K'.loopless.irrefl ⟨x, hx⟩ hadj⟩

private theorem spliceClique_adj {W : Type*} {C : Finset W}
    {K' : SimpleGraph ↥((C : Set W)ᶜ)} {x y : W} :
    (spliceClique C K').Adj x y ↔
      (x ∈ C ∧ y ∈ C ∧ x ≠ y) ∨
        ∃ (hx : x ∉ (C : Set W)) (hy : y ∉ (C : Set W)), K'.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
  Iff.rfl

private theorem isUnionOfCliques_spliceClique {W : Type*} {C : Finset W}
    {K' : SimpleGraph ↥((C : Set W)ᶜ)} (hK' : IsUnionOfCliques K') :
    IsUnionOfCliques (spliceClique C K') := by
  rw [isUnionOfCliques_iff] at hK' ⊢
  intro x y z hxy hyz hxz
  rcases hxy with ⟨hxC, hyC, _⟩ | ⟨hxC, hyC, hxy'⟩
  · rcases hyz with ⟨_, hzC, _⟩ | ⟨hyC', _, _⟩
    · exact Or.inl ⟨hxC, hzC, hxz⟩
    · exact False.elim (hyC' (mem_coe.mpr hyC))
  · rcases hyz with ⟨hyC', _, _⟩ | ⟨_, hzC, hyz'⟩
    · exact False.elim (hyC (mem_coe.mpr hyC'))
    · refine Or.inr ⟨hxC, hzC, hK' hxy' hyz' ?_⟩
      intro hsub
      exact hxz (congrArg Subtype.val hsub)

/-- Isolating the closed neighborhood `C = insert u (H.neighborFinset u)` as a clique costs at
most `inducedP3Through H u` edge edits on pairs meeting `C`, yielding
`clusterEditDist H ≤ inducedP3Through H u + clusterEditDist (H.induce Cᶜ)`. -/
private theorem clusterEditDist_le_closedNeighborhood_step {W : Type*} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) :
    clusterEditDist H ≤
      inducedP3Through H u +
        clusterEditDist (H.induce (((insert u (H.neighborFinset u) : Finset W) : Set W)ᶜ)) := by
  classical
  set C : Finset W := insert u (H.neighborFinset u)
  set S' : Set W := (C : Set W)ᶜ
  obtain ⟨K', _, hK', hedK'⟩ :=
    exists_isUnionOfCliques_labeledEditDist_eq_clusterEditDist (H.induce S')
  let K : SimpleGraph W := spliceClique C K'
  have hK : IsUnionOfCliques K := isUnionOfCliques_spliceClique hK'
  have hle_tot : clusterEditDist H ≤ labeledEditDist H K :=
    clusterEditDist_le_of_isUnionOfCliques H hK
  rw [labeledEditDist_def] at hle_tot hedK'
  set D : Finset (Sym2 W) := H.edgeFinset ∆ K.edgeFinset
  set D_in : Finset (Sym2 W) := D.filter (fun e ↦ ∃ a ∈ C, a ∈ e)
  set D_out : Finset (Sym2 W) := D.filter (fun e ↦ ¬ ∃ a ∈ C, a ∈ e)
  have hsplit : #D = #D_in + #D_out := (card_filter_add_card_filter_not _).symm
  -- Step 1: `#D_in ≤ inducedP3Through H u` via injection `e ↦ insert u e.toFinset`.
  have hDin_le : #D_in ≤ inducedP3Through H u := by
    unfold inducedP3Through
    let f : Sym2 W → Finset W := fun e ↦ insert u (Sym2.toFinset e)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      have heD : e ∈ D := (mem_filter.mp he).1
      have heC : ∃ a ∈ C, a ∈ e := (mem_filter.mp he).2
      rcases e with ⟨x, y⟩
      simp only [D, mem_symmDiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at heD
      have hxy_ne : x ≠ y := by
        rintro rfl
        rcases heD with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact H.loopless.irrefl x h1
        · exact K.loopless.irrefl x h1
      have hf_eq : f s(x, y) = {u, x, y} := by
        ext w
        simp [f, Sym2.mem_toFinset]
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨?_, by simp [hf_eq]⟩
      rw [hf_eq, isInducedP3_iff]
      simp only [K, spliceClique_adj] at heD
      by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
      · -- Both x, y ∈ C: K has the edge s(x, y), so ¬ H.Adj x y.
        have hnHxy : ¬ H.Adj x y := by
          rcases heD with ⟨_, hK_not⟩ | ⟨_, hnH⟩
          · exact False.elim (hK_not (Or.inl ⟨hxC, hyC, hxy_ne⟩))
          · exact hnH
        have hxu : x ≠ u := by
          rintro rfl
          rcases mem_insert.mp hyC with rfl | hyN
          · exact hxy_ne rfl
          · exact hnHxy ((H.mem_neighborFinset _ _).mp hyN)
        have hyu : y ≠ u := by
          rintro rfl
          rcases mem_insert.mp hxC with rfl | hxN
          · exact hxy_ne rfl
          · exact hnHxy ((H.mem_neighborFinset _ _).mp hxN).symm
        have hxN : H.Adj u x :=
          (H.mem_neighborFinset _ _).mp (mem_of_mem_insert_of_ne hxC hxu)
        have hyN : H.Adj u y :=
          (H.mem_neighborFinset _ _).mp (mem_of_mem_insert_of_ne hyC hyu)
        refine ⟨x, u, y, hxu, hyu.symm, hxy_ne, ?_, hxN.symm, hyN, hnHxy⟩
        ext w; simp [or_left_comm]
      · -- x ∈ C, y ∉ C: K does not have s(x, y), so H.Adj x y.
        have hnKxy : ¬ ((x ∈ C ∧ y ∈ C ∧ x ≠ y) ∨
            ∃ (hx : x ∉ (C : Set W)) (hy : y ∉ (C : Set W)), K'.Adj ⟨x, hx⟩ ⟨y, hy⟩) := by
          rintro (⟨_, hyC', _⟩ | ⟨hxC', _, _⟩)
          · exact hyC hyC'
          · exact hxC' (mem_coe.mpr hxC)
        have hHxy : H.Adj x y := by
          rcases heD with ⟨hH, _⟩ | ⟨hK_yes, _⟩
          · exact hH
          · exact False.elim (hnKxy hK_yes)
        have hxu : x ≠ u := by
          rintro rfl
          exact hyC (mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr hHxy))
        have hyu : y ≠ u := fun h ↦ hyC (h ▸ mem_insert_self u _)
        have hxN : H.Adj u x :=
          (H.mem_neighborFinset _ _).mp (mem_of_mem_insert_of_ne hxC hxu)
        have hnyN : ¬ H.Adj u y := fun h ↦
          hyC (mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr h))
        exact ⟨u, x, y, hxu.symm, hxy_ne, hyu.symm, rfl, hxN, hHxy, hnyN⟩
      · -- x ∉ C, y ∈ C: symmetric to previous case.
        have hnKxy : ¬ ((x ∈ C ∧ y ∈ C ∧ x ≠ y) ∨
            ∃ (hx : x ∉ (C : Set W)) (hy : y ∉ (C : Set W)), K'.Adj ⟨x, hx⟩ ⟨y, hy⟩) := by
          rintro (⟨hxC', _, _⟩ | ⟨_, hyC', _⟩)
          · exact hxC hxC'
          · exact hyC' (mem_coe.mpr hyC)
        have hHxy : H.Adj x y := by
          rcases heD with ⟨hH, _⟩ | ⟨hK_yes, _⟩
          · exact hH
          · exact False.elim (hnKxy hK_yes)
        have hyu : y ≠ u := by
          rintro rfl
          exact hxC (mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr hHxy.symm))
        have hxu : x ≠ u := fun h ↦ hxC (h ▸ mem_insert_self u _)
        have hyN : H.Adj u y :=
          (H.mem_neighborFinset _ _).mp (mem_of_mem_insert_of_ne hyC hyu)
        have hnxN : ¬ H.Adj u x := fun h ↦
          hxC (mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr h))
        refine ⟨u, y, x, hyu.symm, hxy_ne.symm, hxu.symm, ?_, hyN, hHxy.symm, hnxN⟩
        ext w; simp [or_comm]
      · -- Neither x nor y in C: contradicts heC!
        rcases heC with ⟨a, haC, hae⟩
        simp only [Sym2.mem_iff] at hae
        rcases hae with rfl | rfl
        · exact False.elim (hxC haC)
        · exact False.elim (hyC haC)
    · -- Injectivity of `e ↦ insert u e.toFinset` on `D_in` (since `u ∉ e` for every `e ∈ D_in`!).
      have h_no_u : ∀ z : W, ¬ ((H.Adj u z ∧ ¬ K.Adj u z) ∨ (K.Adj u z ∧ ¬ H.Adj u z)) := by
        intro z hz
        simp only [K, spliceClique_adj] at hz
        rcases hz with ⟨hHuz, hnKuz⟩ | ⟨hKuz, hnHuz⟩
        · have hzC : z ∈ C := mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr hHuz)
          exact hnKuz (Or.inl ⟨mem_insert_self u _, hzC, hHuz.ne⟩)
        · rcases hKuz with ⟨_, hzC, hne⟩ | ⟨huC, _, _⟩
          · rcases mem_insert.mp hzC with rfl | hzN
            · exact hne rfl
            · exact hnHuz ((H.mem_neighborFinset _ _).mp hzN)
          · exact huC (mem_coe.mpr (mem_insert_self u _))
      have hu_not_mem : ∀ e ∈ D_in, u ∉ e := by
        intro e he hue
        have heD : e ∈ D := (mem_filter.mp he).1
        rcases e with ⟨x, y⟩
        simp only [Sym2.mem_iff] at hue
        simp only [D, mem_symmDiff, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at heD
        rcases hue with rfl | rfl
        · exact h_no_u y heD
        · refine h_no_u x ?_
          rcases heD with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, fun h ↦ h2 h.symm⟩
          · exact Or.inr ⟨h1.symm, fun h ↦ h2 h.symm⟩
      intro e₁ he₁ e₂ he₂ hfeq
      have hu₁ : u ∉ Sym2.toFinset e₁ := by
        rw [Sym2.mem_toFinset]; exact hu_not_mem e₁ he₁
      have hu₂ : u ∉ Sym2.toFinset e₂ := by
        rw [Sym2.mem_toFinset]; exact hu_not_mem e₂ he₂
      have htf : Sym2.toFinset e₁ = Sym2.toFinset e₂ := by
        rw [← erase_insert hu₁, ← erase_insert hu₂]
        exact congrArg (fun s : Finset W ↦ s.erase u) hfeq
      rcases e₁ with ⟨x₁, y₁⟩
      rcases e₂ with ⟨x₂, y₂⟩
      ext w
      have hmem := Finset.ext_iff.mp htf w
      simpa [Sym2.mem_toFinset] using hmem
  -- Step 2: `#D_out ≤ #((H.induce S').edgeFinset ∆ K'.edgeFinset)` via `Sym2.map Subtype.val`.
  have hDout_le : #D_out ≤ clusterEditDist (H.induce S') := by
    rw [← hedK']
    let g : Sym2 ↥S' → Sym2 W := Sym2.map Subtype.val
    have hsub : D_out ⊆ ((H.induce S').edgeFinset ∆ K'.edgeFinset).image g := by
      intro e he
      have heD : e ∈ D := (mem_filter.mp he).1
      have heNotC : ¬ ∃ a ∈ C, a ∈ e := (mem_filter.mp he).2
      rcases e with ⟨x, y⟩
      have hxC : x ∉ C := fun hx ↦ heNotC ⟨x, hx, Sym2.mem_mk_left x y⟩
      have hyC : y ∉ C := fun hy ↦ heNotC ⟨y, hy, Sym2.mem_mk_right x y⟩
      have hxS' : x ∈ S' := hxC
      have hyS' : y ∈ S' := hyC
      rw [mem_image]
      refine ⟨s(⟨x, hxS'⟩, ⟨y, hyS'⟩), ?_, rfl⟩
      simp only [D, mem_symmDiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at heD ⊢
      simp only [K, spliceClique_adj] at heD
      have hKiff : ((x ∈ C ∧ y ∈ C ∧ x ≠ y) ∨
          ∃ (hx : x ∉ (C : Set W)) (hy : y ∉ (C : Set W)), K'.Adj ⟨x, hx⟩ ⟨y, hy⟩) ↔
          K'.Adj ⟨x, hxS'⟩ ⟨y, hyS'⟩ := by
        constructor
        · rintro (⟨hx, _, _⟩ | ⟨_, _, hadj⟩)
          · exact False.elim (hxC hx)
          · exact hadj
        · intro hadj
          exact Or.inr ⟨hxS', hyS', hadj⟩
      rw [hKiff] at heD
      exact heD
    exact (card_le_card hsub).trans card_image_le
  change clusterEditDist H ≤ inducedP3Through H u + clusterEditDist (H.induce S')
  omega

/-- For any finite graph `G` of order `n`,
$\mathrm{ed}_c(G) \le 3 \sqrt{n \, p_3(G)}$. -/
theorem clusterEditDist_le_three_mul_sqrt_card_mul_inducedP3Count
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (clusterEditDist G : ℝ) ≤ 3 * √((Fintype.card V : ℝ) * (inducedP3Count G : ℝ)) := by
  classical
  by_cases hp3_zero : inducedP3Count G = 0
  · have hU : IsUnionOfCliques G :=
      (isUnionOfCliques_iff_inducedP3Count_eq_zero G).mpr hp3_zero
    rw [clusterEditDist_eq_zero_iff_isUnionOfCliques.mpr hU, Nat.cast_zero]
    positivity
  have hp3_pos : 0 < inducedP3Count G := Nat.pos_of_ne_zero hp3_zero
  have hV_nonempty : Nonempty V := by
    by_contra! hEmpty
    have hU : IsUnionOfCliques G := isUnionOfCliques_iff.mpr fun u ↦ isEmptyElim u
    exact hp3_zero ((isUnionOfCliques_iff_inducedP3Count_eq_zero G).mp hU)
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set b : ℝ := √((inducedP3Count G : ℝ) / (n : ℝ) ^ 3)
  have hb_pos : 0 < b := by
    unfold b
    exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hp3_pos) (pow_pos hn_pos 3))
  have hb_sq : b ^ 2 * (n : ℝ) ^ 3 = (inducedP3Count G : ℝ) := by
    unfold b
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero 3 hn_pos.ne')]
  have hbn2 : b * (n : ℝ) ^ 2 = √((n : ℝ) * (inducedP3Count G : ℝ)) := by
    unfold b
    rw [← Real.sqrt_sq (sq_nonneg (n : ℝ)), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hn_pos.ne']
  -- Strong induction on the order `m` of an arbitrary graph `H` with `p_3(H) ≤ p_3(G)`.
  have hind : ∀ (m : ℕ) {W : Type _} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = m → inducedP3Count H ≤ inducedP3Count G →
      (clusterEditDist H : ℝ) ≤ (3 / 2 : ℝ) * b * (n : ℝ) * (m : ℝ) + b * (n : ℝ) ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro W _ H hm hp3H
      by_cases hsmall : (#H.edgeFinset : ℝ) ≤ b * (n : ℝ) ^ 2
      · have hbot_ed : clusterEditDist H ≤ #H.edgeFinset := by
          refine (clusterEditDist_le_of_isUnionOfCliques H isUnionOfCliques_bot).trans_eq ?_
          rw [labeledEditDist_def]
          apply congrArg Finset.card
          ext e
          simp [mem_symmDiff]
        have h1 : (clusterEditDist H : ℝ) ≤ (#H.edgeFinset : ℝ) := by exact_mod_cast hbot_ed
        have hnonneg : 0 ≤ (3 / 2 : ℝ) * b * (n : ℝ) * (m : ℝ) := by positivity
        linarith
      · push Not at hsmall
        have hedge_pos : 0 < #H.edgeFinset := by
          have : (0 : ℝ) < (#H.edgeFinset : ℝ) := lt_trans (by positivity) hsmall
          exact Nat.cast_pos.mp this
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hedge_pos
        rcases e₀ with ⟨w₀, _⟩
        have hW_ne : Nonempty W := ⟨w₀⟩
        -- Averaging step to find `u : W` with small `p3(u) / (deg(u) + 1)`.
        have hexists_u : ∃ u : W,
            (inducedP3Through H u : ℝ) ≤ (3 / 2 : ℝ) * b * (n : ℝ) * (H.degree u + 1 : ℝ) := by
          by_contra! hall
          have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun u _ ↦ hall u)
          rw [← mul_sum] at hsum_lt
          have hdeg_sum : (∑ u : W, (H.degree u + 1 : ℝ)) =
              2 * (#H.edgeFinset : ℝ) + (Fintype.card W : ℝ) := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
            have h2 := H.sum_degrees_eq_twice_card_edges
            have h2' : (∑ u : W, (H.degree u : ℝ)) = 2 * (#H.edgeFinset : ℝ) := by
              exact_mod_cast h2
            linarith
          have hdeg_gt : 2 * b * (n : ℝ) ^ 2 < ∑ u : W, (H.degree u + 1 : ℝ) := by
            have hcard_nn : (0 : ℝ) ≤ (Fintype.card W : ℝ) := Nat.cast_nonneg _
            linarith
          have hp3_sum : (∑ u : W, (inducedP3Through H u : ℝ)) ≤
              3 * (inducedP3Count G : ℝ) := by
            have h3 : (∑ u : W, (inducedP3Through H u : ℝ)) = 3 * (inducedP3Count H : ℝ) := by
              exact_mod_cast sum_inducedP3Through_eq_three_mul H
            have hle : (inducedP3Count H : ℝ) ≤ (inducedP3Count G : ℝ) := by exact_mod_cast hp3H
            linarith
          have hprod : (3 / 2 : ℝ) * b * (n : ℝ) * (2 * b * (n : ℝ) ^ 2) <
              (3 / 2 : ℝ) * b * (n : ℝ) * (∑ u : W, (H.degree u + 1 : ℝ)) := by
            have hfac : 0 < (3 / 2 : ℝ) * b * (n : ℝ) := by positivity
            exact mul_lt_mul_of_pos_left hdeg_gt hfac
          have heq3 : (3 / 2 : ℝ) * b * (n : ℝ) * (2 * b * (n : ℝ) ^ 2) =
              3 * (inducedP3Count G : ℝ) := by
            calc
              (3 / 2 : ℝ) * b * (n : ℝ) * (2 * b * (n : ℝ) ^ 2)
                  = 3 * (b ^ 2 * (n : ℝ) ^ 3) := by ring
              _ = 3 * (inducedP3Count G : ℝ) := by rw [hb_sq]
          linarith
        obtain ⟨u, hu_bound⟩ := hexists_u
        set C : Finset W := insert u (H.neighborFinset u)
        have hC_card : #C = H.degree u + 1 := by
          rw [card_insert_of_notMem (H.notMem_neighborFinset_self u),
            SimpleGraph.card_neighborFinset_eq_degree]
        set S' : Set W := (C : Set W)ᶜ
        have hS'_card : Fintype.card ↥S' = m - #C := by
          have htf : S'.toFinset = Finset.univ \ C := by
            ext x; simp [S']
          rw [← Set.toFinset_card, htf, card_sdiff, inter_univ, card_univ, hm]
        have hC_le_m : #C ≤ m := by
          rw [← hm, ← card_univ]
          exact card_le_card (subset_univ C)
        have hS'_lt : m - #C < m := by omega
        have hp3_S' : inducedP3Count (H.induce S') ≤ inducedP3Count G :=
          (inducedP3Count_induce_le H S').trans hp3H
        have hrec := ih (m - #C) hS'_lt (H.induce S') hS'_card hp3_S'
        have hstep : (clusterEditDist H : ℝ) ≤
            (inducedP3Through H u : ℝ) + (clusterEditDist (H.induce S') : ℝ) := by
          exact_mod_cast clusterEditDist_le_closedNeighborhood_step H u
        have hC_real : (#C : ℝ) = (H.degree u + 1 : ℝ) := by exact_mod_cast hC_card
        have hsub_real : ((m - #C : ℕ) : ℝ) = (m : ℝ) - (#C : ℝ) := Nat.cast_sub hC_le_m
        rw [hsub_real, hC_real] at hrec
        linarith
  have hmain := hind n G rfl le_rfl
  have hcalc : (3 / 2 : ℝ) * b * (n : ℝ) * (n : ℝ) + b * (n : ℝ) ^ 2 =
      (5 / 2 : ℝ) * √((n : ℝ) * (inducedP3Count G : ℝ)) := by
    calc
      (3 / 2 : ℝ) * b * (n : ℝ) * (n : ℝ) + b * (n : ℝ) ^ 2
          = (5 / 2 : ℝ) * (b * (n : ℝ) ^ 2) := by ring
      _ = (5 / 2 : ℝ) * √((n : ℝ) * (inducedP3Count G : ℝ)) := by rw [hbn2]
  have hsqrt_nn : 0 ≤ √((n : ℝ) * (inducedP3Count G : ℝ)) := Real.sqrt_nonneg _
  linarith

/-! ### 3. Induced-Subgraph Isolation Helper -/

/-- Isolating all vertices outside `U` deletes at most `(|V| - |U|) * |V|` edges, so
$\mathrm{ed}_c(G) \le (|V| - |U|) |V| + \mathrm{ed}_c(G[U])$. -/
theorem clusterEditDist_le_sub_card_mul_add_induce
    {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    clusterEditDist G ≤
      (Fintype.card V - #U) * Fintype.card V + clusterEditDist (G.induce (U : Set V)) := by
  classical
  obtain ⟨H', _, hH', hedH'⟩ :=
    exists_isUnionOfCliques_labeledEditDist_eq_clusterEditDist (G.induce (U : Set V))
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ (hx : x ∈ U) (hy : y ∈ U), H'.Adj ⟨x, hx⟩ ⟨y, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun x ⟨hx, _, hadj⟩ ↦ H'.loopless.irrefl ⟨x, hx⟩ hadj⟩ }
  have hH_cliques : IsUnionOfCliques H := by
    rw [isUnionOfCliques_iff] at hH' ⊢
    rintro x y z ⟨hx, hy, hxy⟩ ⟨_, hz, hyz⟩ hxz
    refine ⟨hx, hz, hH' hxy hyz ?_⟩
    intro hsub
    exact hxz (congrArg Subtype.val hsub)
  have hle_H : clusterEditDist G ≤ labeledEditDist G H :=
    clusterEditDist_le_of_isUnionOfCliques G hH_cliques
  rw [labeledEditDist_def] at hle_H hedH'
  set D : Finset (Sym2 V) := G.edgeFinset ∆ H.edgeFinset
  set W_out : Finset V := Finset.univ \ U
  set D_out : Finset (Sym2 V) := D.filter (fun e ↦ ∃ a ∈ W_out, a ∈ e)
  set D_in : Finset (Sym2 V) := D.filter (fun e ↦ ¬ ∃ a ∈ W_out, a ∈ e)
  have hsplit : #D = #D_out + #D_in := (card_filter_add_card_filter_not _).symm
  have hW_card : #W_out = Fintype.card V - #U := by
    rw [card_sdiff, inter_univ, card_univ]
  have hDout : #D_out ≤ (Fintype.card V - #U) * Fintype.card V := by
    rw [← hW_card]
    exact card_sym2_incident_le D_out W_out (fun e he ↦ (mem_filter.mp he).2)
  have hDin : #D_in ≤ #((G.induce (U : Set V)).edgeFinset ∆ H'.edgeFinset) := by
    let g : Sym2 ↥(U : Set V) → Sym2 V := Sym2.map Subtype.val
    have hsub : D_in ⊆ ((G.induce (U : Set V)).edgeFinset ∆ H'.edgeFinset).image g := by
      intro e he
      have heD : e ∈ D := (mem_filter.mp he).1
      have heNotW : ¬ ∃ a ∈ W_out, a ∈ e := (mem_filter.mp he).2
      rcases e with ⟨x, y⟩
      have hxU : x ∈ U := by
        by_contra hx
        exact heNotW ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩, Sym2.mem_mk_left x y⟩
      have hyU : y ∈ U := by
        by_contra hy
        exact heNotW ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩, Sym2.mem_mk_right x y⟩
      rw [mem_image]
      refine ⟨s(⟨x, hxU⟩, ⟨y, hyU⟩), ?_, rfl⟩
      simp only [D, mem_symmDiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at heD ⊢
      have hHiff : H.Adj x y ↔ H'.Adj ⟨x, hxU⟩ ⟨y, hyU⟩ :=
        ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hxU, hyU, hadj⟩⟩
      rw [hHiff] at heD
      exact heD
    exact (card_le_card hsub).trans card_image_le
  omega

/-! ### 4. Balancing Component Sizes -/

/-- Partitioning a finite pool `Pool` into `m` pairwise-disjoint subsets of prescribed sizes
summing to `#Pool`. -/
private theorem exists_disjoint_parts_of_sum_card_eq {V : Type*} [DecidableEq V] :
    ∀ {m : ℕ} (Pool : Finset V) (need : Fin m → ℕ),
      (∑ i : Fin m, need i) = #Pool →
      ∃ E : Fin m → Finset V,
        (∀ i, #(E i) = need i) ∧
          Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
          Finset.univ.biUnion E = Pool
  | 0, Pool, need, hsum => by
    simp only [univ_eq_empty, sum_empty] at hsum
    have hPool : Pool = ∅ := card_eq_zero.mp hsum.symm
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [hPool]⟩
  | m + 1, Pool, need, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    have hle : need 0 ≤ #Pool := by omega
    obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := exists_subset_card_eq hle
    have hrem : (∑ i : Fin m, need i.succ) = #(Pool \ E₀) := by
      rw [card_sdiff, inter_eq_left.mpr hE₀_sub, hE₀_card]
      omega
    obtain ⟨E', hcard', hdisj', hbi'⟩ :=
      exists_disjoint_parts_of_sum_card_eq (Pool \ E₀) (fun i ↦ need i.succ) hrem
    refine ⟨Fin.cons E₀ E', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hE₀_card hcard' i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact False.elim (hij rfl)
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hj_sub : E' j ⊆ Pool \ E₀ := by
            rw [← hbi']
            exact subset_biUnion_of_mem E' (mem_univ j)
          exact disjoint_sdiff_self_right.mono_right hj_sub
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_succ, Fin.cons_zero]
          have hi_sub : E' i ⊆ Pool \ E₀ := by
            rw [← hbi']
            exact subset_biUnion_of_mem E' (mem_univ i)
          exact (disjoint_sdiff_self_right.mono_right hi_sub).symm
        | succ j =>
          simp only [Fin.cons_succ]
          exact hdisj' (fun h ↦ hij (congrArg Fin.succ h))
    · have hbi_cons : Finset.univ.biUnion (Fin.cons E₀ E') = E₀ ∪ Finset.univ.biUnion E' := by
        ext v
        simp [Fin.exists_fin_succ]
      rw [hbi_cons, hbi', union_sdiff_of_subset hE₀_sub]

/-- Equipartition target sizes $b_i = \lfloor n / r \rfloor + [i < n \bmod r]$ sum to $n$. -/
private theorem sum_equipartition_target_sizes {n r : ℕ} (hr : 1 ≤ r) :
    (∑ i : Fin r, if (i : ℕ) < n % r then n / r + 1 else n / r) = n := by
  have hmod_lt : n % r < r := Nat.mod_lt n hr
  have hrewrite : (∑ i : Fin r, if (i : ℕ) < n % r then n / r + 1 else n / r) =
      (∑ i : Fin r, n / r) + ∑ i : Fin r, if (i : ℕ) < n % r then 1 else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  have hfilt : (∑ i : Fin r, if (i : ℕ) < n % r then 1 else 0) = n % r := by
    rw [sum_boole, Nat.cast_id]
    let emb : Fin (n % r) ↪ Fin r := ⟨fun j ↦ ⟨j.1, j.2.trans hmod_lt⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : (Finset.univ : Finset (Fin r)).filter (fun i : Fin r ↦ (i : ℕ) < n % r) =
        (Finset.univ : Finset (Fin (n % r))).map emb := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, emb]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hmap, card_map, card_fin]
  rw [hrewrite, sum_const, card_fin, smul_eq_mul, hfilt]
  have hdiv := Nat.div_add_mod n r
  nlinarith

/-- If a union of cliques can be obtained from `G` by at most `t` edge edits and
$\mathcal{E} = 2 t + \sum_{v} |d_G(v) - k| < \frac{(k + 1) n}{4}$ where $k = d(G)$ is the average
degree, then $\mathrm{ed}_{bc}(G) \le t + \frac{4 \mathcal{E} n}{k + 1} + \frac{n^2}{k + 1}$. -/
theorem balancedClusterEditDist_le_of_clusterEditDist_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (ht : clusterEditDist G ≤ t)
    (hE : 2 * (t : ℝ) + (∑ v : V, |(G.degree v : ℝ) - G.averageDegree|) <
      (G.averageDegree + 1) * (Fintype.card V : ℝ) / 4) :
    (balancedClusterEditDist G : ℝ) ≤
      (t : ℝ) +
        4 * (2 * (t : ℝ) + ∑ v : V, |(G.degree v : ℝ) - G.averageDegree|) *
          (Fintype.card V : ℝ) / (G.averageDegree + 1) +
        (Fintype.card V : ℝ) ^ 2 / (G.averageDegree + 1) := by
  classical
  set n : ℕ := Fintype.card V
  set k : ℝ := G.averageDegree
  set E : ℝ := 2 * (t : ℝ) + ∑ v : V, |(G.degree v : ℝ) - k|
  have hk_nn : 0 ≤ k := G.averageDegree_nonneg
  have hk1_pos : 0 < k + 1 := by linarith
  have hE_nn : 0 ≤ E := by
    have hsum_nn : 0 ≤ ∑ v : V, |(G.degree v : ℝ) - k| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    by_contra! hn0
    have hn_eq : (n : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg n)
    rw [hn_eq, mul_zero, zero_div] at hE
    linarith
  have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos_real)
  have _ : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  -- Step 1: Choose optimal union of cliques `H` and bound `∑ v, |d_H(v) - k| ≤ E`.
  obtain ⟨H, _, hH, hedGH⟩ := exists_isUnionOfCliques_labeledEditDist_eq_clusterEditDist G
  have hedGH_le_t : labeledEditDist G H ≤ t := hedGH.trans_le ht
  have hsum_H_le_E : (∑ v : V, |(H.degree v : ℝ) - k|) ≤ E := by
    have htri : (∑ v : V, |(H.degree v : ℝ) - k|) ≤
        (∑ v : V, |(G.degree v : ℝ) - (H.degree v : ℝ)|) +
          ∑ v : V, |(G.degree v : ℝ) - k| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ ↦ ?_
      rw [abs_sub_comm (G.degree v : ℝ)]
      exact abs_sub_le (H.degree v : ℝ) (G.degree v : ℝ) k
    have hdeg_ed := sum_abs_degree_sub_le_two_mul_labeledEditDist G H
    have hle_t : (labeledEditDist G H : ℝ) ≤ (t : ℝ) := by exact_mod_cast hedGH_le_t
    linarith
  -- Step 2: Group vertices by connected components of `H`.
  let compSet : H.ConnectedComponent → Finset V := fun C ↦ C.supp.toFinset
  let a : H.ConnectedComponent → ℕ := fun C ↦ #(compSet C)
  have ha_eq : ∀ C : H.ConnectedComponent, a C = Nat.card C.supp := by
    intro C
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have ha_pos : ∀ C : H.ConnectedComponent, 1 ≤ a C := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with | h v =>
    exact Finset.card_pos.mpr ⟨v, by simp [compSet]⟩
  have hcomp_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset H.ConnectedComponent)) compSet := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [compSet, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hcomp_biUnion :
      (Finset.univ : Finset H.ConnectedComponent).biUnion compSet = Finset.univ := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, compSet, Set.mem_toFinset,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨H.connectedComponentMk v, rfl⟩⟩
  have hW_eq : (∑ C : H.ConnectedComponent, (a C : ℝ) * |(a C : ℝ) - (k + 1)|) =
      ∑ v : V, |(H.degree v : ℝ) - k| := by
    conv_rhs => rw [← hcomp_biUnion, sum_biUnion hcomp_disj]
    refine sum_congr rfl fun C _ ↦ ?_
    have hconst : ∀ v ∈ compSet C, |(H.degree v : ℝ) - k| = |(a C : ℝ) - (k + 1)| := by
      intro v hv
      have hvC : H.connectedComponentMk v = C := by
        simpa [compSet, SimpleGraph.ConnectedComponent.mem_supp_iff] using hv
      have hdeg := hH.degree_add_one_eq_card_supp v
      rw [hvC, ← ha_eq C] at hdeg
      have hdeg' : (H.degree v : ℝ) + 1 = (a C : ℝ) := by exact_mod_cast hdeg
      congr 1
      linarith
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  have hW_le_E : (∑ C : H.ConnectedComponent, (a C : ℝ) * |(a C : ℝ) - (k + 1)|) ≤ E :=
    hW_eq.trans_le hsum_H_le_E
  have hsum_a : (∑ C : H.ConnectedComponent, a C) = n := by
    have hcard := congrArg Finset.card hcomp_biUnion
    rwa [card_biUnion hcomp_disj, card_univ] at hcard
  -- Step 3: Split components into large (`(k + 1) / 2 ≤ a C`) and small (`a C < (k + 1) / 2`).
  set L : Finset H.ConnectedComponent :=
    Finset.univ.filter (fun C ↦ (k + 1) / 2 ≤ (a C : ℝ))
  set S_comp : Finset H.ConnectedComponent :=
    Finset.univ.filter (fun C ↦ ¬ ((k + 1) / 2 ≤ (a C : ℝ)))
  set r : ℕ := #L
  set s : ℕ := ∑ C ∈ S_comp, a C
  have hLS_sum : (∑ C ∈ L, a C) + s = n := by
    have hsplit := sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset H.ConnectedComponent))
      (p := fun C ↦ (k + 1) / 2 ≤ (a C : ℝ)) a
    exact hsplit.trans hsum_a
  have hs_bound : (s : ℝ) ≤ 2 * E / (k + 1) := by
    have h1 : ((k + 1) / 2) * (s : ℝ) ≤
        ∑ C ∈ S_comp, (a C : ℝ) * |(a C : ℝ) - (k + 1)| := by
      have hs_cast : (s : ℝ) = ∑ C ∈ S_comp, (a C : ℝ) := by simp [s]
      rw [hs_cast, mul_sum]
      refine sum_le_sum fun C hC ↦ ?_
      have hlt : (a C : ℝ) < (k + 1) / 2 := not_le.mp (mem_filter.mp hC).2
      have hge : (k + 1) / 2 ≤ |(a C : ℝ) - (k + 1)| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      have ha_nn : (0 : ℝ) ≤ (a C : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (∑ C ∈ S_comp, (a C : ℝ) * |(a C : ℝ) - (k + 1)|) ≤ E := by
      refine (sum_le_univ_sum_of_nonneg fun C ↦ ?_).trans hW_le_E
      positivity
    rw [le_div_iff₀ hk1_pos]
    linarith
  have hs_lt_n : s < n := by
    have hs_real : (s : ℝ) < (n : ℝ) := by
      have hdiv : 2 * E / (k + 1) < (n : ℝ) / 2 := by
        rw [div_lt_div_iff₀ hk1_pos two_pos]
        linarith
      linarith
    exact Nat.cast_lt.mp hs_real
  have hr_pos : 1 ≤ r := by
    by_contra! hr0
    have hr0' : #L = 0 := by omega
    have hL_empty : L = ∅ := card_eq_zero.mp hr0'
    have hsum0 : ∑ C ∈ L, a C = 0 := by simp [hL_empty]
    omega
  have hr_le_n : r ≤ n := by
    calc
      r = ∑ _C ∈ L, 1 := by simp [r]
      _ ≤ ∑ C ∈ L, a C := sum_le_sum fun C _ ↦ ha_pos C
      _ ≤ n := by omega
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hr_bound : (r : ℝ) ≤ 2 * (n : ℝ) / (k + 1) := by
    have h1 : (r : ℝ) * ((k + 1) / 2) ≤ ∑ C ∈ L, (a C : ℝ) := by
      have hr_eq : (r : ℝ) * ((k + 1) / 2) = ∑ _C ∈ L, (k + 1) / 2 := by
        rw [sum_const, nsmul_eq_mul]
      rw [hr_eq]
      exact sum_le_sum fun C hC ↦ (mem_filter.mp hC).2
    have h2 : (∑ C ∈ L, (a C : ℝ)) ≤ (n : ℝ) := by
      have hle : ∑ C ∈ L, a C ≤ n := by omega
      exact_mod_cast hle
    rw [le_div_iff₀ hk1_pos]
    linarith
  have hL_dev : (∑ C ∈ L, |(a C : ℝ) - (k + 1)|) ≤ 2 * E / (k + 1) := by
    have h1 : ((k + 1) / 2) * (∑ C ∈ L, |(a C : ℝ) - (k + 1)|) ≤
        ∑ C ∈ L, (a C : ℝ) * |(a C : ℝ) - (k + 1)| := by
      rw [mul_sum]
      refine sum_le_sum fun C hC ↦ ?_
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hC).2 (abs_nonneg _)
    have h2 : (∑ C ∈ L, (a C : ℝ) * |(a C : ℝ) - (k + 1)|) ≤ E := by
      refine (sum_le_univ_sum_of_nonneg fun C ↦ ?_).trans hW_le_E
      positivity
    rw [le_div_iff₀ hk1_pos]
    linarith
  have hrk_sub_n : |(r : ℝ) * (k + 1) - (n : ℝ)| ≤ 4 * E / (k + 1) := by
    have hn_split : (n : ℝ) = (∑ C ∈ L, (a C : ℝ)) + (s : ℝ) := by
      have hcast : ((∑ C ∈ L, a C) + s : ℕ) = n := hLS_sum
      have hcast' : (∑ C ∈ L, (a C : ℝ)) + (s : ℝ) = (n : ℝ) := by exact_mod_cast hcast
      exact hcast'.symm
    have hdiff : (r : ℝ) * (k + 1) - (n : ℝ) =
        (∑ C ∈ L, ((k + 1) - (a C : ℝ))) - (s : ℝ) := by
      rw [hn_split, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    have htri1 : |(r : ℝ) * (k + 1) - (n : ℝ)| ≤
        |∑ C ∈ L, ((k + 1) - (a C : ℝ))| + |(s : ℝ)| := by
      rw [hdiff]
      exact abs_sub _ _
    have htri2 : |∑ C ∈ L, ((k + 1) - (a C : ℝ))| ≤ ∑ C ∈ L, |(a C : ℝ) - (k + 1)| := by
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      refine sum_congr rfl fun C _ ↦ abs_sub_comm _ _
    have hs_abs : |(s : ℝ)| = (s : ℝ) := abs_of_nonneg (Nat.cast_nonneg s)
    have hadd4 : 2 * E / (k + 1) + 2 * E / (k + 1) = 4 * E / (k + 1) := by ring
    linarith
  -- Step 4: Enumerate the `r` large components and define balanced target sizes `b_i`.
  let eL : Fin r ≃ ↥L := L.equivFin.symm
  let A : Fin r → Finset V := fun i ↦ compSet (eL i).1
  let b : Fin r → ℕ := fun i ↦ if (i : ℕ) < n % r then n / r + 1 else n / r
  have hb_pos : ∀ i : Fin r, 1 ≤ b i := by
    intro i
    have hq_pos : 1 ≤ n / r := Nat.div_pos hr_le_n hr_pos
    dsimp only [b]
    split_ifs <;> omega
  have hb_bal : ∀ i j : Fin r, |(b i : ℤ) - (b j : ℤ)| ≤ 1 := by
    intro i j
    dsimp only [b]
    rw [abs_le]
    split_ifs <;> omega
  have hb_sum : (∑ i : Fin r, b i) = n := sum_equipartition_target_sizes hr_pos
  have hb_near_avg : ∀ i : Fin r, |(b i : ℝ) - (n : ℝ) / (r : ℝ)| ≤ 1 := by
    intro i
    have hdiv_mod : (r : ℝ) * ((n / r : ℕ) : ℝ) + ((n % r : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_add_mod n r
    have hmod_nn : (0 : ℝ) ≤ ((n % r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmod_lt : ((n % r : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast Nat.mod_lt n hr_pos
    have hlo : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_real_pos]; linarith
    have hhi : (n : ℝ) / (r : ℝ) ≤ ((n / r : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hr_real_pos]; linarith
    dsimp only [b]
    rw [abs_le]
    split_ifs <;> push_cast <;> constructor <;> linarith
  have hsum_A_dev : (∑ i : Fin r, |(#(A i) : ℝ) - (b i : ℝ)|) ≤
      6 * E / (k + 1) + (r : ℝ) := by
    have hstep1 : (∑ i : Fin r, |(#(A i) : ℝ) - (b i : ℝ)|) ≤
        (∑ i : Fin r, |(#(A i) : ℝ) - (k + 1)|) +
          (∑ i : Fin r, |(k + 1) - (n : ℝ) / (r : ℝ)|) +
          ∑ i : Fin r, |(n : ℝ) / (r : ℝ) - (b i : ℝ)| := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      have h1 := abs_sub_le (#(A i) : ℝ) (k + 1) (b i : ℝ)
      have h2 := abs_sub_le (k + 1) ((n : ℝ) / (r : ℝ)) (b i : ℝ)
      linarith
    have hterm1 : (∑ i : Fin r, |(#(A i) : ℝ) - (k + 1)|) =
        ∑ C ∈ L, |(a C : ℝ) - (k + 1)| := by
      refine Fintype.sum_equiv eL _ (fun C : ↥L ↦ |(a C.1 : ℝ) - (k + 1)|)
        (fun i ↦ rfl) |>.trans ?_
      exact Finset.sum_coe_sort L (fun C ↦ |(a C : ℝ) - (k + 1)|)
    have hterm2 : (∑ i : Fin r, |(k + 1) - (n : ℝ) / (r : ℝ)|) =
        |(r : ℝ) * (k + 1) - (n : ℝ)| := by
      rw [sum_const, card_fin, nsmul_eq_mul]
      have hmul : (r : ℝ) * |(k + 1) - (n : ℝ) / (r : ℝ)| =
          |(r : ℝ) * ((k + 1) - (n : ℝ) / (r : ℝ))| := by
        rw [abs_mul, abs_of_pos hr_real_pos]
      rw [hmul]
      congr 1
      field_simp [hr_real_pos.ne']
    have hterm3 : (∑ i : Fin r, |(n : ℝ) / (r : ℝ) - (b i : ℝ)|) ≤ (r : ℝ) := by
      calc
        (∑ i : Fin r, |(n : ℝ) / (r : ℝ) - (b i : ℝ)|)
            = ∑ i : Fin r, |(b i : ℝ) - (n : ℝ) / (r : ℝ)| :=
              sum_congr rfl fun i _ ↦ abs_sub_comm _ _
        _ ≤ ∑ _i : Fin r, (1 : ℝ) := sum_le_sum fun i _ ↦ hb_near_avg i
        _ = (r : ℝ) := by simp
    have hadd6 : 2 * E / (k + 1) + 4 * E / (k + 1) = 6 * E / (k + 1) := by ring
    linarith
  -- Step 5: Retain `K_i ⊆ A_i` of size `min #A_i b_i` and assign remaining vertices into `P_i`.
  have hA_disj : Pairwise (fun i j : Fin r ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    exact hcomp_disj (mem_univ (eL i).1) (mem_univ (eL j).1)
      (fun h ↦ hij (eL.injective (Subtype.ext h)))
  have hK_exists : ∀ i : Fin r, ∃ K : Finset V, K ⊆ A i ∧ #K = min #(A i) (b i) :=
    fun i ↦ exists_subset_card_eq (min_le_left #(A i) (b i))
  choose K hK_sub hK_card using hK_exists
  have hK_disj : Pairwise (fun i j : Fin r ↦ Disjoint (K i) (K j)) :=
    fun i j hij ↦ (hA_disj hij).mono (hK_sub i) (hK_sub j)
  set Kept : Finset V := Finset.univ.biUnion K
  set Pool : Finset V := Finset.univ \ Kept
  have hKept_card : #Kept = ∑ i : Fin r, min #(A i) (b i) := by
    rw [card_biUnion (fun i _ j _ hij ↦ hK_disj hij)]
    exact sum_congr rfl fun i _ ↦ hK_card i
  have hKept_le_n : #Kept ≤ n :=
    (card_le_card (subset_univ Kept)).trans_eq card_univ
  have hPool_card : #Pool = n - ∑ i : Fin r, min #(A i) (b i) := by
    rw [card_sdiff, inter_univ, card_univ, hKept_card]
  let need : Fin r → ℕ := fun i ↦ b i - min #(A i) (b i)
  have hneed_sum : (∑ i : Fin r, need i) = #Pool := by
    have hadd : (∑ i : Fin r, need i) + (∑ i : Fin r, min #(A i) (b i)) = n := by
      rw [← sum_add_distrib]
      have hcongr : ∀ i : Fin r, need i + min #(A i) (b i) = b i :=
        fun i ↦ Nat.sub_add_cancel (min_le_right #(A i) (b i))
      rw [sum_congr rfl fun i _ ↦ hcongr i, hb_sum]
    omega
  obtain ⟨E_part, hE_card, hE_disj, hE_biUnion⟩ :=
    exists_disjoint_parts_of_sum_card_eq Pool need hneed_sum
  let P : Fin r → Finset V := fun i ↦ K i ∪ E_part i
  have hKE_disj : ∀ i j : Fin r, Disjoint (K i) (E_part j) := by
    intro i j
    have hKi : K i ⊆ Kept := subset_biUnion_of_mem K (mem_univ i)
    have hEj : E_part j ⊆ Pool := by
      rw [← hE_biUnion]
      exact subset_biUnion_of_mem E_part (mem_univ j)
    exact disjoint_sdiff_self_right.mono hKi hEj
  have hP_disj : Pairwise (fun i j : Fin r ↦ Disjoint (P i) (P j)) := by
    intro i j hij
    dsimp only [P]
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hK_disj hij, hKE_disj i j⟩, ⟨(hKE_disj j i).symm, hE_disj hij⟩⟩
  have hP_card : ∀ i : Fin r, #(P i) = b i := by
    intro i
    rw [card_union_of_disjoint (hKE_disj i i), hK_card i, hE_card i]
    exact Nat.add_sub_of_le (min_le_right #(A i) (b i))
  have hP_biUnion : Finset.univ.biUnion P = Finset.univ := by
    have hunion : Finset.univ.biUnion P = Kept ∪ Pool := by
      ext v
      have hvPool : v ∈ Pool ↔ ∃ i : Fin r, v ∈ E_part i := by
        rw [← hE_biUnion]
        simp
      simp only [P, Kept, mem_biUnion, mem_univ, true_and, mem_union, hvPool]
      constructor
      · rintro ⟨i, hvK | hvP⟩
        · exact Or.inl ⟨i, hvK⟩
        · exact Or.inr ⟨i, hvP⟩
      · rintro (⟨i, hvK⟩ | ⟨i, hvP⟩)
        · exact ⟨i, Or.inl hvK⟩
        · exact ⟨i, Or.inr hvP⟩
    rw [hunion, union_sdiff_of_subset (subset_univ Kept)]
  -- Step 6: Define balanced union of cliques `Hstar` with components `P_0, ..., P_{r-1}`.
  let Hstar : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin r, u ∈ P i ∧ v ∈ P i
      symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hHstar_cliques : IsUnionOfCliques Hstar := by
    rw [isUnionOfCliques_iff]
    rintro u v w ⟨_, i, huP, hvPi⟩ ⟨_, j, hvPj, hwP⟩ huw
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj hne) hvPi hvPj
    subst hij
    exact ⟨huw, i, huP, hwP⟩
  have hHstar_reach : ∀ {i : Fin r} {u v : V}, u ∈ P i →
      (Hstar.Reachable u v ↔ v ∈ P i) := by
    intro i u v huPi
    constructor
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact huPi
      | @cons x y z hadj _ ih =>
        rcases hadj with ⟨_, j, hxPj, hyPj⟩
        have hij : i = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hne) huPi hxPj
        subst hij
        exact ih hyPj
    · intro hvPi
      by_cases huv : u = v
      · subst huv; rfl
      · exact SimpleGraph.Adj.reachable ⟨huv, i, huPi, hvPi⟩
  have hHstar_bal : IsBalancedUnionOfCliques Hstar := by
    rw [isBalancedUnionOfCliques_iff]
    refine ⟨hHstar_cliques, fun C₁ C₂ ↦ ?_⟩
    have hex_b : ∀ C : Hstar.ConnectedComponent, ∃ i : Fin r, Nat.card C.supp = b i := by
      intro C
      induction C using SimpleGraph.ConnectedComponent.ind with | h u =>
      have hu_mem : u ∈ Finset.univ.biUnion P := by rw [hP_biUnion]; exact mem_univ u
      obtain ⟨i, _, huPi⟩ := mem_biUnion.mp hu_mem
      refine ⟨i, ?_⟩
      have hsupp : (Hstar.connectedComponentMk u).supp = (P i : Set V) := by
        ext v
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, mem_coe]
        rw [SimpleGraph.reachable_comm]
        exact hHstar_reach huPi
      rw [hsupp, Nat.card_coe_set_eq, Set.ncard_coe_finset, hP_card i]
    obtain ⟨i, hi⟩ := hex_b C₁
    obtain ⟨j, hj⟩ := hex_b C₂
    rw [hi, hj]
    exact hb_bal i j
  -- Step 7: Bound `labeledEditDist H Hstar ≤ #Pool * n` and conclude.
  have hed_H_Hstar : labeledEditDist H Hstar ≤ #Pool * n := by
    rw [labeledEditDist_def]
    refine card_sym2_incident_le (H.edgeFinset ∆ Hstar.edgeFinset) Pool ?_
    intro e he
    rcases e with ⟨u, v⟩
    by_contra! hboth
    have huKept : u ∈ Kept := by
      by_contra hu
      exact hboth u (mem_sdiff.mpr ⟨mem_univ u, hu⟩) (Sym2.mem_mk_left u v)
    have hvKept : v ∈ Kept := by
      by_contra hv
      exact hboth v (mem_sdiff.mpr ⟨mem_univ v, hv⟩) (Sym2.mem_mk_right u v)
    obtain ⟨i, _, huKi⟩ := mem_biUnion.mp huKept
    obtain ⟨j, _, hvKj⟩ := mem_biUnion.mp hvKept
    have huv_ne : u ≠ v := by
      rintro rfl
      simp only [mem_symmDiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact H.loopless.irrefl u h1
      · exact Hstar.loopless.irrefl u h1
    have hH_iff : H.Adj u v ↔ i = j := by
      have huAi : H.connectedComponentMk u = (eL i).1 := by
        have huA := hK_sub i huKi
        simpa [A, compSet, SimpleGraph.ConnectedComponent.mem_supp_iff] using huA
      have hvAj : H.connectedComponentMk v = (eL j).1 := by
        have hvA := hK_sub j hvKj
        simpa [A, compSet, SimpleGraph.ConnectedComponent.mem_supp_iff] using hvA
      constructor
      · intro hadj
        have hcc : H.connectedComponentMk u = H.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        rw [huAi, hvAj] at hcc
        exact eL.injective (Subtype.ext hcc)
      · rintro rfl
        have hr_uv : H.Reachable u v :=
          SimpleGraph.ConnectedComponent.eq.mp (huAi.trans hvAj.symm)
        exact isUnionOfCliques_iff_connectedComponent.mp hH hr_uv huv_ne
    have hHstar_iff : Hstar.Adj u v ↔ i = j := by
      constructor
      · rintro ⟨_, m, huPm, hvPm⟩
        have him : i = m := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hne) (mem_union_left _ huKi) huPm
        have hjm : j = m := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hne) (mem_union_left _ hvKj) hvPm
        exact him.trans hjm.symm
      · rintro rfl
        exact ⟨huv_ne, i, mem_union_left _ huKi, mem_union_left _ hvKj⟩
    simp only [mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      hH_iff, hHstar_iff] at he
    tauto
  have hPool_real : (#Pool : ℝ) =
      ((s : ℝ) + ∑ i : Fin r, |(#(A i) : ℝ) - (b i : ℝ)|) / 2 := by
    have hsum_A : (∑ i : Fin r, #(A i)) + s = n := by
      have heq : (∑ i : Fin r, #(A i)) = ∑ C ∈ L, a C := by
        refine Fintype.sum_equiv eL _ (fun C : ↥L ↦ a C.1) (fun _ ↦ rfl) |>.trans ?_
        exact Finset.sum_coe_sort L a
      rwa [heq]
    have hsum_A_real : (∑ i : Fin r, (#(A i) : ℝ)) + (s : ℝ) = (n : ℝ) := by
      exact_mod_cast hsum_A
    have hsum_b_real : (∑ i : Fin r, (b i : ℝ)) = (n : ℝ) := by exact_mod_cast hb_sum
    have hmin_id : ∀ i : Fin r,
        ((min #(A i) (b i) : ℕ) : ℝ) =
          ((#(A i) : ℝ) + (b i : ℝ) - |(#(A i) : ℝ) - (b i : ℝ)|) / 2 := by
      intro i
      rcases le_total #(A i) (b i) with hle | hge
      · have hle' : (#(A i) : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hle
        rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle')]
        ring
      · have hge' : (b i : ℝ) ≤ (#(A i) : ℝ) := by exact_mod_cast hge
        rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge')]
        ring
    have hPool_sub : (#Pool : ℝ) =
        (n : ℝ) - ∑ i : Fin r, ((min #(A i) (b i) : ℕ) : ℝ) := by
      rw [hPool_card, ← hKept_card, Nat.cast_sub hKept_le_n, hKept_card]
      push_cast
      rfl
    rw [hPool_sub]
    simp_rw [hmin_id, ← sum_div, sum_sub_distrib, sum_add_distrib, hsum_b_real]
    linarith
  have hPool_bound : (#Pool : ℝ) ≤ 4 * E / (k + 1) + (n : ℝ) / (k + 1) := by
    have hadd8 : 2 * E / (k + 1) + 6 * E / (k + 1) = 8 * E / (k + 1) := by ring
    have h1 : (s : ℝ) + (∑ i : Fin r, |(#(A i) : ℝ) - (b i : ℝ)|) ≤
        8 * E / (k + 1) + 2 * (n : ℝ) / (k + 1) := by linarith
    have h2 : ((s : ℝ) + ∑ i : Fin r, |(#(A i) : ℝ) - (b i : ℝ)|) / 2 ≤
        (8 * E / (k + 1) + 2 * (n : ℝ) / (k + 1)) / 2 := by linarith
    have h3 : (8 * E / (k + 1) + 2 * (n : ℝ) / (k + 1)) / 2 =
        4 * E / (k + 1) + (n : ℝ) / (k + 1) := by ring
    linarith
  have htot_nat : balancedClusterEditDist G ≤ t + #Pool * n := by
    calc
      balancedClusterEditDist G ≤ labeledEditDist G Hstar :=
        balancedClusterEditDist_le_of_isBalancedUnionOfCliques G hHstar_bal
      _ ≤ labeledEditDist G H + labeledEditDist H Hstar :=
        labeledEditDist_triangle G H Hstar
      _ ≤ t + #Pool * n := Nat.add_le_add hedGH_le_t hed_H_Hstar
  have htot_real : (balancedClusterEditDist G : ℝ) ≤ (t : ℝ) + (#Pool : ℝ) * (n : ℝ) := by
    exact_mod_cast htot_nat
  have hmul_n : (#Pool : ℝ) * (n : ℝ) ≤
      (4 * E / (k + 1) + (n : ℝ) / (k + 1)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hPool_bound (Nat.cast_nonneg n)
  have hring : (4 * E / (k + 1) + (n : ℝ) / (k + 1)) * (n : ℝ) =
      4 * E * (n : ℝ) / (k + 1) + (n : ℝ) ^ 2 / (k + 1) := by ring
  linarith

end Papers.arxiv_2610_02681
