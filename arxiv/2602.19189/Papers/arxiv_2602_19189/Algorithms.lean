module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19189.Propositions

import Mathlib.Data.Finset.Max

/-!
# Recursive Decomposition Algorithm (RDA, Algorithm 2) and Parallel RDA (PRDA, Algorithm 3)

This module formalizes the Recursive Decomposition Algorithm (Algorithm 2),
Theorem 3.3 (exactness of RDA), and the Parallel Recursive Decomposition Algorithm (Algorithm 3)
from Section 3 (lines 295–336 and 523–542) of Pei Heng, Yi Sun,
and Jianhua Guo, *An efficient recursive decomposition algorithm for undirected graphs*
(`arXiv:2602.19189v1`).

## Main declarations

- `Papers.arxiv_2602_19189.mcsMinVert`, `Papers.arxiv_2602_19189.mcsMinVert_le`
- `Papers.arxiv_2602_19189.rdaTraceAux`, `Papers.arxiv_2602_19189.rdaStepHullsAux`,
  `Papers.arxiv_2602_19189.rdaStepHulls`, `Papers.arxiv_2602_19189.rdaAtoms`,
  `Papers.arxiv_2602_19189.thm_rda_atoms`, `Papers.arxiv_2602_19189.rdaAtoms_eq_setOf_isAtom`
- `Papers.arxiv_2602_19189.prdaAtomsAux`, `Papers.arxiv_2602_19189.prdaAtoms`,
  `Papers.arxiv_2602_19189.thm_prda_atoms`, `Papers.arxiv_2602_19189.prdaAtoms_eq_rdaAtoms`

## Source correspondence

- `main.tex`, Section 3 (lines 295–336, 523–542):
  Theorem 3.3, Algorithm 2, and Algorithm 3.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

section RDAAndPRDA

variable {V : Type*} {G : SimpleGraph V}

lemma exists_min_of_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : U.Nonempty) :
    ∃ u ∈ U, ∀ x ∈ U, α u ≤ α x := by
  classical
  let s := (Set.toFinite U).toFinset
  obtain ⟨u, hu, hmin⟩ := s.exists_min_image α ((Set.Finite.toFinset_nonempty _).mpr hU)
  exact ⟨u, (Set.Finite.mem_toFinset _).mp hu,
    fun x hx ↦ hmin x ((Set.Finite.mem_toFinset _).mpr hx)⟩

/-- The vertex `u ∈ U` minimizing `α` on a nonempty finite set `U ⊆ V`. -/
@[nolint defsWithUnderscore]
noncomputable def mcsMinVert [Finite V] (α : V → ℕ) (U : Set V) (hU : U.Nonempty) : U :=
  ⟨(exists_min_of_nonempty α hU).choose, (exists_min_of_nonempty α hU).choose_spec.1⟩

theorem mcsMinVert_le [Finite V] (α : V → ℕ) {U : Set V} (hU : U.Nonempty)
    {x : V} (hx : x ∈ U) : α (mcsMinVert α U hU).1 ≤ α x := by
  dsimp only [mcsMinVert]; exact (exists_min_of_nonempty α hU).choose_spec.2 x hx

/-- Auxiliary tail-recursive loop of the Recursive Decomposition Algorithm (Algorithm 2, RDA)
accumulating the discovered atoms of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaTraceAux (G : SimpleGraph V) [Finite V] (α : V → ℕ)
    (U : Set V) (acc : List (Set V)) : List (Set V) := by
  classical
  exact if hU : U.Nonempty then
    rdaTraceAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU)))
      (if ∀ W ∈ acc, ¬ (rdaStepHull G U (mcsMinVert α U hU) ⊆ W) then
        acc ++ [rdaStepHull G U (mcsMinVert α U hU)] else acc)
  else acc
termination_by U.ncard
decreasing_by exact ncard_rdaNextVerts_rdaStepHull_lt (mcsMinVert α U hU)

theorem rdaTraceAux_of_nonempty [Finite V] (α : V → ℕ) {U : Set V}
    (hU : U.Nonempty) (acc : List (Set V))
    [Decidable (∀ W ∈ acc, ¬ (rdaStepHull G U (mcsMinVert α U hU) ⊆ W))] :
    rdaTraceAux G α U acc = rdaTraceAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU)))
        (if ∀ W ∈ acc, ¬ (rdaStepHull G U (mcsMinVert α U hU) ⊆ W) then
          acc ++ [rdaStepHull G U (mcsMinVert α U hU)] else acc) := by
  conv_lhs => rw [rdaTraceAux]
  simp only [hU, ↓reduceDIte]; congr 1; split_ifs <;> rfl

theorem rdaTraceAux_of_not_nonempty [Finite V] (α : V → ℕ) {U : Set V}
    (hU : ¬ U.Nonempty) (acc : List (Set V)) : rdaTraceAux G α U acc = acc := by
  conv_lhs => rw [rdaTraceAux]; simp only [hU, ↓reduceDIte]

/-- Auxiliary list of all step hulls $H$ examined by RDA starting from active vertex set `U`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaStepHullsAux (G : SimpleGraph V) [Finite V] (α : V → ℕ)
    (U : Set V) : List (Set V) := by
  classical
  exact if hU : U.Nonempty then
    rdaStepHull G U (mcsMinVert α U hU) ::
      rdaStepHullsAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU)))
  else []
termination_by U.ncard
decreasing_by exact ncard_rdaNextVerts_rdaStepHull_lt (mcsMinVert α U hU)

theorem rdaStepHullsAux_of_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : U.Nonempty) :
    rdaStepHullsAux G α U = rdaStepHull G U (mcsMinVert α U hU) ::
        rdaStepHullsAux G α (rdaNextVerts G U (rdaStepHull G U (mcsMinVert α U hU))) := by
  conv_lhs => rw [rdaStepHullsAux]; simp only [hU, ↓reduceDIte]

theorem rdaStepHullsAux_of_not_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : ¬ U.Nonempty) :
    rdaStepHullsAux G α U = [] := by
  conv_lhs => rw [rdaStepHullsAux]; simp only [hU, ↓reduceDIte]

/-- The list of step hulls examined across all iterations of the Recursive Decomposition Algorithm
(RDA) on `G`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaStepHulls (G : SimpleGraph V) [Finite V] (α : V → ℕ) : List (Set V) :=
  rdaStepHullsAux G α Set.univ

lemma rdaStepHulls_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaStepHulls G α = rdaStepHullsAux G α Set.univ := by rfl

/-- The set $\mathcal{U}_G$ of atoms returned by the Recursive Decomposition Algorithm (Algorithm 2,
RDA) on `G` with ordering `α`. -/
@[nolint defsWithUnderscore]
noncomputable def rdaAtoms (G : SimpleGraph V) [Finite V] (α : V → ℕ) : Set (Set V) :=
  {H : Set V | H ∈ rdaTraceAux G α Set.univ []}

lemma rdaAtoms_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    rdaAtoms G α = {H : Set V | H ∈ rdaTraceAux G α Set.univ []} := by rfl

private lemma rdaTraceAux_spec [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) :
    ∀ (n : ℕ) {U : Set V} {acc : List (Set V)}, U.ncard ≤ n →
      (∀ W ∈ acc, IsAtom G W) → (∀ A, IsAtom G A → A ∉ acc → A ⊆ U) →
      (∀ (U' : Set V) (v' : V), U' ⊆ U → v' ∈ U' → (∀ x ∈ U', α v' ≤ α x) →
        (∀ W ∈ acc, ¬ (G.closedNeighborSet v' ∩ U' ⊆ W)) →
        ∃ D ⊆ U, IsConvexSubgraph G D ∧ G.closedNeighborSet v' ∩ U' ⊆ D) →
      ∀ H : Set V, H ∈ rdaTraceAux G α U acc ↔ IsAtom G H := by
  classical
  intro n; induction n with
  | zero =>
    intro U acc hU0 hacc_atoms hacc_cov _ H
    have hU_emp : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp (Nat.le_zero.mp hU0)
    rw [rdaTraceAux_of_not_nonempty α (hU_emp ▸ Set.not_nonempty_empty)]
    refine ⟨fun h ↦ hacc_atoms H h, fun hH ↦ ?_⟩
    by_contra hnot; obtain ⟨x, hx⟩ := hH.nonempty; exact (hU_emp ▸ hacc_cov H hH hnot hx).elim
  | succ n ih =>
    intro U acc hUn hacc_atoms hacc_cov hbranch H; by_cases hU : U.Nonempty
    · rw [rdaTraceAux_of_nonempty α hU]; let u := mcsMinVert α U hU; let Hu := rdaStepHull G U u
      have hu_min : ∀ x ∈ U, α u.1 ≤ α x := fun x hx ↦ mcsMinVert_le α hU hx
      have hlt : (rdaNextVerts G U Hu).ncard < U.ncard := ncard_rdaNextVerts_rdaStepHull_lt u
      have hle : (rdaNextVerts G U Hu).ncard ≤ n := by omega
      have hHu_conv : IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' Hu) :=
        isConvexSubgraph_induce_preimage_rdaStepHull G U u
      by_cases hnew : ∀ W ∈ acc, ¬ (Hu ⊆ W)
      · have hnot_N : ∀ W ∈ acc, ¬ (G.closedNeighborSet u.1 ∩ U ⊆ W) :=
          fun W hW hsub ↦ hnew W hW (rdaStepHull_subset_of_isConvexSubgraph u
            (hacc_atoms W hW).isConvexSubgraph hsub)
        obtain ⟨D, hDU, hD_conv, hND⟩ := hbranch U u.1 Set.Subset.rfl u.2 hu_min hnot_N
        have hHu_atom : IsAtom G Hu :=
          isAtom_rdaStepHull_of_convex_branch hα hDU hD_conv hu_min hND hacc_cov hnew
        rw [ite_eq_left_iff.mpr fun h ↦ (h hnew).elim]; refine ih hle ?_ ?_ ?_ H
        · intro W hW; rcases List.mem_append.mp hW with hW_acc | hW_Hu
          · exact hacc_atoms W hW_acc
          · rw [List.mem_singleton] at hW_Hu; exact hW_Hu ▸ hHu_atom
        · intro A hA hA_not
          have hA_not_acc : A ∉ acc := fun h ↦ hA_not (List.mem_append_left _ h)
          have hA_ne_Hu : A ≠ Hu := fun h ↦ hA_not (List.mem_append_right _ (by simp [h, Hu, u]))
          exact subset_rdaNextVerts_of_isPrimeSubgraph hHu_conv hA.isPrimeSubgraph
            (hacc_cov A hA hA_not_acc) fun hsub ↦
              hA_ne_Hu (hA.eq_of_isPrimeSubgraph_of_subset hHu_atom.isPrimeSubgraph hsub).symm
        · intro U' v' hU' hv'U' hv'_min hnot_acc'
          obtain ⟨D₀, hD₀U, hD₀_conv, hND₀⟩ :=
            hbranch U' v' (hU'.trans (rdaNextVerts_subset G U Hu)) hv'U' hv'_min
              fun W hW ↦ hnot_acc' W (List.mem_append_left _ hW)
          exact exists_convex_branch_rdaNextVerts hα hD₀U hD₀_conv hHu_conv hv'U'
            hv'_min hND₀ (hnot_acc' Hu (List.mem_append_right _ (by simp [Hu, u])))
      · rw [ite_eq_right_iff.mpr fun h ↦ (hnew h).elim]
        push Not at hnew; obtain ⟨W₀, hW₀_acc, hHu_W₀⟩ := hnew; refine ih hle hacc_atoms ?_ ?_ H
        · intro A hA hA_not_acc
          exact subset_rdaNextVerts_of_isPrimeSubgraph hHu_conv hA.isPrimeSubgraph
            (hacc_cov A hA hA_not_acc) fun hsub ↦
              hA_not_acc ((hA.eq_of_isPrimeSubgraph_of_subset
                (hacc_atoms W₀ hW₀_acc).isPrimeSubgraph
                (hsub.trans hHu_W₀)).symm ▸ hW₀_acc)
        · intro U' v' hU' hv'U' hv'_min hnot_acc
          obtain ⟨D₀, hD₀U, hD₀_conv, hND₀⟩ :=
            hbranch U' v' (hU'.trans (rdaNextVerts_subset G U Hu)) hv'U' hv'_min hnot_acc
          exact exists_convex_branch_rdaNextVerts hα hD₀U hD₀_conv hHu_conv hv'U'
            hv'_min hND₀ fun hsub ↦ hnot_acc W₀ hW₀_acc (hsub.trans hHu_W₀)
    · rw [rdaTraceAux_of_not_nonempty α hU]
      have hU_emp : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
      refine ⟨fun h ↦ hacc_atoms H h, fun hH ↦ ?_⟩
      by_contra hnot; obtain ⟨x, hx⟩ := hH.nonempty; exact (hU_emp ▸ hacc_cov H hH hnot hx).elim

/-- **Theorem 3.3**: The Recursive Decomposition Algorithm (Algorithm 2, RDA) returns precisely all
atoms of `G`. -/
theorem thm_rda_atoms [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) (H : Set V) :
    H ∈ rdaAtoms G α ↔ IsAtom G H := by
  rw [rdaAtoms_def]
  exact rdaTraceAux_spec hα (Set.univ : Set V).ncard le_rfl (by simp) (by simp)
    (fun _ _ _ _ _ _ ↦ ⟨Set.univ, Set.Subset.rfl, isConvexSubgraph_univ G, Set.subset_univ _⟩) H

/-- Set-equality characterization of the RDA atom family:
`rdaAtoms G α = {H : Set V | IsAtom G H}`. -/
theorem rdaAtoms_eq_setOf_isAtom [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) :
    rdaAtoms G α = {H : Set V | IsAtom G H} := Set.ext (thm_rda_atoms hα)

private lemma image_setClosedNeighborSet_subset_rdaNextVerts {U H : Set V} {M : Set U}
    (hM : IsConnectedComponentOf (G.induce U) (Subtype.val ⁻¹' (U \ H)) M) :
    Subtype.val '' ((G.induce U).setClosedNeighborSet M) ⊆ rdaNextVerts G U H := by
  classical
  rw [rdaNextVerts_def]
  rintro _ ⟨w, hw, rfl⟩; refine ⟨w, ?_, rfl⟩
  rw [(G.induce U).setClosedNeighborSet_eq_union_externalNeighborSet] at hw ⊢
  rcases hw with hwM | ⟨_, z, hzM, hadj⟩
  · exact Or.inl (hM.subset hwM)
  · exact if hwUH : w ∈ Subtype.val ⁻¹' (U \ H) then Or.inl hwUH
      else Or.inr ⟨hwUH, z, hM.subset hzM, hadj⟩

/-- Auxiliary recursive function of the Parallel Recursive Decomposition Algorithm (Algorithm 3,
PRDA), branching in parallel across all connected components `M` of `G_U` on `U \ H`. -/
@[nolint defsWithUnderscore]
noncomputable def prdaAtomsAux (G : SimpleGraph V) [Finite V] (α : V → ℕ)
    (U : Set V) : Set (Set V) := by
  classical
  exact if hU : U.Nonempty then
    {rdaStepHull G U (mcsMinVert α U hU)} ∪ ⋃ (M : Set U) (_ : IsConnectedComponentOf (G.induce U)
          (Subtype.val ⁻¹' (U \ rdaStepHull G U (mcsMinVert α U hU))) M),
        prdaAtomsAux G α (Subtype.val '' ((G.induce U).setClosedNeighborSet M))
  else ∅
termination_by U.ncard
decreasing_by
  exact lt_of_le_of_lt
    (Set.ncard_le_ncard (image_setClosedNeighborSet_subset_rdaNextVerts ‹_›) (Set.toFinite _))
    (ncard_rdaNextVerts_rdaStepHull_lt (mcsMinVert α U hU))

theorem prdaAtomsAux_of_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : U.Nonempty) :
    prdaAtomsAux G α U = {rdaStepHull G U (mcsMinVert α U hU)} ∪ ⋃ (M : Set U)
          (_ : IsConnectedComponentOf (G.induce U)
            (Subtype.val ⁻¹' (U \ rdaStepHull G U (mcsMinVert α U hU))) M),
          prdaAtomsAux G α (Subtype.val '' ((G.induce U).setClosedNeighborSet M)) := by
  conv_lhs => rw [prdaAtomsAux]; simp only [hU, ↓reduceDIte]

theorem prdaAtomsAux_of_not_nonempty [Finite V] (α : V → ℕ) {U : Set V} (hU : ¬ U.Nonempty) :
    prdaAtomsAux G α U = ∅ := by
  conv_lhs => rw [prdaAtomsAux]; simp only [hU, ↓reduceDIte]

/-- The set $\mathcal{U}_G$ of atoms returned by the Parallel Recursive Decomposition Algorithm
(Algorithm 3, PRDA) on `G` with ordering `α`. -/
@[nolint defsWithUnderscore]
noncomputable def prdaAtoms (G : SimpleGraph V) [Finite V] (α : V → ℕ) : Set (Set V) :=
  prdaAtomsAux G α Set.univ

lemma prdaAtoms_def (G : SimpleGraph V) [Finite V] (α : V → ℕ) :
    prdaAtoms G α = prdaAtomsAux G α Set.univ := by rfl

private lemma prdaAtomsAux_spec [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) :
    ∀ (n : ℕ) {U : Set V}, U.ncard ≤ n → IsConvexSubgraph G U →
      (∀ B ⊆ U, IsAtom (G.induce U) (Subtype.val ⁻¹' B) ↔ IsAtom G B) →
      prdaAtomsAux G α U = {A : Set V | A ⊆ U ∧ IsAtom G A} := by
  intro n; induction n with
  | zero =>
    intro U hU0 _ _
    have hU_emp : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp (Nat.le_zero.mp hU0)
    rw [prdaAtomsAux_of_not_nonempty α (hU_emp ▸ Set.not_nonempty_empty)]
    ext A; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    intro hAU hA; obtain ⟨x, hx⟩ := hA.nonempty; exact (hU_emp ▸ hAU hx).elim
  | succ n ih =>
    intro U hUn hU_conv hU_atoms; by_cases hU : U.Nonempty
    · rw [prdaAtomsAux_of_nonempty α hU]; let u := mcsMinVert α U hU; let Hu := rdaStepHull G U u
      have hu_min : ∀ x ∈ U, α u.1 ≤ α x := fun x hx ↦ mcsMinVert_le α hU hx
      have hHu_U : Hu ⊆ U := rdaStepHull_subset G U u
      have hHu_atom' : IsAtom (G.induce U) (Subtype.val ⁻¹' Hu) := by
        change IsAtom (G.induce U) (Subtype.val ⁻¹' rdaStepHull G U u)
        rw [rdaStepHull_def, Set.preimage_image_eq _ Subtype.val_injective]
        exact isAtom_monophonicHull_closedNeighborSet_of_forall_isClique_not_isVertexSep
          fun S' _ _ hS'cl huS' hua hub ↦
            hα.not_isVertexSep_induce_of_isConvexSubgraph_subset Set.Subset.rfl hU_conv
              hu_min Set.inter_subset_right hS'cl huS' hua hub
      have hHu_atom : IsAtom G Hu := (hU_atoms Hu hHu_U).mp hHu_atom'
      have hHu_conv' : IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' Hu) :=
        hHu_atom'.isConvexSubgraph
      have hcompl_eq : (Subtype.val ⁻¹' Hu : Set U)ᶜ = Subtype.val ⁻¹' (U \ Hu) := by ext z; simp
      have hM_spec (M : Set U)
          (hM : IsConnectedComponentOf (G.induce U) (Subtype.val ⁻¹' (U \ Hu)) M) :
          let UM := Subtype.val '' ((G.induce U).setClosedNeighborSet M)
          UM.ncard ≤ n ∧ UM ⊆ U ∧ IsConvexSubgraph G UM ∧
            ∀ B ⊆ UM, IsAtom (G.induce UM) (Subtype.val ⁻¹' B) ↔ IsAtom G B := by
        intro UM
        have hM' : IsConnectedComponentOf (G.induce U) (Subtype.val ⁻¹' Hu)ᶜ M :=
          hcompl_eq.symm ▸ hM
        have hUM_next : UM ⊆ rdaNextVerts G U Hu :=
          image_setClosedNeighborSet_subset_rdaNextVerts hM
        have hUM_U : UM ⊆ U := hUM_next.trans (rdaNextVerts_subset G U Hu)
        have hlt : UM.ncard < U.ncard :=
          lt_of_le_of_lt (Set.ncard_le_ncard hUM_next (Set.toFinite _))
            (ncard_rdaNextVerts_rdaStepHull_lt u)
        have hpre_UM : Subtype.val ⁻¹' UM = (G.induce U).setClosedNeighborSet M :=
          Set.preimage_image_eq _ Subtype.val_injective
        have hUM_conv : IsConvexSubgraph G UM := hU_conv.of_induce hUM_U (hpre_UM.symm ▸
            isConvexSubgraph_setClosedNeighborSet_of_isClique_externalNeighborSet
              ((isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique.mp hHu_conv') M hM'))
        refine ⟨by omega, hUM_U, hUM_conv, fun B hBUM ↦ ?_⟩
        have hBU : B ⊆ U := hBUM.trans hUM_U; rw [← hU_atoms B hBU]
        have hB'_sub : (Subtype.val ⁻¹' B : Set U) ⊆ (G.induce U).setClosedNeighborSet M :=
          fun z hz ↦ hpre_UM ▸ hBUM hz
        rw [← isAtom_induce_setClosedNeighborSet_iff hHu_conv' hM' hB'_sub,
          isAtom_induce_preimage_iff hB'_sub, isAtom_induce_preimage_iff hBUM,
          isPrimeSubgraph_induce_preimage_iff hBU]
        refine and_congr_right fun _ ↦ ⟨fun h C' hC' hC'p hBC' ↦ ?_, fun h B' hB'UM hB' hBB' ↦ ?_⟩
        · have hC'UM : Subtype.val '' C' ⊆ UM := by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hC' hz, rfl⟩
          have hC'U : Subtype.val '' C' ⊆ U := hC'UM.trans hUM_U
          have hpreC' : Subtype.val ⁻¹' (Subtype.val '' C') = C' :=
            Set.preimage_image_eq C' Subtype.val_injective
          have hEq := h (Subtype.val '' C') hC'UM
            ((isPrimeSubgraph_induce_preimage_iff hC'U).mp (hpreC'.symm ▸ hC'p))
            (fun x hx ↦ ⟨⟨x, hBU hx⟩, hBC' hx, rfl⟩)
          rw [← hpreC', hEq]
        · have hB'U : B' ⊆ U := hB'UM.trans hUM_U
          have hC'_sub : (Subtype.val ⁻¹' B' : Set U) ⊆ (G.induce U).setClosedNeighborSet M :=
            fun z hz ↦ hpre_UM ▸ hB'UM hz
          have hEq := h (Subtype.val ⁻¹' B') hC'_sub
            ((isPrimeSubgraph_induce_preimage_iff hB'U).mpr hB') (fun z hz ↦ hBB' hz)
          have h1' : Subtype.val '' (Subtype.val ⁻¹' B' : Set U) = B' :=
            Set.image_preimage_eq_iff.mpr (hB'U.trans (by simp))
          have h2' : Subtype.val '' (Subtype.val ⁻¹' B : Set U) = B :=
            Set.image_preimage_eq_iff.mpr (hBU.trans (by simp))
          rw [← h1', hEq, h2']
      ext A; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨M, hM, hA_M⟩)
        · exact ⟨hHu_U, hHu_atom⟩
        · obtain ⟨hle, hUM_U, hUM_conv, hUM_atoms⟩ := hM_spec M hM
          rw [ih hle hUM_conv hUM_atoms] at hA_M; exact ⟨hA_M.1.trans hUM_U, hA_M.2⟩
      · rintro ⟨hAU, hA_atom⟩; by_cases hAHu : A ⊆ Hu
        · exact Or.inl (hA_atom.eq_of_isPrimeSubgraph_of_subset hHu_atom.isPrimeSubgraph hAHu).symm
        · right; rw [Set.not_subset] at hAHu; obtain ⟨y, hyA, hyHu⟩ := hAHu
          have hyU : y ∈ U := hAU hyA
          have hyc : (⟨y, hyU⟩ : U) ∈ (Subtype.val ⁻¹' Hu : Set U)ᶜ := hyHu
          let M := connectedComponentOf (G.induce U) (Subtype.val ⁻¹' Hu)ᶜ ⟨y, hyU⟩ hyc
          have hM' : IsConnectedComponentOf (G.induce U) (Subtype.val ⁻¹' Hu)ᶜ M :=
            isConnectedComponentOf_connectedComponentOf (G.induce U) _ hyc
          have hM : IsConnectedComponentOf (G.induce U) (Subtype.val ⁻¹' (U \ Hu)) M :=
            hcompl_eq ▸ hM'
          obtain ⟨hle, _, hUM_conv, hUM_atoms⟩ := hM_spec M hM
          have hA'_prime := ((hU_atoms A hAU).mpr hA_atom).isPrimeSubgraph
          have hA'_sub :=
            hA'_prime.subset_setClosedNeighborSet_of_isConvexSubgraph hHu_conv' hyA hyc
          refine ⟨M, hM, ?_⟩; rw [ih hle hUM_conv hUM_atoms]
          exact ⟨fun x hxA ↦ ⟨⟨x, hAU hxA⟩, hA'_sub hxA, rfl⟩, hA_atom⟩
    · rw [prdaAtomsAux_of_not_nonempty α hU]
      have hU_emp : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
      ext A; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
      intro hAU hA; obtain ⟨x, hx⟩ := hA.nonempty; exact (hU_emp ▸ hAU hx).elim

/-- **Correctness of Algorithm 3 (PRDA)**: The Parallel Recursive Decomposition Algorithm returns
precisely all atoms of `G`. -/
theorem thm_prda_atoms [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) (H : Set V) :
    H ∈ prdaAtoms G α ↔ IsAtom G H := by
  have huniv (B : Set V) (hB : B ⊆ Set.univ) :
      IsAtom (G.induce Set.univ) (Subtype.val ⁻¹' B) ↔ IsAtom G B := by
    rw [isAtom_induce_preimage_iff hB, isAtom_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun B' hB' hBB' ↦ h2 B' (Set.subset_univ B') hB' hBB'⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun B' _ hB' hBB' ↦ h2 B' hB' hBB'⟩⟩
  have hEq := prdaAtomsAux_spec hα (Set.univ : Set V).ncard le_rfl (isConvexSubgraph_univ G) huniv
  rw [prdaAtoms_def, hEq]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.subset_univ H, h⟩⟩

/-- Equivalence between the Parallel Recursive Decomposition Algorithm (PRDA) and the Recursive
Decomposition Algorithm (RDA): `prdaAtoms G α = rdaAtoms G α`. -/
theorem prdaAtoms_eq_rdaAtoms [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) :
    prdaAtoms G α = rdaAtoms G α := by
  ext H; rw [thm_prda_atoms hα, thm_rda_atoms hα]

end RDAAndPRDA

end Papers.arxiv_2602_19189
