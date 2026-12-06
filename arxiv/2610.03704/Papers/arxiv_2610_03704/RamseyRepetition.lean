module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Patrick Schmitteckert,
   "Non-isomorphic graphs have distinct vertex-Ramsey classes", arXiv:2610.03704,
   https://arxiv.org/abs/2610.03704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03704.Defs

import PaperLib.Combinatorics.GirthRamseyTheory.InducedVertexRamsey
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Papers.arxiv_2610_03704.HypergraphConstruction

/-!
# Ramsey Repetition Property and Connectedness Characterization

This module formalizes the characterization of the `k`-color Ramsey repetition property in
`Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`): for every
`k ≥ 1`, a finite nonempty simple graph `H` has the `k`-color Ramsey repetition property if and
only if `H` is connected, and consequently any connected graph and disconnected graph are separated
by a finite nonempty induced vertex-Ramsey witness.

## Main declarations

- `Papers.arxiv_2610_03704.componentCompleteJoin`,
  `Papers.arxiv_2610_03704.componentCompleteJoin_def`,
  `Papers.arxiv_2610_03704.componentCompleteJoin_adj`:
  complete join `H₁ ∨ ⋯ ∨ H_t` of all connected components of `H` on
  `Σ C : H.ConnectedComponent, C`.
- `Papers.arxiv_2610_03704.indepNum_componentCompleteJoin_lt_indepNum`:
  strict independence-number drop `α(H₁ ∨ ⋯ ∨ H_t) < α(H)` whenever `H` is finite, nonempty,
  and disconnected.
- `Papers.arxiv_2610_03704.hasRamseyRepetitionProperty_of_connected`,
  `Papers.arxiv_2610_03704.connected_of_hasRamseyRepetitionProperty`,
  `Papers.arxiv_2610_03704.hasRamseyRepetitionProperty_iff_connected`:
  equivalence between the `k`-color Ramsey repetition property and graph connectivity (`k ≥ 1`).
- `Papers.arxiv_2610_03704.exists_fin_inducedVertexRamsey_ne_of_connected_xor`,
  `Papers.arxiv_2610_03704.inducedVertexRamseyClass_ne_of_connected_xor`:
  finite separating host and induced vertex-Ramsey class separation between a connected graph and
  a disconnected graph.

## Source correspondence

- `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`):
  - Section 2, Lemma 2.1 (lines 174–195):
    `componentCompleteJoin`, `indepNum_componentCompleteJoin_lt_indepNum`,
    `hasRamseyRepetitionProperty_of_connected`, `connected_of_hasRamseyRepetitionProperty`,
    `hasRamseyRepetitionProperty_iff_connected`.
  - Section 3 (line 212): connected/disconnected reduction via Lemma 2.1
    (`exists_fin_inducedVertexRamsey_ne_of_connected_xor`,
    `inducedVertexRamseyClass_ne_of_connected_xor`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03704

open SimpleGraph
open scoped Finset

universe u

/-! ### 1. Complete Join of Connected Components -/

section ComponentCompleteJoin

variable {W : Type*}

/-- The complete join `H₁ ∨ ⋯ ∨ H_t` of all connected components of a simple graph `H`: two
vertices in `Σ C : H.ConnectedComponent, C` are adjacent if and only if they lie in the same
connected component with `H.Adj x.2.1 y.2.1`, or they lie in distinct connected components
(`x.1 ≠ y.1`). -/
@[nolint defsWithUnderscore]
def componentCompleteJoin (H : SimpleGraph W) :
    SimpleGraph (Σ C : H.ConnectedComponent, C) where
  Adj x y := (x.1 = y.1 ∧ H.Adj x.2.1 y.2.1) ∨ x.1 ≠ y.1
  symm := ⟨fun _ _ h ↦
    h.elim (fun ⟨heq, hadj⟩ ↦ .inl ⟨heq.symm, hadj.symm⟩) (.inr ∘ Ne.symm)⟩
  loopless := ⟨fun x h ↦
    h.elim (fun ⟨_, hadj⟩ ↦ H.loopless.irrefl x.2.1 hadj) (fun hne ↦ hne rfl)⟩

/-- Unapplied adjacency characterization of `componentCompleteJoin`. -/
lemma componentCompleteJoin_def (H : SimpleGraph W) :
    (componentCompleteJoin H).Adj =
      fun x y ↦ (x.1 = y.1 ∧ H.Adj x.2.1 y.2.1) ∨ x.1 ≠ y.1 := by
  rfl

/-- Two vertices in `componentCompleteJoin H` are adjacent if and only if they belong to the same
connected component and are adjacent in `H`, or they belong to distinct connected components. -/
@[simp]
theorem componentCompleteJoin_adj (H : SimpleGraph W)
    (x y : Σ C : H.ConnectedComponent, C) :
    (componentCompleteJoin H).Adj x y ↔
      (x.1 = y.1 ∧ H.Adj x.2.1 y.2.1) ∨ x.1 ≠ y.1 := by
  rfl

private lemma coe_cast_connectedComponent {H : SimpleGraph W}
    {C₁ C₂ : H.ConnectedComponent} (h : C₁ = C₂) (y : C₂) :
    (h ▸ y : C₁).1 = y.1 := by
  cases h
  rfl

private def isoDisjointUnionComponents (H : SimpleGraph W) :
    H ≃g disjointUnion (fun C : H.ConnectedComponent ↦ C.toSimpleGraph) where
  toFun w := ⟨H.connectedComponentMk w, ⟨w, ConnectedComponent.connectedComponentMk_mem⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨C, ⟨w, hw⟩⟩
    have hw' : H.connectedComponentMk w = C := ConnectedComponent.mem_supp_iff C w |>.mp hw
    cases hw'
    rfl
  map_rel_iff' := by
    intro u v
    change (disjointUnion (fun C : H.ConnectedComponent ↦ C.toSimpleGraph)).Adj
      ⟨H.connectedComponentMk u, ⟨u, ConnectedComponent.connectedComponentMk_mem⟩⟩
      ⟨H.connectedComponentMk v, ⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩ ↔ H.Adj u v
    rw [disjointUnion_adj]
    constructor
    · rintro ⟨h, hadj⟩
      dsimp only at h hadj
      change H.Adj u (h ▸ (⟨v, ConnectedComponent.connectedComponentMk_mem⟩ :
        H.connectedComponentMk v)).1 at hadj
      rwa [coe_cast_connectedComponent] at hadj
    · intro hadj
      have h : H.connectedComponentMk u = H.connectedComponentMk v :=
        ConnectedComponent.sound hadj.reachable
      refine ⟨h, ?_⟩
      change H.Adj u (h ▸ (⟨v, ConnectedComponent.connectedComponentMk_mem⟩ :
        H.connectedComponentMk v)).1
      rwa [coe_cast_connectedComponent]

private lemma two_le_card_connectedComponent_of_not_connected [Nonempty W]
    {H : SimpleGraph W} [Fintype H.ConnectedComponent] (hnot : ¬ H.Connected) :
    2 ≤ Fintype.card H.ConnectedComponent := by
  by_contra hlt
  have hsub : Subsingleton H.ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hpre : H.Preconnected := fun u v ↦
    ConnectedComponent.exact (Subsingleton.elim (H.connectedComponentMk u)
      (H.connectedComponentMk v))
  exact hnot ⟨hpre⟩

private lemma one_le_indepNum_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.indepNum := by
  rw [← cliqueNum_compl]
  exact Nat.one_le_iff_ne_zero.mpr Gᶜ.cliqueNum_ne_zero_of_finite

/-- For any finite nonempty disconnected simple graph `H`, the independence number of the complete
join `componentCompleteJoin H` of its connected components is strictly smaller than
`H.indepNum`. -/
theorem indepNum_componentCompleteJoin_lt_indepNum [Finite W] [Nonempty W]
    {H : SimpleGraph W} (hnot : ¬ H.Connected) :
    (componentCompleteJoin H).indepNum < H.indepNum := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have ht : 2 ≤ Fintype.card H.ConnectedComponent :=
    two_le_card_connectedComponent_of_not_connected hnot
  have hH_indep : H.indepNum = ∑ C : H.ConnectedComponent, C.toSimpleGraph.indepNum := by
    rw [indepNum_eq_of_iso (isoDisjointUnionComponents H), indepNum_disjointUnion]
  obtain ⟨S, hS⟩ := (componentCompleteJoin H).exists_isNIndepSet_indepNum
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have h0 : (componentCompleteJoin H).indepNum = 0 := by
      simpa using hS.card_eq.symm
    have hpos : 1 ≤ H.indepNum := one_le_indepNum_of_nonempty H
    omega
  · let C₀ : H.ConnectedComponent := x₀.1
    have hsame : ∀ y ∈ S, y.1 = C₀ := by
      intro y hy
      by_contra hne
      have hxy : x₀ ≠ y := fun h ↦ hne (congrArg Sigma.fst h).symm
      exact hS.isIndepSet hx₀ hy hxy (Or.inr (Ne.symm hne))
    let mkC₀ : C₀ ↪ Σ C : H.ConnectedComponent, C :=
      ⟨fun u ↦ ⟨C₀, u⟩, fun _ _ h ↦ by cases h; rfl⟩
    let fiber : Finset C₀ := S.preimage mkC₀ mkC₀.injective.injOn
    have hS_eq : S = fiber.map mkC₀ := by
      ext ⟨C, v⟩
      simp only [fiber, mkC₀, Finset.mem_map, Finset.mem_preimage]
      constructor
      · intro hv
        have hC : C = C₀ := hsame ⟨C, v⟩ hv
        subst hC
        exact ⟨v, hv, rfl⟩
      · rintro ⟨u, hu, heq⟩
        cases heq
        exact hu
    have hcard_S : #S = #fiber := by
      rw [hS_eq, Finset.card_map]
    have hfiber_indep : C₀.toSimpleGraph.IsIndepSet (fiber : Set C₀) := by
      intro u hu v hv huv hadj
      have hu_S : mkC₀ u ∈ S := Finset.mem_preimage.mp hu
      have hv_S : mkC₀ v ∈ S := Finset.mem_preimage.mp hv
      exact hS.isIndepSet hu_S hv_S (fun h ↦ huv (mkC₀.injective h)) (Or.inl ⟨rfl, hadj⟩)
    have hle_C₀ : (componentCompleteJoin H).indepNum ≤ C₀.toSimpleGraph.indepNum := by
      rw [← hS.card_eq, hcard_S]
      exact hfiber_indep.card_le_indepNum
    obtain ⟨C₁, hC₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) C₀
    have hpair_le :
        C₀.toSimpleGraph.indepNum + C₁.toSimpleGraph.indepNum ≤ H.indepNum := by
      rw [hH_indep,
        ← Finset.sum_pair (f := fun C : H.ConnectedComponent ↦ C.toSimpleGraph.indepNum) hC₁.symm]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have _ : Nonempty C₁ := C₁.connected_toSimpleGraph.nonempty
    have hC₁_pos : 1 ≤ C₁.toSimpleGraph.indepNum :=
      one_le_indepNum_of_nonempty C₁.toSimpleGraph
    omega

end ComponentCompleteJoin

/-! ### 2. Characterization of the Ramsey Repetition Property -/

section RamseyRepetition

private lemma disjointUnion_const_adj {ι α : Type*} (G : SimpleGraph α)
    (x y : Σ _ : ι, α) :
    (disjointUnion (fun _ : ι ↦ G)).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  constructor
  · rintro ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, hadj⟩
  · rintro ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, hadj⟩

private def disjointUnionCongrIso {ι V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) :
    disjointUnion (fun _ : ι ↦ G₁) ≃g disjointUnion (fun _ : ι ↦ G₂) where
  toEquiv := Equiv.sigmaCongrRight fun _ ↦ e.toEquiv
  map_rel_iff' := by
    intro x y
    rw [disjointUnion_const_adj, disjointUnion_const_adj]
    exact and_congr_right' e.map_adj_iff

private lemma exists_fin_disjointUnion_sep_of_not_connected {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W} (hnot : ¬ H.Connected) :
    ∃ (m q : ℕ) (A : SimpleGraph (Fin m)),
      0 < m ∧ 1 ≤ q ∧
        ¬ A.IsInducedVertexRamsey (fun _ : Fin k ↦ H) ∧
        (disjointUnion (fun _ : Fin q ↦ A)).IsInducedVertexRamsey (fun _ : Fin k ↦ H) := by
  classical
  let L := componentCompleteJoin H
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (Σ C : H.ConnectedComponent, C) :=
    ⟨⟨H.connectedComponentMk w₀, ⟨w₀, ConnectedComponent.connectedComponentMk_mem⟩⟩⟩
  obtain ⟨m, A, hm, hRA, hindA⟩ := exists_fin_isInducedVertexRamsey_indepNum_eq hk L
  have hind_lt : L.indepNum < H.indepNum := indepNum_componentCompleteJoin_lt_indepNum hnot
  have hnot_ind : ¬ H ⊴ A := by
    rintro ⟨f⟩
    have hle : H.indepNum ≤ A.indepNum := indepNum_mono_embedding f
    omega
  have hnot_RA : ¬ A.IsInducedVertexRamsey (fun _ : Fin k ↦ H) :=
    not_isInducedVertexRamsey_of_not_isIndContained hk A H hnot_ind
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let t := Fintype.card H.ConnectedComponent
  have ht : 2 ≤ t := two_le_card_connectedComponent_of_not_connected hnot
  let q := k * (t - 1) + 1
  have hq : 1 ≤ q := by omega
  refine ⟨m, q, A, hm, hq, hnot_RA, ?_⟩
  rw [isInducedVertexRamsey_iff]
  intro c
  have hex : ∀ j : Fin q, ∃ (col : Fin k) (φ : L ↪g A),
      ∀ z : Σ C : H.ConnectedComponent, C, c ⟨j, φ z⟩ = col :=
    fun j ↦ isInducedVertexRamsey_iff.mp hRA (fun x ↦ c ⟨j, x⟩)
  choose col φ hφ using hex
  have hpig : ∃ i₀ : Fin k, t ≤ #(Finset.univ.filter fun j : Fin q ↦ col j = i₀) := by
    by_contra! hlt
    have hle : ∀ i : Fin k, #(Finset.univ.filter fun j : Fin q ↦ col j = i) ≤ t - 1 :=
      fun i ↦ Nat.le_sub_one_of_lt (hlt i)
    have hsum : ∑ i : Fin k, #(Finset.univ.filter fun j : Fin q ↦ col j = i) ≤
        ∑ _ : Fin k, (t - 1) := Finset.sum_le_sum fun i _ ↦ hle i
    have hcard : #(Finset.univ : Finset (Fin q)) =
        ∑ i : Fin k, #(Finset.univ.filter fun j : Fin q ↦ col j = i) :=
      Finset.card_eq_sum_card_fiberwise fun j _ ↦ Finset.mem_univ (col j)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at hcard hsum
    omega
  obtain ⟨i₀, hi₀⟩ := hpig
  let S₀ : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ col j = i₀
  have hi₀_card : Fintype.card H.ConnectedComponent ≤ Fintype.card S₀ := by
    rw [Fintype.card_coe]
    exact hi₀
  let castEmb : Fin (Fintype.card H.ConnectedComponent) ↪ Fin (Fintype.card S₀) :=
    ⟨Fin.castLE hi₀_card, Fin.castLE_injective hi₀_card⟩
  let emb : H.ConnectedComponent ↪ S₀ :=
    (Fintype.equivFin H.ConnectedComponent).toEmbedding.trans
      (castEmb.trans (Fintype.equivFin S₀).symm.toEmbedding)
  let idx : H.ConnectedComponent → Fin q := fun C ↦ (emb C).1
  have hidx_inj : Function.Injective idx := Subtype.val_injective.comp emb.injective
  have hidx_col : ∀ C : H.ConnectedComponent, col (idx C) = i₀ :=
    fun C ↦ (Finset.mem_filter.mp (emb C).2).2
  let mkComp : W → Σ C : H.ConnectedComponent, C :=
    fun w ↦ ⟨H.connectedComponentMk w, ⟨w, ConnectedComponent.connectedComponentMk_mem⟩⟩
  let ψ_fun : W → Σ _ : Fin q, Fin m := fun w ↦
    ⟨idx (H.connectedComponentMk w), φ (idx (H.connectedComponentMk w)) (mkComp w)⟩
  have hψ_inj : Function.Injective ψ_fun := by
    intro u v huv
    have hj : idx (H.connectedComponentMk u) = idx (H.connectedComponentMk v) :=
      congrArg Sigma.fst huv
    have h2 : (ψ_fun u).2 = (ψ_fun v).2 := eq_of_heq (Sigma.mk.inj_iff.mp huv).2
    dsimp only [ψ_fun] at h2
    rw [hj] at h2
    have hpair := (φ (idx (H.connectedComponentMk v))).injective h2
    exact congrArg (fun z : Σ C : H.ConnectedComponent, C ↦ z.2.1) hpair
  let ψ : H ↪g disjointUnion (fun _ : Fin q ↦ A) :=
    { toFun := ψ_fun
      inj' := hψ_inj
      map_rel_iff' := by
        intro u v
        change (disjointUnion (fun _ : Fin q ↦ A)).Adj (ψ_fun u) (ψ_fun v) ↔ H.Adj u v
        rw [disjointUnion_const_adj]
        dsimp only [ψ_fun]
        constructor
        · rintro ⟨hj, hadjA⟩
          have hC : H.connectedComponentMk u = H.connectedComponentMk v := hidx_inj hj
          rw [hj] at hadjA
          have hadjL : L.Adj (mkComp u) (mkComp v) :=
            (φ (idx (H.connectedComponentMk v))).map_adj_iff.mp hadjA
          rcases componentCompleteJoin_adj H _ _ |>.mp hadjL with ⟨_, hadjH⟩ | hne
          · exact hadjH
          · exact False.elim (hne hC)
        · intro hadjH
          have hC : H.connectedComponentMk u = H.connectedComponentMk v :=
            ConnectedComponent.sound hadjH.reachable
          have hj : idx (H.connectedComponentMk u) = idx (H.connectedComponentMk v) :=
            congrArg idx hC
          have hadjL : L.Adj (mkComp u) (mkComp v) := Or.inl ⟨hC, hadjH⟩
          refine ⟨hj, ?_⟩
          rw [hj]
          exact (φ (idx (H.connectedComponentMk v))).map_adj_iff.mpr hadjL }
  refine ⟨i₀, ψ, fun w ↦ ?_⟩
  change c ⟨idx (H.connectedComponentMk w), φ (idx (H.connectedComponentMk w)) (mkComp w)⟩ = i₀
  rw [hφ, hidx_col]

/-- Every connected simple graph `H` has the `k`-color Ramsey repetition property in every
universe `u`. -/
theorem hasRamseyRepetitionProperty_of_connected {k : ℕ} {W : Type*}
    {H : SimpleGraph W} (hH : H.Connected) :
    HasRamseyRepetitionProperty.{u} k H := by
  intro q hq V _ A
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact isInducedVertexRamsey_disjointUnion_iff_of_connected (fun _ : Fin k ↦ hH)

/-- Conversely, for `1 ≤ k`, any finite nonempty simple graph `H` having the `k`-color Ramsey
repetition property in universe `u` is connected. -/
theorem connected_of_hasRamseyRepetitionProperty {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W}
    (hrep : HasRamseyRepetitionProperty.{u} k H) :
    H.Connected := by
  by_contra hnot
  obtain ⟨m, q, A, hm, hq, hnot_RA, hR_qA⟩ :=
    exists_fin_disjointUnion_sep_of_not_connected hk hnot
  let Vu : Type u := ULift.{u} (Fin m)
  let Au : SimpleGraph Vu := A.comap ULift.down
  have : Nonempty Vu := ⟨ULift.up ⟨0, hm⟩⟩
  have hR_qAu : (disjointUnion (fun _ : Fin q ↦ Au)).IsInducedVertexRamsey (fun _ : Fin k ↦ H) :=
    (disjointUnionCongrIso (uliftIso A)).isInducedVertexRamsey_iff.mpr hR_qA
  have hRAu : Au.IsInducedVertexRamsey (fun _ : Fin k ↦ H) := (hrep q hq Vu Au).mp hR_qAu
  exact hnot_RA ((uliftIso A).isInducedVertexRamsey_iff.mp hRAu)

/-- For every `1 ≤ k`, a finite nonempty simple graph `H` has the `k`-color Ramsey repetition
property in universe `u` if and only if `H` is connected. -/
theorem hasRamseyRepetitionProperty_iff_connected {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [Finite W] [Nonempty W] (H : SimpleGraph W) :
    HasRamseyRepetitionProperty.{u} k H ↔ H.Connected :=
  ⟨connected_of_hasRamseyRepetitionProperty hk, hasRamseyRepetitionProperty_of_connected⟩

end RamseyRepetition

/-! ### 3. Connected vs. Disconnected Induced Vertex-Ramsey Separation -/

section ConnectedXorSeparation

private lemma exists_fin_of_connected_and_not_connected {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₂] [Nonempty W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h₁ : H₁.Connected) (h₂ : ¬ H₂.Connected) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
        G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂)) := by
  obtain ⟨m, q, A, hm, hq, hnot_A₂, hqA₂⟩ :=
    exists_fin_disjointUnion_sep_of_not_connected hk h₂
  by_cases hA₁ : A.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁)
  · exact ⟨m, A, hm, fun hiff ↦ hnot_A₂ (hiff.mp hA₁)⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hnot_qA₁ :
        ¬ (disjointUnion (fun _ : Fin q ↦ A)).IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) :=
      fun hqA₁ ↦ hA₁ ((hasRamseyRepetitionProperty_of_connected.{0} h₁ q hq (Fin m) A).mp hqA₁)
    have : Nonempty (Σ _ : Fin q, Fin m) := ⟨⟨⟨0, hq⟩, ⟨0, hm⟩⟩⟩
    let n := Fintype.card (Σ _ : Fin q, Fin m)
    have hn : 0 < n := Fintype.card_pos
    let e := Fintype.equivFin (Σ _ : Fin q, Fin m)
    let G : SimpleGraph (Fin n) := (disjointUnion (fun _ : Fin q ↦ A)).comap e.symm
    let iso : G ≃g disjointUnion (fun _ : Fin q ↦ A) :=
      { toEquiv := e.symm
        map_rel_iff' := Iff.rfl }
    refine ⟨n, G, hn, fun hiff ↦ hnot_qA₁ ?_⟩
    exact iso.isInducedVertexRamsey_iff.mp (hiff.mpr (iso.isInducedVertexRamsey_iff.mpr hqA₂))

/-- If `1 ≤ k` and two finite nonempty simple graphs `H₁` and `H₂` differ in connectivity
(`¬ (H₁.Connected ↔ H₂.Connected)`), then there exists a finite nonempty simple graph
`G : SimpleGraph (Fin m)` separating their `k`-color induced vertex-Ramsey properties. -/
theorem exists_fin_inducedVertexRamsey_ne_of_connected_xor {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hconn : ¬ (H₁.Connected ↔ H₂.Connected)) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), 0 < m ∧
      ¬ (G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₁) ↔
        G.IsInducedVertexRamsey (fun _ : Fin k ↦ H₂)) := by
  by_cases h₁ : H₁.Connected
  · have h₂ : ¬ H₂.Connected := fun h₂ ↦ hconn ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
    exact exists_fin_of_connected_and_not_connected hk h₁ h₂
  · have h₂ : H₂.Connected := by
      by_contra h₂
      exact hconn ⟨fun h ↦ False.elim (h₁ h), fun h ↦ False.elim (h₂ h)⟩
    obtain ⟨m, G, hm, hsep⟩ := exists_fin_of_connected_and_not_connected hk h₂ h₁
    exact ⟨m, G, hm, fun hiff ↦ hsep hiff.symm⟩

/-- If `1 ≤ k` and two finite nonempty simple graphs `H₁` and `H₂` differ in connectivity, then
their `k`-color induced vertex-Ramsey classes (and finite `k`-color induced vertex-Ramsey classes)
in universe `u` are distinct. -/
theorem inducedVertexRamseyClass_ne_of_connected_xor {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Type*} [Finite W₁] [Nonempty W₁] [Finite W₂] [Nonempty W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hconn : ¬ (H₁.Connected ↔ H₂.Connected)) :
    inducedVertexRamseyClass.{u} k H₁ ≠ inducedVertexRamseyClass.{u} k H₂ ∧
      finiteInducedVertexRamseyClass.{u} k H₁ ≠ finiteInducedVertexRamseyClass.{u} k H₂ := by
  obtain ⟨m, G, hm, hsep⟩ := exists_fin_inducedVertexRamsey_ne_of_connected_xor hk hconn
  exact inducedVertexRamseyClass_ne_of_fin_witness hm G hsep

end ConnectedXorSeparation

end Papers.arxiv_2610_03704
