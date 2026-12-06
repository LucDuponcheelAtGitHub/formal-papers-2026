module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import PaperLib.Combinatorics.GraphMinor.Contraction

import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Edge-Contraction Operations $D_4$ and $D_5$ for $P_5^{\mathrm{ind}}$-Free Planar Graphs

Formalizes the degree-$4$ and degree-$5$ vertex-elimination operations $D_4$ and $D_5$ (`main.tex`,
lines 771–829) and Lemma `\ref{DkeepsP5ind-freeness}` (`main.tex:832-840`) under standard Lean
axioms:

* Operations $D_4$ and $D_5$: `operationDFour`, `operationDFive`, their contraction realizations
  `operationDFourIsoContractEdge` and `operationDFiveIsoContractEdge`, planarity preservation,
  and vertex/edge count formulas.
* Preservation of $P_5^{\mathrm{ind}}$-freeness (`\ref{DkeepsP5ind-freeness}`):
  `operationDFour_isInducedSubgraphFree_pathFive` and
  `operationDFive_isInducedSubgraphFree_pathFive` (handling both symmetric subcases `xz ∈ E(P)`
  and `xw ∈ E(P)` of $D_5$).

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 771–829 (Figure `\ref{D4D5}`): `operationDFour`, `operationDFive`,
  `operationDFourIsoContractEdge`, `operationDFiveIsoContractEdge`,
  `isTopologicallyPlanar_operationDFour`, `isTopologicallyPlanar_operationDFive`,
  `operation_natCard_verts`, `operationDFour_ncard_edgeSet`, `operationDFive_ncard_edgeSet`.
* Lines 832–840 (Lemma `\ref{DkeepsP5ind-freeness}`):
  `operationDFour_isInducedSubgraphFree_pathFive`,
  `operationDFive_isInducedSubgraphFree_pathFive`.
-/

public section

open Equiv SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

/-! ### 1. Operations $D_4$ and $D_5$, Contraction, Planarity, and Counts -/

section OperationsDFourDFive

variable {V : Type*}

/-- Operation $D_4$ at vertex `u` with added diagonal `s(x, z)`: deletes `u` (passing to
`{t : V // t ≠ u}`) and adds the edge between `x` and `z`. -/
@[expose] def operationDFour (G : SimpleGraph V) (u x z : V) :
    SimpleGraph {t : V // t ≠ u} where
  Adj a b := G.Adj a.1 b.1 ∨ (a ≠ b ∧ ((a.1 = x ∧ b.1 = z) ∨ (a.1 = z ∧ b.1 = x)))
  symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm)
    fun ⟨hne, hp⟩ ↦ Or.inr ⟨hne.symm, hp.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
      (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `operationDFour`. -/
theorem operationDFour_def (G : SimpleGraph V) (u x z : V) :
    operationDFour G u x z =
      SimpleGraph.mk
        (fun a b : {t : V // t ≠ u} ↦
          G.Adj a.1 b.1 ∨ (a ≠ b ∧ ((a.1 = x ∧ b.1 = z) ∨ (a.1 = z ∧ b.1 = x))))
        ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm)
          fun ⟨hne, hp⟩ ↦ Or.inr ⟨hne.symm, hp.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
            (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
        ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩ := rfl

/-- Adjacency characterization for `operationDFour`. -/
@[simp]
theorem operationDFour_adj {G : SimpleGraph V} {u x z : V} {a b : {t : V // t ≠ u}} :
    (operationDFour G u x z).Adj a b ↔
      G.Adj a.1 b.1 ∨ (a ≠ b ∧ ((a.1 = x ∧ b.1 = z) ∨ (a.1 = z ∧ b.1 = x))) := Iff.rfl

/-- Decidable adjacency instance for `operationDFour`. -/
instance instDecidableRelOperationDFourAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u x z : V) : DecidableRel (operationDFour G u x z).Adj :=
  fun a b ↦ inferInstanceAs
    (Decidable (G.Adj a.1 b.1 ∨ (a ≠ b ∧ ((a.1 = x ∧ b.1 = z) ∨ (a.1 = z ∧ b.1 = x)))))

/-- Operation $D_5$ at vertex `u` with added diagonals `s(x, z)` and `s(x, w)`: deletes `u`
(passing to `{t : V // t ≠ u}`) and adds edges from `x` to `z` and `w`. -/
@[expose] def operationDFive (G : SimpleGraph V) (u x z w : V) :
    SimpleGraph {t : V // t ≠ u} where
  Adj a b := G.Adj a.1 b.1 ∨
    (a ≠ b ∧ ((a.1 = x ∧ (b.1 = z ∨ b.1 = w)) ∨ (b.1 = x ∧ (a.1 = z ∨ a.1 = w))))
  symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm)
    fun ⟨hne, hp⟩ ↦ Or.inr ⟨hne.symm, hp.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `operationDFive`. -/
theorem operationDFive_def (G : SimpleGraph V) (u x z w : V) :
    operationDFive G u x z w =
      SimpleGraph.mk
        (fun a b : {t : V // t ≠ u} ↦
          G.Adj a.1 b.1 ∨
            (a ≠ b ∧ ((a.1 = x ∧ (b.1 = z ∨ b.1 = w)) ∨ (b.1 = x ∧ (a.1 = z ∨ a.1 = w)))))
        ⟨fun _ _ h ↦ h.elim (fun ha ↦ Or.inl ha.symm)
          fun ⟨hne, hp⟩ ↦ Or.inr ⟨hne.symm, hp.symm⟩⟩
        ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩ := rfl

/-- Adjacency characterization for `operationDFive`. -/
@[simp]
theorem operationDFive_adj {G : SimpleGraph V} {u x z w : V} {a b : {t : V // t ≠ u}} :
    (operationDFive G u x z w).Adj a b ↔
      G.Adj a.1 b.1 ∨
        (a ≠ b ∧ ((a.1 = x ∧ (b.1 = z ∨ b.1 = w)) ∨ (b.1 = x ∧ (a.1 = z ∨ a.1 = w)))) :=
  Iff.rfl

/-- Decidable adjacency instance for `operationDFive`. -/
instance instDecidableRelOperationDFiveAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u x z w : V) : DecidableRel (operationDFive G u x z w).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a.1 b.1 ∨
    (a ≠ b ∧ ((a.1 = x ∧ (b.1 = z ∨ b.1 = w)) ∨ (b.1 = x ∧ (a.1 = z ∨ a.1 = w))))))

private noncomputable def complSingletonEquivContract {u x : V} (hne : u ≠ x) :
    {t : V // t ≠ u} ≃ Quotient (edgeSetoid s(u, x)) := by
  refine Equiv.ofBijective (fun t ↦ contractProj s(u, x) t.1) ⟨?_, fun c ↦ ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    rcases contractProj_eq_iff.mp hab with h | hpair
    · exact h
    · rcases Sym2.eq_iff.mp hpair with ⟨hau, _⟩ | ⟨_, hbu⟩
      · exact (ha hau).elim
      · exact (hb hbu).elim
  · obtain ⟨t, rfl⟩ := Quotient.exists_rep c
    classical
    by_cases htu : t = u
    · subst htu
      exact ⟨⟨x, hne.symm⟩, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)⟩
    · exact ⟨⟨t, htu⟩, rfl⟩

private lemma contractProj_eq_of_ne_u {u x a p : V} (ha : a ≠ u)
    (hp : contractProj s(u, x) p = contractProj s(u, x) a) :
    p = a ∨ (a = x ∧ p = u) := by
  rcases contractProj_eq_iff.mp hp with rfl | hpair
  · exact Or.inl rfl
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (ha rfl).elim

/-- Realization of `operationDFour` as the edge contraction `G.contractEdge s(u, x)` when
`N_G(u) = {x, y, z, w}` with cycle edges `x - y` and `w - x`. -/
noncomputable def operationDFourIsoContractEdge {G : SimpleGraph V} {u x y z w : V}
    (hN : G.neighborSet u = {x, y, z, w}) (hxy : G.Adj x y) (hwx : G.Adj w x) :
    operationDFour G u x z ≃g G.contractEdge s(u, x) := by
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have huz : G.Adj u z := by rw [← mem_neighborSet, hN]; simp
  let e := complSingletonEquivContract hux.ne
  refine ⟨e, ?_⟩
  intro a b
  rw [operationDFour_adj, contractEdge_adj_iff]
  constructor
  · intro h
    obtain ⟨hcne, p, q, hpq, hp, hq⟩ := h
    have hne : a ≠ b := fun heq ↦ hcne (by rw [heq])
    change contractProj s(u, x) p = contractProj s(u, x) a.1 at hp
    change contractProj s(u, x) q = contractProj s(u, x) b.1 at hq
    rcases contractProj_eq_of_ne_u a.2 hp with hpa | ⟨hax, hpu⟩ <;>
      rcases contractProj_eq_of_ne_u b.2 hq with hqb | ⟨hbx, hqu⟩
    · rw [← hpa, ← hqb]; exact Or.inl hpq
    · rw [hpa, hqu] at hpq
      have hmem : a.1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr hpq.symm
      rw [hN] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hax | hay | haz | haw
      · exact (hne (Subtype.ext (hax.trans hbx.symm))).elim
      · exact Or.inl (by rw [hay, hbx]; exact hxy.symm)
      · exact Or.inr ⟨hne, Or.inr ⟨haz, hbx⟩⟩
      · exact Or.inl (by rw [haw, hbx]; exact hwx)
    · rw [hpu, hqb] at hpq
      have hmem : b.1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr hpq
      rw [hN] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hbx | hby | hbz | hbw
      · exact (hne (Subtype.ext (hax.trans hbx.symm))).elim
      · exact Or.inl (by rw [hax, hby]; exact hxy)
      · exact Or.inr ⟨hne, Or.inl ⟨hax, hbz⟩⟩
      · exact Or.inl (by rw [hax, hbw]; exact hwx.symm)
    · rw [hpu, hqu] at hpq
      exact (G.loopless.irrefl u hpq).elim
  · intro h
    rcases h with hab | ⟨hne, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩
    · exact ⟨e.injective.ne (Subtype.coe_ne_coe.mp hab.ne), a.1, b.1, hab, rfl, rfl⟩
    · exact ⟨e.injective.ne hne, u, b.1, hbz ▸ huz,
        contractProj_eq_iff.mpr (Or.inr (by rw [hax])), rfl⟩
    · exact ⟨e.injective.ne hne, a.1, u, (haz ▸ huz).symm,
        rfl, contractProj_eq_iff.mpr (Or.inr (by rw [hbx]))⟩

/-- Realization of `operationDFive` as the edge contraction `G.contractEdge s(u, x)` when
`N_G(u) = {x, y, z, w, v}` with cycle edges `x - y` and `v - x`. -/
noncomputable def operationDFiveIsoContractEdge {G : SimpleGraph V} {u x y z w v : V}
    (hN : G.neighborSet u = {x, y, z, w, v}) (hxy : G.Adj x y) (hvx : G.Adj v x) :
    operationDFive G u x z w ≃g G.contractEdge s(u, x) := by
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have huz : G.Adj u z := by rw [← mem_neighborSet, hN]; simp
  have huw : G.Adj u w := by rw [← mem_neighborSet, hN]; simp
  let e := complSingletonEquivContract hux.ne
  refine ⟨e, ?_⟩
  intro a b
  rw [operationDFive_adj, contractEdge_adj_iff]
  constructor
  · intro h
    obtain ⟨hcne, p, q, hpq, hp, hq⟩ := h
    have hne : a ≠ b := fun heq ↦ hcne (by rw [heq])
    change contractProj s(u, x) p = contractProj s(u, x) a.1 at hp
    change contractProj s(u, x) q = contractProj s(u, x) b.1 at hq
    rcases contractProj_eq_of_ne_u a.2 hp with hpa | ⟨hax, hpu⟩ <;>
      rcases contractProj_eq_of_ne_u b.2 hq with hqb | ⟨hbx, hqu⟩
    · rw [← hpa, ← hqb]; exact Or.inl hpq
    · rw [hpa, hqu] at hpq
      have hmem : a.1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr hpq.symm
      rw [hN] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hax | hay | haz | haw | hav
      · exact (hne (Subtype.ext (hax.trans hbx.symm))).elim
      · exact Or.inl (by rw [hay, hbx]; exact hxy.symm)
      · exact Or.inr ⟨hne, Or.inr ⟨hbx, Or.inl haz⟩⟩
      · exact Or.inr ⟨hne, Or.inr ⟨hbx, Or.inr haw⟩⟩
      · exact Or.inl (by rw [hav, hbx]; exact hvx)
    · rw [hpu, hqb] at hpq
      have hmem : b.1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr hpq
      rw [hN] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hbx | hby | hbz | hbw | hbv
      · exact (hne (Subtype.ext (hax.trans hbx.symm))).elim
      · exact Or.inl (by rw [hax, hby]; exact hxy)
      · exact Or.inr ⟨hne, Or.inl ⟨hax, Or.inl hbz⟩⟩
      · exact Or.inr ⟨hne, Or.inl ⟨hax, Or.inr hbw⟩⟩
      · exact Or.inl (by rw [hax, hbv]; exact hvx.symm)
    · rw [hpu, hqu] at hpq
      exact (G.loopless.irrefl u hpq).elim
  · intro h
    rcases h with hab | ⟨hne, ⟨hax, hbz | hbw⟩ | ⟨hbx, haz | haw⟩⟩
    · exact ⟨e.injective.ne (Subtype.coe_ne_coe.mp hab.ne), a.1, b.1, hab, rfl, rfl⟩
    · exact ⟨e.injective.ne hne, u, b.1, hbz ▸ huz,
        contractProj_eq_iff.mpr (Or.inr (by rw [hax])), rfl⟩
    · exact ⟨e.injective.ne hne, u, b.1, hbw ▸ huw,
        contractProj_eq_iff.mpr (Or.inr (by rw [hax])), rfl⟩
    · exact ⟨e.injective.ne hne, a.1, u, (haz ▸ huz).symm,
        rfl, contractProj_eq_iff.mpr (Or.inr (by rw [hbx]))⟩
    · exact ⟨e.injective.ne hne, a.1, u, (haw ▸ huw).symm,
        rfl, contractProj_eq_iff.mpr (Or.inr (by rw [hbx]))⟩

/-- Operation $D_4$ preserves topological planarity. -/
theorem isTopologicallyPlanar_operationDFour [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {u x y z w : V} (hN : G.neighborSet u = {x, y, z, w})
    (hxy : G.Adj x y) (hwx : G.Adj w x) :
    (operationDFour G u x z).IsTopologicallyPlanar := by
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have hW : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpl
  have hWc : (G.contractEdge s(u, x)).IsWagnerPlanar := hW.of_isMinor hux.isMinor_contractEdge
  have hplc : (G.contractEdge s(u, x)).IsTopologicallyPlanar :=
    (isTopologicallyPlanar_iff_isWagnerPlanar _).mpr hWc
  exact (operationDFourIsoContractEdge hN hxy hwx).isTopologicallyPlanar_iff.mpr hplc

/-- Operation $D_5$ preserves topological planarity. -/
theorem isTopologicallyPlanar_operationDFive [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {u x y z w v : V}
    (hN : G.neighborSet u = {x, y, z, w, v}) (hxy : G.Adj x y) (hvx : G.Adj v x) :
    (operationDFive G u x z w).IsTopologicallyPlanar := by
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have hW : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpl
  have hWc : (G.contractEdge s(u, x)).IsWagnerPlanar := hW.of_isMinor hux.isMinor_contractEdge
  have hplc : (G.contractEdge s(u, x)).IsTopologicallyPlanar :=
    (isTopologicallyPlanar_iff_isWagnerPlanar _).mpr hWc
  exact (operationDFiveIsoContractEdge hN hxy hvx).isTopologicallyPlanar_iff.mpr hplc

/-- Vertex count under deleting `u`: `Nat.card {t : V // t ≠ u} = Nat.card V - 1`. -/
theorem operation_natCard_verts [Finite V] (u : V) :
    Nat.card {t : V // t ≠ u} = Nat.card V - 1 := by
  change Nat.card (↥({u}ᶜ : Set V)) = Nat.card V - 1
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]

private lemma ncard_edgeSet_eq_of_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- Exact edge-count identity for `operationDFour`: adding one missing diagonal `s(x, z)` and
deleting a degree-$4$ vertex `u` removes `3` edges. -/
theorem operationDFour_ncard_edgeSet [Finite V] {G : SimpleGraph V} {u x y z w : V}
    (hN : G.neighborSet u = {x, y, z, w}) (hyw : y ≠ w) (hxy : G.Adj x y) (hwx : G.Adj w x)
    (hnxz : ¬ G.Adj x z) :
    (operationDFour G u x z).edgeSet.ncard + 3 = G.edgeSet.ncard := by
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have hinter : G.neighborSet u ∩ G.neighborSet x = {y, w} := by
    ext t
    simp only [Set.mem_inter_iff, mem_neighborSet, hN, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hxt⟩
      · exact (G.loopless.irrefl _ hxt).elim
      · exact Or.inl rfl
      · exact (hnxz hxt).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hxy⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hwx.symm⟩
  have hcard_inter : (G.neighborSet u ∩ G.neighborSet x).ncard = 2 := by
    rw [hinter, Set.ncard_pair hyw]
  have hcontract := hux.ncard_edgeSet_eq_ncard_contractEdge_add
  rw [hcard_inter, ← ncard_edgeSet_eq_of_iso (operationDFourIsoContractEdge hN hxy hwx)]
    at hcontract
  omega

/-- Exact edge-count identity for `operationDFive`: adding two missing diagonals `s(x, z)` and
`s(x, w)` and deleting a degree-$5$ vertex `u` removes `3` edges. -/
theorem operationDFive_ncard_edgeSet [Finite V] {G : SimpleGraph V} {u x y z w v : V}
    (hN : G.neighborSet u = {x, y, z, w, v}) (hyv : y ≠ v) (hxy : G.Adj x y) (hvx : G.Adj v x)
    (hnxz : ¬ G.Adj x z) (hnxw : ¬ G.Adj x w) :
    (operationDFive G u x z w).edgeSet.ncard + 3 = G.edgeSet.ncard := by
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have hinter : G.neighborSet u ∩ G.neighborSet x = {y, v} := by
    ext t
    simp only [Set.mem_inter_iff, mem_neighborSet, hN, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hxt⟩
      · exact (G.loopless.irrefl _ hxt).elim
      · exact Or.inl rfl
      · exact (hnxz hxt).elim
      · exact (hnxw hxt).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hxy⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hvx.symm⟩
  have hcard_inter : (G.neighborSet u ∩ G.neighborSet x).ncard = 2 := by
    rw [hinter, Set.ncard_pair hyv]
  have hcontract := hux.ncard_edgeSet_eq_ncard_contractEdge_add
  rw [hcard_inter, ← ncard_edgeSet_eq_of_iso (operationDFiveIsoContractEdge hN hxy hvx)]
    at hcontract
  omega

end OperationsDFourDFive

/-! ### 2. Lemma `\ref{DkeepsP5ind-freeness}`: $D_4$ and $D_5$ Preserve $P_5^{\mathrm{ind}}$-Free -/

section KeepsP5IndFree

variable {V : Type*}

private def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev
  map_rel_iff' := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    change (pathGraph n).Adj (Fin.rev i) (Fin.rev j) ↔ (pathGraph n).Adj i j
    simp only [pathGraph_adj, Fin.val_rev]
    omega

private def pathGraphFiveEmbedSix : pathGraph 5 ↪g pathGraph 6 where
  toFun := Fin.castLE (by omega)
  inj' := Fin.castLE_injective _
  map_rel_iff' := by
    intro i j
    change (pathGraph 6).Adj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ↔
      (pathGraph 5).Adj i j
    simp only [pathGraph_adj, Fin.val_castLE]

private def insertMap (i₀ : Fin 5) (k : Fin 6) : Option (Fin 5) :=
  if _ : k.val ≤ i₀.val then some ⟨k.val, by omega⟩
  else if _ : k.val = i₀.val + 1 then none
  else some ⟨k.val - 1, by omega⟩

private lemma insertMap_injective (i₀ : Fin 5) : Function.Injective (insertMap i₀) := by
  intro a b hab
  have hi := i₀.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [insertMap] at hab
  split_ifs at hab <;> apply Fin.ext <;> simp_all <;> omega

private lemma insertMap_none_iff {i₀ : Fin 5} (hi₀ : i₀.val < 4) {a b : Fin 6} {t : Fin 5}
    (ha : insertMap i₀ a = none) (hb : insertMap i₀ b = some t) :
    (pathGraph 6).Adj a b ↔ t.val = i₀.val ∨ t.val = i₀.val + 1 := by
  have hb_lt := b.isLt
  simp only [insertMap] at ha hb
  rw [pathGraph_adj]
  split_ifs at ha
  simp at ha
  split_ifs at hb <;> simp at hb <;> subst t <;> dsimp only <;> omega

private lemma insertMap_some_some_iff {i₀ : Fin 5} (hi₀ : i₀.val < 4) {a b : Fin 6}
    {s t : Fin 5} (ha : insertMap i₀ a = some s) (hb : insertMap i₀ b = some t) :
    (pathGraph 6).Adj a b ↔
      (pathGraph 5).Adj s t ∧
        ¬ ((s.val = i₀.val ∧ t.val = i₀.val + 1) ∨
           (t.val = i₀.val ∧ s.val = i₀.val + 1)) := by
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  simp only [insertMap] at ha hb
  rw [pathGraph_adj, pathGraph_adj]
  split_ifs at ha <;> split_ifs at hb <;> simp at ha hb <;> subst s <;> subst t <;>
    dsimp only <;> omega

private lemma pathGraph_five_not_adj_both {i₀ j₀ k : Fin 5} (hij : i₀.val + 1 = j₀.val)
    (h1 : (pathGraph 5).Adj k i₀) (h2 : (pathGraph 5).Adj k j₀) : False := by
  rw [pathGraph_adj] at h1 h2
  omega

private lemma pathGraph_five_adj_two_neighbors {i₀ j₀ k₀ t : Fin 5} (hne : j₀ ≠ k₀)
    (hij : (pathGraph 5).Adj i₀ j₀) (hik : (pathGraph 5).Adj i₀ k₀) :
    (pathGraph 5).Adj i₀ t ↔ t = j₀ ∨ t = k₀ := by
  have hi := i₀.isLt
  have hj := j₀.isLt
  have hk := k₀.isLt
  have ht_lt := t.isLt
  rw [pathGraph_adj] at hij hik ⊢
  have hne_val : j₀.val ≠ k₀.val := Fin.val_ne_of_ne hne
  constructor
  · intro ht
    rcases ht with h1 | h1 <;> rcases hij with h2 | h2 <;> rcases hik with h3 | h3
    all_goals first
      | (exfalso; omega)
      | (left; exact Fin.ext (by omega))
      | (right; exact Fin.ext (by omega))
  · rintro (rfl | rfl) <;> [exact hij; exact hik]

private lemma pathGraph_five_of_replace_edge_u {G : SimpleGraph V} {u x z : V}
    {G' : SimpleGraph {t : V // t ≠ u}} (hux : G.Adj u x) (huz : G.Adj u z) (hnxz : ¬ G.Adj x z)
    (f : pathGraph 5 ↪g G') {i₀ j₀ : Fin 5} (hij : i₀.val + 1 = j₀.val)
    (hi₀ : (f i₀).1 = x) (hj₀ : (f j₀).1 = z)
    (honly : ∀ k : Fin 5, G.Adj u (f k).1 → k = i₀ ∨ k = j₀)
    (hdiff : ∀ a b : Fin 5, ¬ ((a = i₀ ∧ b = j₀) ∨ (b = i₀ ∧ a = j₀)) →
      (G.Adj (f a).1 (f b).1 ↔ G'.Adj (f a) (f b))) :
    Nonempty (pathGraph 5 ↪g G) := by
  have hi₀_lt : i₀.val < 4 := by omega
  let gFun : Fin 6 → V := fun k ↦ match insertMap i₀ k with | none => u | some t => (f t).1
  have hg_inj : Function.Injective gFun := by
    intro a b hab
    cases ha : insertMap i₀ a <;> cases hb : insertMap i₀ b <;>
      dsimp only [gFun] at hab <;> rw [ha, hb] at hab
    · exact insertMap_injective i₀ (ha.trans hb.symm)
    · exact ((f _).2 hab.symm).elim
    · exact ((f _).2 hab).elim
    · exact insertMap_injective i₀
        (ha.trans ((congrArg some (f.injective (Subtype.ext hab))).trans hb.symm))
  have hg : pathGraph 6 ↪g G := by
    refine ⟨⟨gFun, hg_inj⟩, fun {a b} ↦ ?_⟩
    change G.Adj (gFun a) (gFun b) ↔ (pathGraph 6).Adj a b
    cases ha : insertMap i₀ a <;> cases hb : insertMap i₀ b <;>
      dsimp only [gFun] <;> rw [ha, hb] <;> dsimp only
    · exact iff_of_false (G.loopless.irrefl u)
        (fun h ↦ (pathGraph 6).loopless.irrefl a
          ((insertMap_injective i₀ (ha.trans hb.symm)) ▸ h))
    · rename_i t
      rw [insertMap_none_iff hi₀_lt ha hb]
      refine ⟨fun hut ↦ ?_, ?_⟩
      · rcases honly t hut with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hij.symm
      · rintro (ht | ht)
        · have : t = i₀ := Fin.ext ht
          subst this; rwa [hi₀]
        · have : t = j₀ := Fin.ext (ht.trans hij)
          subst this; rwa [hj₀]
    · rename_i s
      rw [(pathGraph 6).adj_comm, insertMap_none_iff hi₀_lt hb ha, G.adj_comm]
      refine ⟨fun hus ↦ ?_, ?_⟩
      · rcases honly s hus with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hij.symm
      · rintro (hs | hs)
        · have : s = i₀ := Fin.ext hs
          subst this; rwa [hi₀]
        · have : s = j₀ := Fin.ext (hs.trans hij)
          subst this; rwa [hj₀]
    · rename_i s t
      rw [insertMap_some_some_iff hi₀_lt ha hb, ← f.map_rel_iff]
      by_cases hpair : (s = i₀ ∧ t = j₀) ∨ (t = i₀ ∧ s = j₀)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hi₀, hj₀]
          refine ⟨fun h ↦ (hnxz h).elim, fun ⟨_, hnot⟩ ↦ ?_⟩
          exfalso; exact hnot (Or.inl ⟨rfl, hij.symm⟩)
        · rw [hi₀, hj₀]
          refine ⟨fun h ↦ (hnxz h.symm).elim, fun ⟨_, hnot⟩ ↦ ?_⟩
          exfalso; exact hnot (Or.inr ⟨rfl, hij.symm⟩)
      · rw [hdiff s t hpair]
        refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
        rintro (⟨hsi, htj⟩ | ⟨hti, hsj⟩)
        · exact hpair (Or.inl ⟨Fin.ext hsi, Fin.ext (htj.trans hij)⟩)
        · exact hpair (Or.inr ⟨Fin.ext hti, Fin.ext (hsj.trans hij)⟩)
  exact ⟨hg.comp pathGraphFiveEmbedSix⟩

/-- **Lemma `\ref{DkeepsP5ind-freeness}` ($D_4$ case, `main.tex:832-837`)**: if `G` is
$P_5^{\mathrm{ind}}$-free and `N_G(u) = {x, y, z, w}` forms a $4$-cycle `x - y - z - w - x`, then
`operationDFour G u x z` is $P_5^{\mathrm{ind}}$-free. -/
theorem operationDFour_isInducedSubgraphFree_pathFive {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {u x y z w : V}
    (hN : G.neighborSet u = {x, y, z, w}) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzw : G.Adj z w) (hwx : G.Adj w x) :
    (operationDFour G u x z).IsInducedSubgraphFree (pathGraph 5) := by
  intro ⟨f0⟩
  by_cases hGxz : G.Adj x z
  · refine hfree ⟨⟨⟨fun i ↦ (f0 i).1, Subtype.val_injective.comp f0.injective⟩, ?_⟩⟩
    intro a b
    have h := f0.map_rel_iff (a := a) (b := b)
    rw [operationDFour_adj] at h
    refine Iff.trans ⟨Or.inl, ?_⟩ h
    rintro (hab | ⟨_, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩)
    · exact hab
    · change G.Adj (f0 a).1 (f0 b).1; rw [hax, hbz]; exact hGxz
    · change G.Adj (f0 a).1 (f0 b).1; rw [haz, hbx]; exact hGxz.symm
  · by_cases hex : ∃ i₀ j₀ : Fin 5, i₀ ≠ j₀ ∧ (f0 i₀).1 = x ∧ (f0 j₀).1 = z
    · obtain ⟨i₀', j₀', hne', hi₀', hj₀'⟩ := hex
      have hadj0 : (pathGraph 5).Adj i₀' j₀' := by
        refine f0.map_rel_iff.mp ?_
        rw [operationDFour_adj]
        exact Or.inr ⟨f0.injective.ne hne', Or.inl ⟨hi₀', hj₀'⟩⟩
      rw [pathGraph_adj] at hadj0
      obtain ⟨f, i₀, j₀, hij, hi₀, hj₀⟩ :
          ∃ (f : pathGraph 5 ↪g operationDFour G u x z) (i₀ j₀ : Fin 5),
            i₀.val + 1 = j₀.val ∧ (f i₀).1 = x ∧ (f j₀).1 = z := by
        rcases hadj0 with h | h
        · exact ⟨f0, i₀', j₀', h, hi₀', hj₀'⟩
        · refine ⟨f0.comp (pathGraphRevIso 5).toEmbedding, Fin.rev i₀', Fin.rev j₀', ?_,
            by simpa [pathGraphRevIso] using hi₀', by simpa [pathGraphRevIso] using hj₀'⟩
          have hi_lt := i₀'.isLt
          have hj_lt := j₀'.isLt
          simp only [Fin.val_rev]
          omega
      have hnot_y : ∀ k : Fin 5, (f k).1 ≠ y := fun k hky ↦
        pathGraph_five_not_adj_both hij
          (f.map_rel_iff.mp (by
            rw [operationDFour_adj]; exact Or.inl (by rw [hky, hi₀]; exact hxy.symm)))
          (f.map_rel_iff.mp (by
            rw [operationDFour_adj]; exact Or.inl (by rw [hky, hj₀]; exact hyz)))
      have hnot_w : ∀ k : Fin 5, (f k).1 ≠ w := fun k hkw ↦
        pathGraph_five_not_adj_both hij
          (f.map_rel_iff.mp (by
            rw [operationDFour_adj]; exact Or.inl (by rw [hkw, hi₀]; exact hwx)))
          (f.map_rel_iff.mp (by
            rw [operationDFour_adj]; exact Or.inl (by rw [hkw, hj₀]; exact hzw.symm)))
      have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
      have huz : G.Adj u z := by rw [← mem_neighborSet, hN]; simp
      refine hfree (pathGraph_five_of_replace_edge_u hux huz hGxz f hij hi₀ hj₀ ?_ ?_)
      · intro k huk
        have hmem : (f k).1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr huk
        rw [hN] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with hkx | hky | hkz | hkw
        · exact Or.inl (f.injective (Subtype.ext (hkx.trans hi₀.symm)))
        · exact (hnot_y k hky).elim
        · exact Or.inr (f.injective (Subtype.ext (hkz.trans hj₀.symm)))
        · exact (hnot_w k hkw).elim
      · intro a b hnot
        rw [operationDFour_adj]
        refine ⟨Or.inl, ?_⟩
        rintro (hab | ⟨_, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩)
        · exact hab
        · exact (hnot (Or.inl ⟨f.injective (Subtype.ext (hax.trans hi₀.symm)),
            f.injective (Subtype.ext (hbz.trans hj₀.symm))⟩)).elim
        · exact (hnot (Or.inr ⟨f.injective (Subtype.ext (hbx.trans hi₀.symm)),
            f.injective (Subtype.ext (haz.trans hj₀.symm))⟩)).elim
    · push Not at hex
      refine hfree ⟨⟨⟨fun i ↦ (f0 i).1, Subtype.val_injective.comp f0.injective⟩, ?_⟩⟩
      intro a b
      have h := f0.map_rel_iff (a := a) (b := b)
      rw [operationDFour_adj] at h
      refine Iff.trans ⟨Or.inl, ?_⟩ h
      rintro (hab | ⟨hne, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩)
      · exact hab
      · exact (hex a b (fun heq ↦ hne (by rw [heq])) hax hbz).elim
      · exact (hex b a (fun heq ↦ hne (by rw [heq])) hbx haz).elim

private lemma operationDFive_subcase {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {u x y z w v : V}
    (hN : G.neighborSet u = {x, y, z, w, v}) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzw : G.Adj z w) (hvx : G.Adj v x) (hnxz : ¬ G.Adj x z)
    (f0 : pathGraph 5 ↪g operationDFive G u x z w) {i₀' j₀' : Fin 5}
    (hne' : i₀' ≠ j₀') (hi₀' : (f0 i₀').1 = x) (hj₀' : (f0 j₀').1 = z) : False := by
  have hadj0 : (pathGraph 5).Adj i₀' j₀' := by
    refine f0.map_rel_iff.mp ?_
    rw [operationDFive_adj]
    exact Or.inr ⟨f0.injective.ne hne', Or.inl ⟨hi₀', Or.inl hj₀'⟩⟩
  rw [pathGraph_adj] at hadj0
  obtain ⟨f, i₀, j₀, hij, hi₀, hj₀⟩ :
      ∃ (f : pathGraph 5 ↪g operationDFive G u x z w) (i₀ j₀ : Fin 5),
        i₀.val + 1 = j₀.val ∧ (f i₀).1 = x ∧ (f j₀).1 = z := by
    rcases hadj0 with h | h
    · exact ⟨f0, i₀', j₀', h, hi₀', hj₀'⟩
    · refine ⟨f0.comp (pathGraphRevIso 5).toEmbedding, Fin.rev i₀', Fin.rev j₀', ?_,
        by simpa [pathGraphRevIso] using hi₀', by simpa [pathGraphRevIso] using hj₀'⟩
      have hi_lt := i₀'.isLt
      have hj_lt := j₀'.isLt
      simp only [Fin.val_rev]
      omega
  have hnot_y : ∀ k : Fin 5, (f k).1 ≠ y := fun k hky ↦
    pathGraph_five_not_adj_both hij
      (f.map_rel_iff.mp (by
        rw [operationDFive_adj]; exact Or.inl (by rw [hky, hi₀]; exact hxy.symm)))
      (f.map_rel_iff.mp (by
        rw [operationDFive_adj]; exact Or.inl (by rw [hky, hj₀]; exact hyz)))
  have hnot_w : ∀ k : Fin 5, (f k).1 ≠ w := fun k hkw ↦
    have hwx_ne : w ≠ x := fun h ↦ hnxz (by rw [← h]; exact hzw.symm)
    have hki : k ≠ i₀ := fun h ↦ hwx_ne (by rw [← hkw, h, hi₀])
    pathGraph_five_not_adj_both hij
      (f.map_rel_iff.mp (by
        rw [operationDFive_adj]
        exact Or.inr ⟨f.injective.ne hki, Or.inr ⟨hi₀, Or.inr hkw⟩⟩))
      (f.map_rel_iff.mp (by
        rw [operationDFive_adj]; exact Or.inl (by rw [hkw, hj₀]; exact hzw.symm)))
  have hux : G.Adj u x := by rw [← mem_neighborSet, hN]; simp
  have huz : G.Adj u z := by rw [← mem_neighborSet, hN]; simp
  have huv : G.Adj u v := by rw [← mem_neighborSet, hN]; simp
  by_cases hv : ∃ k₀ : Fin 5, (f k₀).1 = v
  · obtain ⟨k₀, hk₀⟩ := hv
    have hkj : k₀ ≠ j₀ := fun h ↦ by
      have hvz : v = z := hk₀.symm.trans ((congrArg (fun t ↦ (f t).1) h).trans hj₀)
      exact hnxz (by rw [← hvz]; exact hvx.symm)
    have ha_ik : (pathGraph 5).Adj i₀ k₀ := f.map_rel_iff.mp (by
      rw [operationDFive_adj]; exact Or.inl (by rw [hi₀, hk₀]; exact hvx.symm))
    have ha_ij : (pathGraph 5).Adj i₀ j₀ := by rw [pathGraph_adj]; exact Or.inl hij
    let gFun : Fin 5 → V := fun t ↦ if t = i₀ then u else (f t).1
    have hg_inj : Function.Injective gFun := by
      intro a b hab
      dsimp only [gFun] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · exact ((f b).2 hab.symm).elim
      · exact ((f a).2 hab).elim
      · exact f.injective (Subtype.ext hab)
    refine hfree ⟨⟨⟨gFun, hg_inj⟩, fun {a b} ↦ ?_⟩⟩
    change G.Adj (gFun a) (gFun b) ↔ (pathGraph 5).Adj a b
    dsimp only [gFun]
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · subst ha; subst hb; simp
    · subst ha
      simp only [↓reduceIte, hb]
      rw [pathGraph_five_adj_two_neighbors hkj.symm ha_ij ha_ik]
      constructor
      · intro hut
        have hmem : (f b).1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr hut
        rw [hN] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with hbx | hby | hbz | hbw | hbv
        · exact (hb (f.injective (Subtype.ext (hbx.trans hi₀.symm)))).elim
        · exact (hnot_y b hby).elim
        · exact Or.inl (f.injective (Subtype.ext (hbz.trans hj₀.symm)))
        · exact (hnot_w b hbw).elim
        · exact Or.inr (f.injective (Subtype.ext (hbv.trans hk₀.symm)))
      · rintro (rfl | rfl)
        · rwa [hj₀]
        · rwa [hk₀]
    · subst hb
      simp only [ha, ↓reduceIte]
      rw [(pathGraph 5).adj_comm, pathGraph_five_adj_two_neighbors hkj.symm ha_ij ha_ik,
        G.adj_comm]
      constructor
      · intro hut
        have hmem : (f a).1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr hut
        rw [hN] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with hax | hay | haz | haw | hav
        · exact (ha (f.injective (Subtype.ext (hax.trans hi₀.symm)))).elim
        · exact (hnot_y a hay).elim
        · exact Or.inl (f.injective (Subtype.ext (haz.trans hj₀.symm)))
        · exact (hnot_w a haw).elim
        · exact Or.inr (f.injective (Subtype.ext (hav.trans hk₀.symm)))
      · rintro (rfl | rfl)
        · rwa [hj₀]
        · rwa [hk₀]
    · simp only [ha, hb, ↓reduceIte, ← f.map_rel_iff, operationDFive_adj]
      have hfax : (f a).1 ≠ x := fun h ↦ ha (f.injective (Subtype.ext (h.trans hi₀.symm)))
      have hfbx : (f b).1 ≠ x := fun h ↦ hb (f.injective (Subtype.ext (h.trans hi₀.symm)))
      refine ⟨Or.inl, ?_⟩
      rintro (hab | ⟨_, ⟨hax, _⟩ | ⟨hbx, _⟩⟩)
      · exact hab
      · exact (hfax hax).elim
      · exact (hfbx hbx).elim
  · push Not at hv
    refine hfree (pathGraph_five_of_replace_edge_u hux huz hnxz f hij hi₀ hj₀ ?_ ?_)
    · intro k huk
      have hmem : (f k).1 ∈ G.neighborSet u := (mem_neighborSet _ _ _).mpr huk
      rw [hN] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hkx | hky | hkz | hkw | hkv
      · exact Or.inl (f.injective (Subtype.ext (hkx.trans hi₀.symm)))
      · exact (hnot_y k hky).elim
      · exact Or.inr (f.injective (Subtype.ext (hkz.trans hj₀.symm)))
      · exact (hnot_w k hkw).elim
      · exact (hv k hkv).elim
    · intro a b hnot
      rw [operationDFive_adj]
      refine ⟨Or.inl, ?_⟩
      rintro (hab | ⟨_, ⟨hax, hbz | hbw⟩ | ⟨hbx, haz | haw⟩⟩)
      · exact hab
      · exact (hnot (Or.inl ⟨f.injective (Subtype.ext (hax.trans hi₀.symm)),
          f.injective (Subtype.ext (hbz.trans hj₀.symm))⟩)).elim
      · exact (hnot_w b hbw).elim
      · exact (hnot (Or.inr ⟨f.injective (Subtype.ext (hbx.trans hi₀.symm)),
          f.injective (Subtype.ext (haz.trans hj₀.symm))⟩)).elim
      · exact (hnot_w a haw).elim

private lemma operationDFive_swap_eq (G : SimpleGraph V) (u x z w : V) :
    operationDFive G u x z w = operationDFive G u x w z := by
  ext a b
  simp only [operationDFive_adj, or_comm]

/-- **Lemma `\ref{DkeepsP5ind-freeness}` ($D_5$ case, `main.tex:832-840`)**: if `G` is
$P_5^{\mathrm{ind}}$-free and `N_G(u) = {x, y, z, w, v}` forms a $5$-cycle `x - y - z - w - v - x`,
then `operationDFive G u x z w` is $P_5^{\mathrm{ind}}$-free. Explicitly handles both symmetric
subcases (`xz ∈ E(P)` and `xw ∈ E(P)`). -/
theorem operationDFive_isInducedSubgraphFree_pathFive {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {u x y z w v : V}
    (hN : G.neighborSet u = {x, y, z, w, v}) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzw : G.Adj z w) (hwv : G.Adj w v) (hvx : G.Adj v x) :
    (operationDFive G u x z w).IsInducedSubgraphFree (pathGraph 5) := by
  intro ⟨f0⟩
  by_cases h1 : ¬ G.Adj x z ∧ ∃ i₀ j₀ : Fin 5, i₀ ≠ j₀ ∧ (f0 i₀).1 = x ∧ (f0 j₀).1 = z
  · exact operationDFive_subcase hfree hN hxy hyz hzw hvx h1.1 f0
      h1.2.choose_spec.choose_spec.1 h1.2.choose_spec.choose_spec.2.1
      h1.2.choose_spec.choose_spec.2.2
  · by_cases h2 : ¬ G.Adj x w ∧ ∃ i₀ j₀ : Fin 5, i₀ ≠ j₀ ∧ (f0 i₀).1 = x ∧ (f0 j₀).1 = w
    · have hN' : G.neighborSet u = {x, v, w, z, y} := by
        rw [hN]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have heq := operationDFive_swap_eq G u x z w
      let f0' : pathGraph 5 ↪g operationDFive G u x w z :=
        ⟨f0.toEmbedding, fun {a b} ↦ by simpa [heq] using f0.map_rel_iff (a := a) (b := b)⟩
      exact operationDFive_subcase hfree hN' hvx.symm hwv.symm hzw.symm hxy.symm h2.1 f0'
        h2.2.choose_spec.choose_spec.1 h2.2.choose_spec.choose_spec.2.1
        h2.2.choose_spec.choose_spec.2.2
    · push Not at h1 h2
      refine hfree ⟨⟨⟨fun i ↦ (f0 i).1, Subtype.val_injective.comp f0.injective⟩, ?_⟩⟩
      intro a b
      have h := f0.map_rel_iff (a := a) (b := b)
      rw [operationDFive_adj] at h
      refine Iff.trans ⟨Or.inl, ?_⟩ h
      rintro (hab | ⟨hne, ⟨hax, hbz | hbw⟩ | ⟨hbx, haz | haw⟩⟩)
      · exact hab
      · by_cases hxz : G.Adj x z
        · change G.Adj (f0 a).1 (f0 b).1; rw [hax, hbz]; exact hxz
        · exact (h1 hxz a b (fun heq ↦ hne (by rw [heq])) hax hbz).elim
      · by_cases hxw : G.Adj x w
        · change G.Adj (f0 a).1 (f0 b).1; rw [hax, hbw]; exact hxw
        · exact (h2 hxw a b (fun heq ↦ hne (by rw [heq])) hax hbw).elim
      · by_cases hxz : G.Adj x z
        · change G.Adj (f0 a).1 (f0 b).1; rw [hbx, haz]; exact hxz.symm
        · exact (h1 hxz b a (fun heq ↦ hne (by rw [heq])) hbx haz).elim
      · by_cases hxw : G.Adj x w
        · change G.Adj (f0 a).1 (f0 b).1; rw [hbx, haw]; exact hxw.symm
        · exact (h2 hxw b a (fun heq ↦ hne (by rw [heq])) hbx haw).elim

end KeepsP5IndFree

end Papers.arxiv_2604_25829
