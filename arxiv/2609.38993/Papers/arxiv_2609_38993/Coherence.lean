module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Farhat, Mehrak Shirkhani,
   "Pair-Defensive Silver Colourings of Hypercubes", arXiv:2609.38993,
   https://arxiv.org/abs/2609.38993. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Sensitivity.BoxProduct
public import Papers.arxiv_2609_38993.LocalDefect
public import Papers.arxiv_2609_38993.OddPartition

import Mathlib.Data.Set.Card

/-!
# Singleton Matching, Attacked Link Matchings, and Edge Coherence

Formalizes the global defect bijection, attacked link matchings, enlarged coordinate perfect
matchings, edge coherence, and coordinate-flip invariance from Section 5
(lines 1523–1658) of *Pair-Defensive Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_38993.defenderLinkGraph`,
  `Papers.arxiv_2609_38993.defenderDefectCoord`,
  `Papers.arxiv_2609_38993.defectMap`,
  `Papers.arxiv_2609_38993.defectEquiv`,
  `Papers.arxiv_2609_38993.defectMatchingSubgraph`,
  `Papers.arxiv_2609_38993.isPerfectMatching_defectMatchingSubgraph`: defender colour-block
  link graph, defect coordinate `δ(b)`, defect bijection `ψ : D ≃ I`, and the resulting spanning
  perfect matching of `Q_{2q-3}`.
- `Papers.arxiv_2609_38993.attackedDefectCoord`,
  `Papers.arxiv_2609_38993.attackedLinkGraph`,
  `Papers.arxiv_2609_38993.isNearPerfectMatching_attackedLinkGraph`,
  `Papers.arxiv_2609_38993.isPerfectMatching_attackedLinkGraph_induce`: attacked defect
  coordinate `δ(x) = δ(ψ⁻¹(x))`, attacked link graph `Λ_x`, and its spanning perfect matching on
  `[d] \ {δ(x)}`.
- `Papers.arxiv_2609_38993.vertexDefectCoord`,
  `Papers.arxiv_2609_38993.vertexLinkGraph`,
  `Papers.arxiv_2609_38993.enlargedMatchingGraph`,
  `Papers.arxiv_2609_38993.isPerfectMatching_enlargedMatchingGraph`,
  `Papers.arxiv_2609_38993.enlargedMate`,
  `Papers.arxiv_2609_38993.enlargedMate_flipCoord_self`,
  `Papers.arxiv_2609_38993.enlargedMatchingGraph_adj_flipCoord_left`,
  `Papers.arxiv_2609_38993.enlargedMatchingGraph_adj_flipCoord_right`: enlarged coordinate
  matching `Π_v^+` on `Option (Fin (2 * q - 3))`, mate involution `π_v`, edge coherence
  `π_{v + e_j}(j) = π_v(j)`, and translation invariance of `{v | P ∈ Π_v^+}` along `e_j` and `e_ℓ`.

## Source correspondence

- Proposition 5.2(a): `defenderLinkGraph`, `defenderDefectCoord`, `defectMap`,
  `defectMap_eq_singletonDefenderEquiv_symm`, `defectMap_bijective`, `defectEquiv`,
  `defectMatchingSubgraph`, `defectMatchingSubgraph_eq_singletonDefenderSubgraph`,
  `isPerfectMatching_defectMatchingSubgraph`.
- Proposition 5.2(b): `attackedDefectCoord`, `coe_defectEquiv_symm`,
  `openProfileCount_flipCoord_attackedDefectCoord`, `attackedLinkGraph`,
  `not_attackedLinkGraph_adj_attackedDefectCoord`, `existsUnique_attackedLinkGraph_adj_of_ne`,
  `isNearPerfectMatching_attackedLinkGraph`, `isPerfectMatching_attackedLinkGraph_induce`.
- Proposition 5.2(c) and Eq. (4): `vertexDefectCoord`, `vertexLinkGraph`,
  `enlargedMatchingGraph`, `isPerfectMatching_enlargedMatchingGraph`, `enlargedMate`,
  `enlargedMate_flipCoord_self`.
- Edge-translation invariance remark (lines 1645–1658):
  `enlargedMatchingGraph_adj_flipCoord_left`, `enlargedMatchingGraph_adj_flipCoord_right`,
  `preimage_flipCoord_enlargedMatchingGraph_adj_left`,
  `preimage_flipCoord_enlargedMatchingGraph_adj_right`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section DefenderDefectAndSingletonMatching

variable {α : Type*}

private lemma flipCoord_eq_flipCoord_iff {d : ℕ} {j ℓ : Fin d} (v : Fin d → Bool) :
    flipCoord j v = flipCoord ℓ v ↔ j = ℓ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hjℓ
  have hval : flipCoord j v j = flipCoord ℓ v j := congrFun h j
  rw [flipCoord_apply_self, @flipCoord_apply_ne d ℓ j hjℓ] at hval
  exact Bool.not_ne_self (v j) hval

/-- Link graph `L_b` of an odd-parity defender `b : oddParity d` within its own colour block
`defenderBlock c (c b.1)`. -/
def defenderLinkGraph {d : ℕ} (c : (Fin d → Bool) → α) (b : oddParity d) : SimpleGraph (Fin d) :=
  linkGraph (defenderBlock c (c b.1)) b

theorem defenderLinkGraph_def {d : ℕ} (c : (Fin d → Bool) → α) (b : oddParity d) :
    defenderLinkGraph c b = linkGraph (defenderBlock c (c b.1)) b := by rfl

@[simp, grind =]
theorem defenderLinkGraph_adj {d : ℕ} (c : (Fin d → Bool) → α) (b : oddParity d) (j ℓ : Fin d) :
    (defenderLinkGraph c b).Adj j ℓ ↔ j ≠ ℓ ∧ c (flipPairOdd j ℓ b).1 = c b.1 := by
  rw [defenderLinkGraph_def, linkGraph_adj, mem_defenderBlock]

/-- Every defender link graph `defenderLinkGraph c b` is locally finite. -/
noncomputable instance instLocallyFiniteDefenderLinkGraph {d : ℕ} (c : (Fin d → Bool) → α)
    (b : oddParity d) : (defenderLinkGraph c b).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- In an extremal pair-defensive `q`-colouring of `Q_{2q-3}`, every defender link graph `L_b`
is a near-perfect matching of `Fin (2 * q - 3)`. -/
theorem isNearPerfectMatching_defenderLinkGraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    IsNearPerfectMatching (defenderLinkGraph c b) := by
  rw [defenderLinkGraph_def]
  have hb : b ∈ defenderBlock c (c b.1) := mem_defenderBlock.mpr rfl
  have hpart := isOddExtremalPartition_defenderBlock hq hα hc
  exact isNearPerfectMatching_linkGraph hq (hpart.cliqueFree ⟨b, hb⟩)
    (hpart.isRegularOfDegree ⟨b, hb⟩) ⟨b, hb⟩

/-- Unique uncovered defect coordinate `δ(b) ∈ Fin (2 * q - 3)` of a defender `b` in its colour
block `defenderBlock c (c b.1)`. -/
noncomputable def defenderDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) : Fin (2 * q - 3) :=
  defectCoord hq
    ((isOddExtremalPartition_defenderBlock hq hα hc).cliqueFree ⟨b, mem_defenderBlock.mpr rfl⟩)
    ((isOddExtremalPartition_defenderBlock hq hα hc).isRegularOfDegree
      ⟨b, mem_defenderBlock.mpr rfl⟩)
    ⟨b, mem_defenderBlock.mpr rfl⟩

theorem defenderDefectCoord_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    defenderDefectCoord hq hα hc b =
      defectCoord hq
        ((isOddExtremalPartition_defenderBlock hq hα hc).cliqueFree
          ⟨b, mem_defenderBlock.mpr rfl⟩)
        ((isOddExtremalPartition_defenderBlock hq hα hc).isRegularOfDegree
          ⟨b, mem_defenderBlock.mpr rfl⟩)
        ⟨b, mem_defenderBlock.mpr rfl⟩ := by rfl

/-- The defect coordinate `δ(b)` is isolated in `defenderLinkGraph c b`. -/
theorem not_defenderLinkGraph_adj_defenderDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    ¬ (defenderLinkGraph c b).Adj (defenderDefectCoord hq hα hc b) j := by
  rw [defenderLinkGraph_def, defenderDefectCoord_def]
  exact not_linkGraph_adj_defectCoord hq _ _ ⟨b, mem_defenderBlock.mpr rfl⟩ j

theorem not_defenderLinkGraph_adj_defenderDefectCoord_right {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    ¬ (defenderLinkGraph c b).Adj j (defenderDefectCoord hq hα hc b) :=
  fun hadj ↦ not_defenderLinkGraph_adj_defenderDefectCoord hq hα hc b j hadj.symm

/-- A coordinate `j` equals `defenderDefectCoord hq hα hc b` if and only if `j` has no neighbours
in `defenderLinkGraph c b`. -/
theorem eq_defenderDefectCoord_iff_forall_not_adj {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    j = defenderDefectCoord hq hα hc b ↔
      ∀ ℓ : Fin (2 * q - 3), ¬ (defenderLinkGraph c b).Adj j ℓ := by
  rw [defenderDefectCoord_def]
  simp_rw [defenderLinkGraph_def]
  exact eq_defectCoord_iff_forall_not_adj hq _ _ ⟨b, mem_defenderBlock.mpr rfl⟩ j

/-- Every coordinate `j ≠ defenderDefectCoord hq hα hc b` has a unique partner in
`defenderLinkGraph c b`. -/
theorem existsUnique_defenderLinkGraph_adj_of_ne {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {b : oddParity (2 * q - 3)} {j : Fin (2 * q - 3)}
    (hj : j ≠ defenderDefectCoord hq hα hc b) :
    ∃! ℓ : Fin (2 * q - 3), (defenderLinkGraph c b).Adj j ℓ := by
  simp_rw [defenderLinkGraph_def]
  rw [defenderDefectCoord_def hq hα hc] at hj
  exact existsUnique_linkGraph_adj_of_ne_defectCoord hq _ _ hj

/-- Removing `defenderDefectCoord hq hα hc b` yields a spanning perfect matching in
`defenderLinkGraph c b`. -/
theorem isPerfectMatching_defenderLinkGraph_induce {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    (⊤ : ((defenderLinkGraph c b).induce
      {j : Fin (2 * q - 3) | j ≠ defenderDefectCoord hq hα hc b}).Subgraph).IsPerfectMatching := by
  rw [defenderLinkGraph_def, defenderDefectCoord_def]
  exact isPerfectMatching_induce_ne_defectCoord hq _ _ ⟨b, mem_defenderBlock.mpr rfl⟩

/-- The attacked neighbour `flipCoord j b` has `1` defender of colour `c b` if and only if
`j = defenderDefectCoord hq hα hc b`. -/
theorem openProfileCount_flipCoord_eq_one_iff_eq_defenderDefectCoord {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    openProfileCount c (flipCoord j b.1) (c b.1) = 1 ↔
      j = defenderDefectCoord hq hα hc b := by
  rw [openProfileCount_apply, openBlockCount_def, defenderDefectCoord_def]
  exact ncard_adj_flipCoord_eq_one_iff_eq_defectCoord hq _ _ ⟨b, mem_defenderBlock.mpr rfl⟩ j

/-- The defect map `ψ : D → I` sending each defender `b` across its defect edge to
`b + e_{δ(b)}`. -/
noncomputable def defectMap {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) : evenParity (2 * q - 3) :=
  ⟨flipCoord (defenderDefectCoord hq hα hc b) b.1,
    (even_hammingDist_flipCoord_iff (defenderDefectCoord hq hα hc b) b.1).mpr b.2⟩

theorem defectMap_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    defectMap hq hα hc b =
      ⟨flipCoord (defenderDefectCoord hq hα hc b) b.1,
        (even_hammingDist_flipCoord_iff (defenderDefectCoord hq hα hc b) b.1).mpr b.2⟩ := by rfl

@[simp, grind =]
theorem coe_defectMap {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    (defectMap hq hα hc b : Fin (2 * q - 3) → Bool) =
      flipCoord (defenderDefectCoord hq hα hc b) b.1 := by rfl

theorem adj_defectMap {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    (hypercubeGraph (2 * q - 3)).Adj b.1 (defectMap hq hα hc b).1 := by
  rw [coe_defectMap hq hα hc]
  exact adj_flipCoord b.1 _

/-- The defect map `ψ` coincides with the inverse of `singletonDefenderEquiv`. -/
theorem defectMap_eq_singletonDefenderEquiv_symm {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    defectMap hq hα hc b = (singletonDefenderEquiv hq hα hc).symm b := by
  rw [eq_comm, Equiv.symm_apply_eq, eq_comm,
    singletonDefenderEquiv_apply_eq_iff_openProfileCount]
  refine ⟨(adj_defectMap hq hα hc b).symm, ?_⟩
  rw [coe_defectMap, openProfileCount_flipCoord_eq_one_iff_eq_defenderDefectCoord]

/-- The defect map `ψ : D → I` is a bijection between `oddParity (2q - 3)` and
`evenParity (2q - 3)`. -/
theorem defectMap_bijective {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    Bijective (defectMap hq hα hc) := by
  have heq : defectMap hq hα hc = (singletonDefenderEquiv hq hα hc).symm :=
    funext (defectMap_eq_singletonDefenderEquiv_symm hq hα hc)
  rw [heq]
  exact (singletonDefenderEquiv hq hα hc).symm.bijective

/-- Equivalence `ψ : oddParity (2q - 3) ≃ evenParity (2q - 3)` bundling `defectMap` with inverse
`singletonDefenderEquiv`. -/
noncomputable def defectEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    oddParity (2 * q - 3) ≃ evenParity (2 * q - 3) where
  toFun := defectMap hq hα hc
  invFun := singletonDefenderEquiv hq hα hc
  left_inv b := by
    rw [defectMap_eq_singletonDefenderEquiv_symm]
    exact (singletonDefenderEquiv hq hα hc).apply_symm_apply b
  right_inv x := by
    rw [defectMap_eq_singletonDefenderEquiv_symm]
    exact (singletonDefenderEquiv hq hα hc).symm_apply_apply x

theorem defectEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (defectEquiv hq hα hc).toFun = defectMap hq hα hc := by rfl

@[simp, grind =]
theorem defectEquiv_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    defectEquiv hq hα hc b = defectMap hq hα hc b := by rfl

@[simp, grind =]
theorem defectEquiv_symm_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    (defectEquiv hq hα hc).symm x = singletonDefenderEquiv hq hα hc x := by rfl

/-- Spanning subgraph of `Q_{2q-3}` formed by the defect edges `{b, ψ(b)}` for
`b : oddParity (2 * q - 3)`. -/
noncomputable def defectMatchingSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (hypercubeGraph (2 * q - 3)).Subgraph where
  verts := Set.univ
  Adj v w :=
    ∃ b : oddParity (2 * q - 3),
      (v = b.1 ∧ w = (defectMap hq hα hc b).1) ∨
      (v = (defectMap hq hα hc b).1 ∧ w = b.1)
  adj_sub := by
    rintro v w ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adj_defectMap hq hα hc b
    · exact (adj_defectMap hq hα hc b).symm
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ ⟨b, h⟩ ↦ ⟨b, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩

@[simp, grind =]
theorem verts_defectMatchingSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (defectMatchingSubgraph hq hα hc).verts = Set.univ := by rfl

@[simp, grind =]
theorem defectMatchingSubgraph_adj_iff {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v w : Fin (2 * q - 3) → Bool) :
    (defectMatchingSubgraph hq hα hc).Adj v w ↔
      ∃ b : oddParity (2 * q - 3),
        (v = b.1 ∧ w = (defectMap hq hα hc b).1) ∨
        (v = (defectMap hq hα hc b).1 ∧ w = b.1) := by rfl

/-- The defect-edge subgraph `defectMatchingSubgraph` coincides with
`singletonDefenderSubgraph`. -/
theorem defectMatchingSubgraph_eq_singletonDefenderSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    defectMatchingSubgraph hq hα hc = singletonDefenderSubgraph hq hα hc := by
  ext v w
  · simp
  · rw [defectMatchingSubgraph_adj_iff, singletonDefenderSubgraph_adj_iff]
    constructor
    · rintro ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · right
        refine ⟨b.2, (defectMap hq hα hc b).2, ?_⟩
        change singletonDefenderEquiv hq hα hc (defectMap hq hα hc b) = b
        rw [defectMap_eq_singletonDefenderEquiv_symm, Equiv.apply_symm_apply]
      · left
        refine ⟨(defectMap hq hα hc b).2, b.2, ?_⟩
        change singletonDefenderEquiv hq hα hc (defectMap hq hα hc b) = b
        rw [defectMap_eq_singletonDefenderEquiv_symm, Equiv.apply_symm_apply]
    · rintro (⟨hv, hw, heq⟩ | ⟨hv, hw, heq⟩)
      · refine ⟨⟨w, hw⟩, Or.inr ⟨?_, rfl⟩⟩
        rw [defectMap_eq_singletonDefenderEquiv_symm, ← heq, Equiv.symm_apply_apply]
      · refine ⟨⟨v, hv⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [defectMap_eq_singletonDefenderEquiv_symm, ← heq, Equiv.symm_apply_apply]

/-- The defect edges `{b, ψ(b)}` (`b ∈ D`) form a spanning perfect matching of `Q_{2q-3}` between
`oddParity (2q - 3)` and `evenParity (2q - 3)`. -/
theorem isPerfectMatching_defectMatchingSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (defectMatchingSubgraph hq hα hc).IsPerfectMatching := by
  rw [defectMatchingSubgraph_eq_singletonDefenderSubgraph]
  exact isPerfectMatching_singletonDefenderSubgraph hq hα hc

end DefenderDefectAndSingletonMatching

section AttackedLinkGraph

variable {α : Type*}

/-- Defect coordinate `δ(x) = δ(ψ⁻¹(x))` of an attacked vertex `x : evenParity (2 * q - 3)`. -/
noncomputable def attackedDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) : Fin (2 * q - 3) :=
  defenderDefectCoord hq hα hc ((defectEquiv hq hα hc).symm x)

theorem attackedDefectCoord_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    attackedDefectCoord hq hα hc x =
      defenderDefectCoord hq hα hc ((defectEquiv hq hα hc).symm x) := by rfl

@[simp]
theorem attackedDefectCoord_defectMap {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) :
    attackedDefectCoord hq hα hc (defectMap hq hα hc b) = defenderDefectCoord hq hα hc b := by
  rw [attackedDefectCoord_def hq hα hc, ← defectEquiv_apply hq hα hc, Equiv.symm_apply_apply]

/-- The singleton defender `ψ⁻¹(x)` of `x ∈ I` is obtained by flipping coordinate `δ(x)`. -/
theorem coe_defectEquiv_symm {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    ((defectEquiv hq hα hc).symm x).1 = flipCoord (attackedDefectCoord hq hα hc x) x.1 := by
  have hx : defectMap hq hα hc ((defectEquiv hq hα hc).symm x) = x := by
    rw [← defectEquiv_apply, Equiv.apply_symm_apply]
  have hx_val : flipCoord (attackedDefectCoord hq hα hc x) ((defectEquiv hq hα hc).symm x).1 =
      x.1 := by
    rw [attackedDefectCoord_def, ← coe_defectMap, hx]
  calc ((defectEquiv hq hα hc).symm x).1
      = flipCoord (attackedDefectCoord hq hα hc x)
          (flipCoord (attackedDefectCoord hq hα hc x) ((defectEquiv hq hα hc).symm x).1) :=
        (flipCoord_self _ _).symm
    _ = flipCoord (attackedDefectCoord hq hα hc x) x.1 := by rw [hx_val]

theorem coe_singletonDefenderEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    (singletonDefenderEquiv hq hα hc x).1 = flipCoord (attackedDefectCoord hq hα hc x) x.1 := by
  rw [← defectEquiv_symm_apply hq hα hc, coe_defectEquiv_symm hq hα hc]

/-- At an attacked vertex `x ∈ I`, the neighbour `flipCoord j x` is the unique defender of its
colour at `x` if and only if `j = attackedDefectCoord hq hα hc x`. -/
theorem openProfileCount_flipCoord_attackedDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    openProfileCount c x.1 (c (flipCoord j x.1)) = 1 ↔
      j = attackedDefectCoord hq hα hc x := by
  let u : oddParity (2 * q - 3) := ⟨flipCoord j x.1, (odd_hammingDist_flipCoord_iff j x.1).mpr x.2⟩
  have hadj : (hypercubeGraph (2 * q - 3)).Adj x.1 u.1 := adj_flipCoord x.1 j
  have hiff := singletonDefenderEquiv_apply_eq_iff_openProfileCount hq hα hc x u
  have hop : openProfileCount c x.1 (c (flipCoord j x.1)) = 1 ↔
      singletonDefenderEquiv hq hα hc x = u :=
    ⟨fun h1 ↦ hiff.mpr ⟨hadj, h1⟩, fun heq ↦ (hiff.mp heq).2⟩
  rw [hop, Subtype.ext_iff, coe_singletonDefenderEquiv]
  change flipCoord (attackedDefectCoord hq hα hc x) x.1 = flipCoord j x.1 ↔
    j = attackedDefectCoord hq hα hc x
  rw [flipCoord_eq_flipCoord_iff, eq_comm]

/-- Every non-defect neighbour `flipCoord j x` (`j ≠ attackedDefectCoord hq hα hc x`) shares its
colour with a second neighbour of `x` (`openProfileCount = 2`). -/
theorem openProfileCount_flipCoord_eq_two_of_ne_attackedDefectCoord {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : evenParity (2 * q - 3)} {j : Fin (2 * q - 3)}
    (hj : j ≠ attackedDefectCoord hq hα hc x) :
    openProfileCount c x.1 (c (flipCoord j x.1)) = 2 := by
  let u : oddParity (2 * q - 3) := ⟨flipCoord j x.1, (odd_hammingDist_flipCoord_iff j x.1).mpr x.2⟩
  have hge1 : 1 ≤ openProfileCount c x.1 (c (flipCoord j x.1)) := by
    rw [openProfileCount_apply]
    exact one_le_openBlockCount_of_mem_of_adj (u := u) (mem_defenderBlock.mpr rfl)
      (adj_flipCoord x.1 j)
  have hle2 := openProfileCount_le_two_odd_critical hq hα hc x.2 (c (flipCoord j x.1))
  have hne1 : openProfileCount c x.1 (c (flipCoord j x.1)) ≠ 1 :=
    fun h1 ↦ hj ((openProfileCount_flipCoord_attackedDefectCoord hq hα hc x j).mp h1)
  omega

/-- Attacked link graph `Λ_x` on `Fin d` at `x : evenParity d`, joining distinct coordinates
`j ≠ ℓ` whose flipped neighbours `flipCoord j x` and `flipCoord ℓ x` have the same colour. -/
def attackedLinkGraph {d : ℕ} (c : (Fin d → Bool) → α) (x : evenParity d) :
    SimpleGraph (Fin d) where
  Adj j ℓ := j ≠ ℓ ∧ c (flipCoord j x.1) = c (flipCoord ℓ x.1)
  symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

theorem attackedLinkGraph_def {d : ℕ} (c : (Fin d → Bool) → α) (x : evenParity d) :
    attackedLinkGraph c x =
      { Adj := fun j ℓ ↦ j ≠ ℓ ∧ c (flipCoord j x.1) = c (flipCoord ℓ x.1)
        symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ } := by rfl

@[simp, grind =]
theorem attackedLinkGraph_adj {d : ℕ} (c : (Fin d → Bool) → α) (x : evenParity d) (j ℓ : Fin d) :
    (attackedLinkGraph c x).Adj j ℓ ↔ j ≠ ℓ ∧ c (flipCoord j x.1) = c (flipCoord ℓ x.1) := by rfl

/-- Every attacked link graph `attackedLinkGraph c x` is locally finite. -/
noncomputable instance instLocallyFiniteAttackedLinkGraph {d : ℕ} (c : (Fin d → Bool) → α)
    (x : evenParity d) : (attackedLinkGraph c x).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

private lemma one_add_ncard_attackedLinkGraph_adj {d : ℕ} (c : (Fin d → Bool) → α)
    (x : evenParity d) (j : Fin d) :
    1 + {ℓ : Fin d | (attackedLinkGraph c x).Adj j ℓ}.ncard =
      openProfileCount c x.1 (c (flipCoord j x.1)) := by
  let f : Fin d → oddParity d := fun k ↦
    ⟨flipCoord k x.1, (odd_hammingDist_flipCoord_iff k x.1).mpr x.2⟩
  have hinj : Injective f := fun a b hab ↦
    (flipCoord_eq_flipCoord_iff x.1).mp (congrArg Subtype.val hab)
  have himg : f '' insert j {ℓ : Fin d | (attackedLinkGraph c x).Adj j ℓ} =
      {u : oddParity d |
        u ∈ defenderBlock c (c (flipCoord j x.1)) ∧ (hypercubeGraph d).Adj x.1 u.1} := by
    ext u
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_ofPred, attackedLinkGraph_adj,
      mem_defenderBlock]
    constructor
    · rintro ⟨k, rfl | ⟨hjk, hck⟩, rfl⟩
      · exact ⟨rfl, adj_flipCoord x.1 k⟩
      · exact ⟨hck.symm, adj_flipCoord x.1 k⟩
    · rintro ⟨hcu, hadj⟩
      obtain ⟨k, hk⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
      have hfu : f k = u := Subtype.ext hk.symm
      by_cases hjk : k = j
      · exact ⟨k, Or.inl hjk, hfu⟩
      · refine ⟨k, Or.inr ⟨Ne.symm hjk, ?_⟩, hfu⟩
        rw [← hcu]
        exact congrArg c hk
  have hnotMem : j ∉ {ℓ : Fin d | (attackedLinkGraph c x).Adj j ℓ} :=
    fun h ↦ (attackedLinkGraph c x).loopless.irrefl j h
  rw [openProfileCount_apply, openBlockCount_def, ← himg,
    Set.ncard_image_of_injective _ hinj,
    Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), add_comm]

/-- The attacked defect coordinate `δ(x)` is isolated in `attackedLinkGraph c x`. -/
theorem not_attackedLinkGraph_adj_attackedDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    ¬ (attackedLinkGraph c x).Adj (attackedDefectCoord hq hα hc x) j := by
  have hcnt := one_add_ncard_attackedLinkGraph_adj c x (attackedDefectCoord hq hα hc x)
  rw [(openProfileCount_flipCoord_attackedDefectCoord hq hα hc x _).mpr rfl] at hcnt
  have h0 : {ℓ : Fin (2 * q - 3) |
      (attackedLinkGraph c x).Adj (attackedDefectCoord hq hα hc x) ℓ}.ncard = 0 := by omega
  have hempty := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
  exact fun hadj ↦ Set.notMem_empty j (hempty ▸ hadj)

theorem not_attackedLinkGraph_adj_attackedDefectCoord_right {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    ¬ (attackedLinkGraph c x).Adj j (attackedDefectCoord hq hα hc x) :=
  fun hadj ↦ not_attackedLinkGraph_adj_attackedDefectCoord hq hα hc x j hadj.symm

/-- Every coordinate `j ≠ attackedDefectCoord hq hα hc x` has a unique partner in
`attackedLinkGraph c x`. -/
theorem existsUnique_attackedLinkGraph_adj_of_ne {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : evenParity (2 * q - 3)} {j : Fin (2 * q - 3)}
    (hj : j ≠ attackedDefectCoord hq hα hc x) :
    ∃! ℓ : Fin (2 * q - 3), (attackedLinkGraph c x).Adj j ℓ := by
  have hcnt := one_add_ncard_attackedLinkGraph_adj c x j
  rw [openProfileCount_flipCoord_eq_two_of_ne_attackedDefectCoord hq hα hc hj] at hcnt
  have h1 : {ℓ : Fin (2 * q - 3) | (attackedLinkGraph c x).Adj j ℓ}.ncard = 1 := by omega
  obtain ⟨ℓ, hℓ⟩ := Set.ncard_eq_one.mp h1
  exact ⟨ℓ, show ℓ ∈ {m | (attackedLinkGraph c x).Adj j m} from hℓ ▸ Set.mem_singleton ℓ,
    fun m hm ↦ Set.mem_singleton_iff.mp (hℓ ▸ hm)⟩

/-- For every attacked vertex `x ∈ I`, `attackedLinkGraph c x` (`Λ_x`) is a near-perfect matching
of `Fin (2 * q - 3)` with isolated coordinate `attackedDefectCoord hq hα hc x`. -/
theorem isNearPerfectMatching_attackedLinkGraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    IsNearPerfectMatching (attackedLinkGraph c x) := by
  rw [isNearPerfectMatching_iff]
  refine ⟨fun j ℓ m hjℓ hjm ↦ ?_, attackedDefectCoord hq hα hc x,
    not_attackedLinkGraph_adj_attackedDefectCoord hq hα hc x, fun j hj_iso ↦ ?_⟩
  · have hj : j ≠ attackedDefectCoord hq hα hc x :=
      fun heq ↦ not_attackedLinkGraph_adj_attackedDefectCoord hq hα hc x ℓ (heq ▸ hjℓ)
    obtain ⟨_, _, huniq⟩ := existsUnique_attackedLinkGraph_adj_of_ne hq hα hc hj
    exact (huniq ℓ hjℓ).trans (huniq m hjm).symm
  · by_contra hj
    obtain ⟨ℓ, hjℓ, _⟩ := existsUnique_attackedLinkGraph_adj_of_ne hq hα hc hj
    exact hj_iso ℓ hjℓ

/-- Removing `attackedDefectCoord hq hα hc x` from `Fin (2 * q - 3)` yields a spanning perfect
matching in `attackedLinkGraph c x` (`Λ_x`). -/
theorem isPerfectMatching_attackedLinkGraph_induce {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    (⊤ : ((attackedLinkGraph c x).induce
      {j : Fin (2 * q - 3) | j ≠ attackedDefectCoord hq hα hc x}).Subgraph).IsPerfectMatching := by
  obtain ⟨δ, ⟨hδ_iso, hpm⟩, _⟩ :=
    (isNearPerfectMatching_iff_existsUnique_isPerfectMatching _).mp
      (isNearPerfectMatching_attackedLinkGraph hq hα hc x)
  have hδ_eq : δ = attackedDefectCoord hq hα hc x := by
    by_contra hne
    obtain ⟨ℓ, hδℓ, _⟩ := existsUnique_attackedLinkGraph_adj_of_ne hq hα hc hne
    exact hδ_iso ℓ hδℓ
  exact hδ_eq ▸ hpm

end AttackedLinkGraph

section EnlargedMatchingAndCoherence

variable {α : Type*}

/-- Unified defect coordinate `δ(v) ∈ Fin (2 * q - 3)` at any vertex `v` of `Q_{2q-3}`, equal to
`attackedDefectCoord` on `evenParity` and `defenderDefectCoord` on `oddParity`. -/
noncomputable def vertexDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) : Fin (2 * q - 3) :=
  if hv : v ∈ evenParity (2 * q - 3) then
    attackedDefectCoord hq hα hc ⟨v, hv⟩
  else
    defenderDefectCoord hq hα hc ⟨v, by simpa [oddParity_eq_compl_evenParity] using hv⟩

theorem vertexDefectCoord_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    vertexDefectCoord hq hα hc v =
      if hv : v ∈ evenParity (2 * q - 3) then
        attackedDefectCoord hq hα hc ⟨v, hv⟩
      else
        defenderDefectCoord hq hα hc
          ⟨v, by simpa [oddParity_eq_compl_evenParity] using hv⟩ := by rfl

@[simp, grind =]
theorem vertexDefectCoord_of_mem_evenParity {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {v : Fin (2 * q - 3) → Bool} (hv : v ∈ evenParity (2 * q - 3)) :
    vertexDefectCoord hq hα hc v = attackedDefectCoord hq hα hc ⟨v, hv⟩ := by
  rw [vertexDefectCoord_def hq hα hc]
  simp only [hv, ↓reduceDIte]

@[simp, grind =]
theorem vertexDefectCoord_of_mem_oddParity {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {v : Fin (2 * q - 3) → Bool} (hv : v ∈ oddParity (2 * q - 3)) :
    vertexDefectCoord hq hα hc v = defenderDefectCoord hq hα hc ⟨v, hv⟩ := by
  have hne : v ∉ evenParity (2 * q - 3) :=
    Set.disjoint_left.mp (disjoint_evenParity_oddParity _).symm hv
  rw [vertexDefectCoord_def hq hα hc]
  simp only [hne, ↓reduceDIte]

/-- Unified coordinate link graph at `v : Fin d → Bool`, equal to `attackedLinkGraph` (`Λ_v`) on
`evenParity d` and `defenderLinkGraph` (`L_v`) on `oddParity d`. -/
def vertexLinkGraph {d : ℕ} (c : (Fin d → Bool) → α) (v : Fin d → Bool) : SimpleGraph (Fin d) :=
  if hv : v ∈ evenParity d then
    attackedLinkGraph c ⟨v, hv⟩
  else
    defenderLinkGraph c ⟨v, by simpa [oddParity_eq_compl_evenParity] using hv⟩

theorem vertexLinkGraph_def {d : ℕ} (c : (Fin d → Bool) → α) (v : Fin d → Bool) :
    vertexLinkGraph c v =
      if hv : v ∈ evenParity d then
        attackedLinkGraph c ⟨v, hv⟩
      else
        defenderLinkGraph c ⟨v, by simpa [oddParity_eq_compl_evenParity] using hv⟩ := by rfl

@[simp, grind =]
theorem vertexLinkGraph_of_mem_evenParity {d : ℕ} (c : (Fin d → Bool) → α)
    {v : Fin d → Bool} (hv : v ∈ evenParity d) :
    vertexLinkGraph c v = attackedLinkGraph c ⟨v, hv⟩ := by
  rw [vertexLinkGraph_def]
  simp only [hv, ↓reduceDIte]

@[simp, grind =]
theorem vertexLinkGraph_of_mem_oddParity {d : ℕ} (c : (Fin d → Bool) → α)
    {v : Fin d → Bool} (hv : v ∈ oddParity d) :
    vertexLinkGraph c v = defenderLinkGraph c ⟨v, hv⟩ := by
  have hne : v ∉ evenParity d :=
    Set.disjoint_left.mp (disjoint_evenParity_oddParity d).symm hv
  rw [vertexLinkGraph_def]
  simp only [hne, ↓reduceDIte]

private lemma not_vertexLinkGraph_adj_vertexDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j : Fin (2 * q - 3)) :
    ¬ (vertexLinkGraph c v).Adj (vertexDefectCoord hq hα hc v) j := by
  rcases Set.mem_union _ _ _ |>.mp (evenParity_union_oddParity (2 * q - 3) ▸ Set.mem_univ v)
    with hv | hv
  · rw [vertexLinkGraph_of_mem_evenParity c hv, vertexDefectCoord_of_mem_evenParity hq hα hc hv]
    exact not_attackedLinkGraph_adj_attackedDefectCoord hq hα hc ⟨v, hv⟩ j
  · rw [vertexLinkGraph_of_mem_oddParity c hv, vertexDefectCoord_of_mem_oddParity hq hα hc hv]
    exact not_defenderLinkGraph_adj_defenderDefectCoord hq hα hc ⟨v, hv⟩ j

private lemma existsUnique_vertexLinkGraph_adj_of_ne {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) {j : Fin (2 * q - 3)}
    (hj : j ≠ vertexDefectCoord hq hα hc v) :
    ∃! ℓ : Fin (2 * q - 3), (vertexLinkGraph c v).Adj j ℓ := by
  rcases Set.mem_union _ _ _ |>.mp (evenParity_union_oddParity (2 * q - 3) ▸ Set.mem_univ v)
    with hv | hv
  · rw [vertexDefectCoord_of_mem_evenParity hq hα hc hv] at hj
    rw [vertexLinkGraph_of_mem_evenParity c hv]
    exact existsUnique_attackedLinkGraph_adj_of_ne hq hα hc hj
  · rw [vertexDefectCoord_of_mem_oddParity hq hα hc hv] at hj
    rw [vertexLinkGraph_of_mem_oddParity c hv]
    exact existsUnique_defenderLinkGraph_adj_of_ne hq hα hc hj

/-- Enlarged coordinate matching graph `Π_v^+` on `Option (Fin (2 * q - 3))` (`none` represents
the auxiliary coordinate `*`, joined to `some (δ(v))`). -/
noncomputable def enlargedMatchingGraph {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) : SimpleGraph (Option (Fin (2 * q - 3))) where
  Adj p r :=
    match p, r with
    | some j, some ℓ => (vertexLinkGraph c v).Adj j ℓ
    | some j, none => j = vertexDefectCoord hq hα hc v
    | none, some j => j = vertexDefectCoord hq hα hc v
    | none, none => False
  symm := ⟨by
    rintro (_ | j) (_ | ℓ) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | j) h
    · exact h
    · exact (vertexLinkGraph c v).loopless.irrefl j h⟩

theorem enlargedMatchingGraph_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (p r : Option (Fin (2 * q - 3))) :
    (enlargedMatchingGraph hq hα hc v).Adj p r =
      match p, r with
      | some j, some ℓ => (vertexLinkGraph c v).Adj j ℓ
      | some j, none => j = vertexDefectCoord hq hα hc v
      | none, some j => j = vertexDefectCoord hq hα hc v
      | none, none => False := by rfl

@[simp, grind =]
theorem enlargedMatchingGraph_adj_some_some {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j ℓ : Fin (2 * q - 3)) :
    (enlargedMatchingGraph hq hα hc v).Adj (some j) (some ℓ) ↔ (vertexLinkGraph c v).Adj j ℓ := by
  rw [enlargedMatchingGraph_def hq hα hc]

@[simp, grind =]
theorem enlargedMatchingGraph_adj_some_none {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j : Fin (2 * q - 3)) :
    (enlargedMatchingGraph hq hα hc v).Adj (some j) none ↔ j = vertexDefectCoord hq hα hc v := by
  rw [enlargedMatchingGraph_def hq hα hc]

@[simp, grind =]
theorem enlargedMatchingGraph_adj_none_some {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j : Fin (2 * q - 3)) :
    (enlargedMatchingGraph hq hα hc v).Adj none (some j) ↔ j = vertexDefectCoord hq hα hc v := by
  rw [enlargedMatchingGraph_def hq hα hc]

theorem enlargedMatchingGraph_adj_none_none {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    ¬ (enlargedMatchingGraph hq hα hc v).Adj none none := by
  rw [enlargedMatchingGraph_def hq hα hc]
  exact id

/-- For every vertex `v` of `Q_{2q-3}`, `enlargedMatchingGraph hq hα hc v` (`Π_v^+`) is a perfect
matching of `Option (Fin (2 * q - 3))`. -/
theorem isPerfectMatching_enlargedMatchingGraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    (⊤ : (enlargedMatchingGraph hq hα hc v).Subgraph).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  rintro (_ | j)
  · refine ⟨some (vertexDefectCoord hq hα hc v), by simp, ?_⟩
    rintro (_ | j) h
    · exact (enlargedMatchingGraph_adj_none_none hq hα hc v (by simp at h)).elim
    · exact congrArg Option.some (by simpa using h)
  · by_cases hj : j = vertexDefectCoord hq hα hc v
    · refine ⟨none, by simp [hj], ?_⟩
      rintro (_ | ℓ) h
      · rfl
      · exact (not_vertexLinkGraph_adj_vertexDefectCoord hq hα hc v ℓ
          (hj ▸ by simpa using h)).elim
    · obtain ⟨ℓ, hjℓ, huniq⟩ := existsUnique_vertexLinkGraph_adj_of_ne hq hα hc v hj
      refine ⟨some ℓ, by simp [hjℓ], ?_⟩
      rintro (_ | m) h
      · exact (hj (by simpa using h)).elim
      · exact congrArg Option.some (huniq m (by simpa using h))

/-- Mate involution `π_v` of the enlarged coordinate perfect matching `Π_v^+` at vertex `v`. -/
noncomputable def enlargedMate {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    Option (Fin (2 * q - 3)) → Option (Fin (2 * q - 3)) :=
  (isPerfectMatching_enlargedMatchingGraph hq hα hc v).mate

theorem enlargedMate_def {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    enlargedMate hq hα hc v =
      (isPerfectMatching_enlargedMatchingGraph hq hα hc v).mate := by rfl

theorem enlargedMatchingGraph_adj_enlargedMate {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (p : Option (Fin (2 * q - 3))) :
    (enlargedMatchingGraph hq hα hc v).Adj p (enlargedMate hq hα hc v p) :=
  (isPerfectMatching_enlargedMatchingGraph hq hα hc v).adj_mate p

theorem enlargedMate_involutive {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    Involutive (enlargedMate hq hα hc v) :=
  (isPerfectMatching_enlargedMatchingGraph hq hα hc v).mate_involutive

@[simp]
theorem enlargedMate_enlargedMate {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (p : Option (Fin (2 * q - 3))) :
    enlargedMate hq hα hc v (enlargedMate hq hα hc v p) = p :=
  enlargedMate_involutive hq hα hc v p

theorem enlargedMate_eq_iff_adj {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (p r : Option (Fin (2 * q - 3))) :
    enlargedMate hq hα hc v p = r ↔ (enlargedMatchingGraph hq hα hc v).Adj p r := by
  refine ⟨fun h ↦ h ▸ enlargedMatchingGraph_adj_enlargedMate hq hα hc v p, fun hadj ↦ ?_⟩
  exact ((Subgraph.isPerfectMatching_iff.mp
    (isPerfectMatching_enlargedMatchingGraph hq hα hc v) p).choose_spec.2 r
      (Subgraph.top_adj.mpr hadj)).symm

@[simp, grind =]
theorem enlargedMate_none {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    enlargedMate hq hα hc v none = some (vertexDefectCoord hq hα hc v) := by
  rw [enlargedMate_eq_iff_adj hq hα hc, enlargedMatchingGraph_adj_none_some hq hα hc]

@[simp, grind =]
theorem enlargedMate_some_vertexDefectCoord {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) :
    enlargedMate hq hα hc v (some (vertexDefectCoord hq hα hc v)) = none := by
  rw [enlargedMate_eq_iff_adj hq hα hc, enlargedMatchingGraph_adj_some_none hq hα hc]

/-- Link-edge agreement across a cube edge from `b ∈ D` to `x = b + e_j ∈ I`: `j` is paired with
`ℓ` in `L_b` if and only if `j` is paired with `ℓ` in `Λ_{b + e_j}`. -/
theorem defenderLinkGraph_adj_iff_attackedLinkGraph_adj {d : ℕ} (c : (Fin d → Bool) → α)
    (b : oddParity d) (j ℓ : Fin d) :
    (defenderLinkGraph c b).Adj j ℓ ↔
      (attackedLinkGraph c
        ⟨flipCoord j b.1, (even_hammingDist_flipCoord_iff j b.1).mpr b.2⟩).Adj j ℓ := by
  rw [defenderLinkGraph_adj, attackedLinkGraph_adj]
  change (j ≠ ℓ ∧ c (flipPairOdd j ℓ b).1 = c b.1) ↔
    (j ≠ ℓ ∧ c (flipCoord j (flipCoord j b.1)) = c (flipCoord ℓ (flipCoord j b.1)))
  rw [flipCoord_self, ← coe_flipPairOdd]
  exact ⟨fun ⟨hne, heq⟩ ↦ ⟨hne, heq.symm⟩, fun ⟨hne, heq⟩ ↦ ⟨hne, heq.symm⟩⟩

private lemma enlargedMate_flipCoord_of_mem_oddParity {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (b : oddParity (2 * q - 3)) (j : Fin (2 * q - 3)) :
    enlargedMate hq hα hc (flipCoord j b.1) (some j) = enlargedMate hq hα hc b.1 (some j) := by
  let x : evenParity (2 * q - 3) :=
    ⟨flipCoord j b.1, (even_hammingDist_flipCoord_iff j b.1).mpr b.2⟩
  by_cases hj : j = defenderDefectCoord hq hα hc b
  · have hx_eq : x = defectMap hq hα hc b := Subtype.ext (by simp [x, hj])
    have hδx : vertexDefectCoord hq hα hc x.1 = j := by
      rw [vertexDefectCoord_of_mem_evenParity hq hα hc x.2, hx_eq, attackedDefectCoord_defectMap,
        hj]
    have hδb : vertexDefectCoord hq hα hc b.1 = j := by
      rw [vertexDefectCoord_of_mem_oddParity hq hα hc b.2, hj]
    change enlargedMate hq hα hc x.1 (some j) = enlargedMate hq hα hc b.1 (some j)
    rw [← hδx, enlargedMate_some_vertexDefectCoord, hδx, ← hδb,
      enlargedMate_some_vertexDefectCoord]
  · obtain ⟨ℓ, hjℓ_b, _⟩ := existsUnique_defenderLinkGraph_adj_of_ne hq hα hc hj
    have hjℓ_x : (attackedLinkGraph c x).Adj j ℓ :=
      (defenderLinkGraph_adj_iff_attackedLinkGraph_adj c b j ℓ).mp hjℓ_b
    have hmate_b : enlargedMate hq hα hc b.1 (some j) = some ℓ := by
      rw [enlargedMate_eq_iff_adj, enlargedMatchingGraph_adj_some_some,
        vertexLinkGraph_of_mem_oddParity c b.2]
      exact hjℓ_b
    have hmate_x : enlargedMate hq hα hc x.1 (some j) = some ℓ := by
      rw [enlargedMate_eq_iff_adj, enlargedMatchingGraph_adj_some_some,
        vertexLinkGraph_of_mem_evenParity c x.2]
      exact hjℓ_x
    exact hmate_x.trans hmate_b.symm

/-- Edge coherence of the enlarged coordinate matchings: the two endpoints `v` and `flipCoord j v`
of any cube edge in direction `j` assign the same partner to `j`, i.e., `π_{v + e_j}(j) = π_v(j)`.
-/
theorem enlargedMate_flipCoord_self {q : ℕ} (hq : 2 ≤ q) [Fintype α] (hα : Fintype.card α = q)
    {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j : Fin (2 * q - 3)) :
    enlargedMate hq hα hc (flipCoord j v) (some j) = enlargedMate hq hα hc v (some j) := by
  rcases Set.mem_union _ _ _ |>.mp (evenParity_union_oddParity (2 * q - 3) ▸ Set.mem_univ v)
    with hv | hv
  · let b : oddParity (2 * q - 3) :=
      ⟨flipCoord j v, (odd_hammingDist_flipCoord_iff j v).mpr hv⟩
    have hodd := enlargedMate_flipCoord_of_mem_oddParity hq hα hc b j
    change enlargedMate hq hα hc (flipCoord j (flipCoord j v)) (some j) =
      enlargedMate hq hα hc (flipCoord j v) (some j) at hodd
    rw [flipCoord_self] at hodd
    exact hodd.symm
  · exact enlargedMate_flipCoord_of_mem_oddParity hq hα hc ⟨v, hv⟩ j

/-- Translation invariance in direction `j`: for any `p : Option (Fin (2 * q - 3))`, the pair
`{some j, p}` belongs to `Π_{v + e_j}^+` if and only if it belongs to `Π_v^+`. -/
theorem enlargedMatchingGraph_adj_flipCoord_left {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j : Fin (2 * q - 3)) (p : Option (Fin (2 * q - 3))) :
    (enlargedMatchingGraph hq hα hc (flipCoord j v)).Adj (some j) p ↔
      (enlargedMatchingGraph hq hα hc v).Adj (some j) p := by
  rw [← enlargedMate_eq_iff_adj hq hα hc, enlargedMate_flipCoord_self hq hα hc,
    enlargedMate_eq_iff_adj hq hα hc]

/-- Translation invariance in direction `ℓ`: for any `j ℓ : Fin (2 * q - 3)`, the pair
`{some j, some ℓ}` belongs to `Π_{v + e_ℓ}^+` if and only if it belongs to `Π_v^+`. -/
theorem enlargedMatchingGraph_adj_flipCoord_right {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v : Fin (2 * q - 3) → Bool) (j ℓ : Fin (2 * q - 3)) :
    (enlargedMatchingGraph hq hα hc (flipCoord ℓ v)).Adj (some j) (some ℓ) ↔
      (enlargedMatchingGraph hq hα hc v).Adj (some j) (some ℓ) := by
  rw [adj_comm, enlargedMatchingGraph_adj_flipCoord_left hq hα hc, adj_comm]

/-- Set-level translation invariance of `{v | {some j, p} ∈ Π_v^+}` under `flipCoord j`. -/
theorem preimage_flipCoord_enlargedMatchingGraph_adj_left {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (j : Fin (2 * q - 3)) (p : Option (Fin (2 * q - 3))) :
    flipCoord j ⁻¹' {v | (enlargedMatchingGraph hq hα hc v).Adj (some j) p} =
      {v | (enlargedMatchingGraph hq hα hc v).Adj (some j) p} := by
  ext v
  exact enlargedMatchingGraph_adj_flipCoord_left hq hα hc v j p

/-- Set-level translation invariance of `{v | {some j, some ℓ} ∈ Π_v^+}` under `flipCoord ℓ`. -/
theorem preimage_flipCoord_enlargedMatchingGraph_adj_right {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (j ℓ : Fin (2 * q - 3)) :
    flipCoord ℓ ⁻¹' {v | (enlargedMatchingGraph hq hα hc v).Adj (some j) (some ℓ)} =
      {v | (enlargedMatchingGraph hq hα hc v).Adj (some j) (some ℓ)} := by
  ext v
  exact enlargedMatchingGraph_adj_flipCoord_right hq hα hc v j ℓ

end EnlargedMatchingAndCoherence

end Papers.arxiv_2609_38993

end
