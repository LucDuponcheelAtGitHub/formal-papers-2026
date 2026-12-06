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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2609_38993.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Local Link Matchings, Defect Coordinates, and Defect Congruences

Formalizes the block-level local link and defect geometry from Section 5
(lines 1428–1511 and 1660–1770) of *Pair-Defensive Silver Colourings of Hypercubes*
(`arXiv:2609.38993v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_38993.flipPairOdd`, `Papers.arxiv_2609_38993.linkGraph`,
  `Papers.arxiv_2609_38993.IsNearPerfectMatching`: coordinate-pair flip on `oddParity d`,
  the link graph `L_b` on `Fin d`, and near-perfect matchings covering all but one vertex.
- `Papers.arxiv_2609_38993.linkGraphEdgeSetEquivNeighborSet`,
  `Papers.arxiv_2609_38993.isNearPerfectMatching_linkGraph`,
  `Papers.arxiv_2609_38993.defectCoord`,
  `Papers.arxiv_2609_38993.ncard_adj_flipCoord_eq_one_add_degree_linkGraph`,
  `Papers.arxiv_2609_38993.adj_flipCoord_eq_singleton_iff_eq_defectCoord`: near-perfect
  matching structure of `L_b`, unique defect coordinate `δ(b)`, and open-neighbourhood defender
  count `|N(b + e_j) ∩ B| = 1 + deg_{L_b}(j)`.
- `Papers.arxiv_2609_38993.blockFiber`, `Papers.arxiv_2609_38993.fiberDefectCount`,
  `Papers.arxiv_2609_38993.totalDefectCount`,
  `Papers.arxiv_2609_38993.totalDefectCount_modEq_two`,
  `Papers.arxiv_2609_38993.totalDefectCount_modEq_four_of_even`,
  `Papers.arxiv_2609_38993.fiberDefectCount_modEq_two_of_even`,
  `Papers.arxiv_2609_38993.even_fiberDefectCount_of_odd`: coordinate fibres `B_j^e`, fibre and
  total defect counts `n_j^e`, `n_j`, and parity/modulo-4 defect congruences.

## Source correspondence

- Section 5 setup and Eq. (2): `flipPairOdd`, `linkGraph`, `IsNearPerfectMatching`,
  `isNearPerfectMatching_iff_existsUnique_isPerfectMatching`,
  `isNearPerfectMatching_of_adj_unique_of_two_mul_card_edgeSet`.
- Lemma 5.1, Eq. (3): `linkGraphEdgeSetEquivNeighborSet`,
  `card_linkGraph_edgeSet`, `isNearPerfectMatching_linkGraph`, `defectCoord`,
  `isPerfectMatching_induce_ne_defectCoord`, `ncard_adj_flipCoord_eq_one_add_degree_linkGraph`,
  `adj_flipCoord_eq_singleton_iff_eq_defectCoord`.
- Lemma 5.3: `blockFiber`, `fiberDefectCount`, `totalDefectCount`,
  `totalDefectCount_eq_ncard`, `even_ncard_linkGraph_adj`, `totalDefectCount_modEq_two`,
  `totalDefectCount_modEq_four_of_even`, `fiberDefectCount_modEq_two_of_even`,
  `even_fiberDefectCount_of_odd`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section LinkGraphAndNearPerfectMatching

/-- Flip coordinates `j` and `ℓ` of an odd-parity vertex `b : oddParity d`, preserving odd
Hamming weight. -/
def flipPairOdd {d : ℕ} (j ℓ : Fin d) (b : oddParity d) : oddParity d :=
  ⟨flipCoord ℓ (flipCoord j b.1),
    mem_oddParity.mpr ((odd_hammingDist_flipCoord_iff ℓ (flipCoord j b.1)).mpr
      ((even_hammingDist_flipCoord_iff j b.1).mpr (mem_oddParity.mp b.2)))⟩

theorem flipPairOdd_def {d : ℕ} (j ℓ : Fin d) (b : oddParity d) :
    flipPairOdd j ℓ b =
      ⟨flipCoord ℓ (flipCoord j b.1),
        mem_oddParity.mpr ((odd_hammingDist_flipCoord_iff ℓ (flipCoord j b.1)).mpr
          ((even_hammingDist_flipCoord_iff j b.1).mpr (mem_oddParity.mp b.2)))⟩ := by rfl

@[simp, grind =]
theorem coe_flipPairOdd {d : ℕ} (j ℓ : Fin d) (b : oddParity d) :
    (flipPairOdd j ℓ b : Fin d → Bool) = flipCoord ℓ (flipCoord j b.1) := by rfl

@[simp]
theorem flipPairOdd_self_coord {d : ℕ} (j : Fin d) (b : oddParity d) :
    flipPairOdd j j b = b :=
  Subtype.ext (by rw [coe_flipPairOdd, flipCoord_self])

theorem flipPairOdd_comm {d : ℕ} (j ℓ : Fin d) (b : oddParity d) :
    flipPairOdd j ℓ b = flipPairOdd ℓ j b :=
  Subtype.ext (by rw [coe_flipPairOdd, coe_flipPairOdd, flipCoord_comm])

@[simp]
theorem flipPairOdd_self {d : ℕ} (j ℓ : Fin d) (b : oddParity d) :
    flipPairOdd j ℓ (flipPairOdd j ℓ b) = b := by
  apply Subtype.ext
  rw [coe_flipPairOdd, coe_flipPairOdd, flipCoord_comm j ℓ, flipCoord_self, flipCoord_self]

theorem flipPairOdd_involutive {d : ℕ} (j ℓ : Fin d) :
    Involutive (flipPairOdd j ℓ) :=
  flipPairOdd_self j ℓ

theorem halvedOddCube_adj_flipPairOdd {d : ℕ} {j ℓ : Fin d} (hjℓ : j ≠ ℓ) (b : oddParity d) :
    (halvedOddCube d).Adj b (flipPairOdd j ℓ b) := by
  rw [halvedOddCube_adj, coe_flipPairOdd]
  exact hammingDist_flipCoord_flipCoord hjℓ b.1

theorem flipPairOdd_ne_self {d : ℕ} {j ℓ : Fin d} (hjℓ : j ≠ ℓ) (b : oddParity d) :
    flipPairOdd j ℓ b ≠ b :=
  (halvedOddCube_adj_flipPairOdd hjℓ b).ne.symm

theorem flipPairOdd_inj_right {d : ℕ} (j : Fin d) {ℓ₁ ℓ₂ : Fin d} {b : oddParity d}
    (h : flipPairOdd j ℓ₁ b = flipPairOdd j ℓ₂ b) : ℓ₁ = ℓ₂ := by
  by_contra hne
  have hval : (flipPairOdd j ℓ₁ b : Fin d → Bool) ℓ₁ = (flipPairOdd j ℓ₂ b : Fin d → Bool) ℓ₁ :=
    congrFun (congrArg Subtype.val h) ℓ₁
  rw [coe_flipPairOdd, coe_flipPairOdd, flipCoord_apply_self,
    @flipCoord_apply_ne d ℓ₂ ℓ₁ hne] at hval
  cases flipCoord j b.1 ℓ₁ <;> simp at hval

private lemma flipPairOdd_apply_ne_iff {d : ℕ} {j ℓ : Fin d} (hjℓ : j ≠ ℓ) (b : oddParity d)
    (i : Fin d) :
    (flipPairOdd j ℓ b : Fin d → Bool) i ≠ b.1 i ↔ i = j ∨ i = ℓ := by
  rw [coe_flipPairOdd]
  by_cases hij : i = j
  · subst hij
    rw [@flipCoord_apply_ne d ℓ i hjℓ, flipCoord_apply_self]
    simp
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      rw [flipCoord_apply_self, @flipCoord_apply_ne d j i hjℓ.symm]
      simp [hij]
    · rw [@flipCoord_apply_ne d ℓ i hiℓ, @flipCoord_apply_ne d j i hij]
      simp [hij, hiℓ]

private lemma sym2_eq_of_flipPairOdd_eq {d : ℕ} {j₁ ℓ₁ j₂ ℓ₂ : Fin d} (h₁ : j₁ ≠ ℓ₁)
    (h₂ : j₂ ≠ ℓ₂) {b : oddParity d} (heq : flipPairOdd j₁ ℓ₁ b = flipPairOdd j₂ ℓ₂ b) :
    (s(j₁, ℓ₁) : Sym2 (Fin d)) = s(j₂, ℓ₂) := by
  rw [Sym2.eq_iff]
  have hiff : ∀ i : Fin d, i = j₁ ∨ i = ℓ₁ ↔ i = j₂ ∨ i = ℓ₂ := fun i ↦ by
    rw [← flipPairOdd_apply_ne_iff h₁ b i, ← flipPairOdd_apply_ne_iff h₂ b i, heq]
  rcases (hiff j₁).mp (Or.inl rfl) with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rcases (hiff ℓ₁).mp (Or.inr rfl) with h | h
    · exact (h₁ h.symm).elim
    · exact h
  · right
    refine ⟨rfl, ?_⟩
    rcases (hiff ℓ₁).mp (Or.inr rfl) with h | h
    · exact h
    · exact (h₁ h.symm).elim

/-- The link graph `L_b` of an odd-parity vertex `b` inside a block `B ⊆ oddParity d`, with
vertex set `Fin d` and edges `{j, ℓ}` where `j ≠ ℓ` and `flipPairOdd j ℓ b ∈ B`. -/
def linkGraph {d : ℕ} (B : Set (oddParity d)) (b : oddParity d) : SimpleGraph (Fin d) where
  Adj j ℓ := j ≠ ℓ ∧ flipPairOdd j ℓ b ∈ B
  symm := ⟨fun j ℓ ⟨hjℓ, hmem⟩ ↦ ⟨hjℓ.symm, flipPairOdd_comm j ℓ b ▸ hmem⟩⟩
  loopless := ⟨fun _ ⟨hjj, _⟩ ↦ hjj rfl⟩

theorem linkGraph_def {d : ℕ} (B : Set (oddParity d)) (b : oddParity d) :
    linkGraph B b =
      { Adj := fun j ℓ ↦ j ≠ ℓ ∧ flipPairOdd j ℓ b ∈ B
        symm := ⟨fun j ℓ ⟨hjℓ, hmem⟩ ↦ ⟨hjℓ.symm, flipPairOdd_comm j ℓ b ▸ hmem⟩⟩
        loopless := ⟨fun _ ⟨hjj, _⟩ ↦ hjj rfl⟩ } := by rfl

@[simp, grind =]
theorem linkGraph_adj {d : ℕ} (B : Set (oddParity d)) (b : oddParity d) (j ℓ : Fin d) :
    (linkGraph B b).Adj j ℓ ↔ j ≠ ℓ ∧ flipPairOdd j ℓ b ∈ B := by rfl

/-- Every link graph `linkGraph B b` on `Fin d` is locally finite. -/
noncomputable instance instLocallyFiniteLinkGraph {d : ℕ} (B : Set (oddParity d))
    (b : oddParity d) : (linkGraph B b).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- A simple graph `L` on `V` is a near-perfect matching if every vertex has at most one
neighbour and there is a unique isolated vertex. -/
def IsNearPerfectMatching {V : Type*} (L : SimpleGraph V) : Prop :=
  (∀ u v w : V, L.Adj u v → L.Adj u w → v = w) ∧ ∃! δ : V, ∀ j : V, ¬ L.Adj δ j

theorem isNearPerfectMatching_def {V : Type*} (L : SimpleGraph V) :
    IsNearPerfectMatching L =
      ((∀ u v w : V, L.Adj u v → L.Adj u w → v = w) ∧ ∃! δ : V, ∀ j : V, ¬ L.Adj δ j) := by rfl

@[simp, grind =]
theorem isNearPerfectMatching_iff {V : Type*} (L : SimpleGraph V) :
    IsNearPerfectMatching L ↔
      (∀ u v w : V, L.Adj u v → L.Adj u w → v = w) ∧ ∃! δ : V, ∀ j : V, ¬ L.Adj δ j := by rfl

/-- A graph `L` is a near-perfect matching on `V` if and only if there is a unique isolated
vertex `δ` whose complement `{j | j ≠ δ}` carries a spanning perfect matching in `L`. -/
theorem isNearPerfectMatching_iff_existsUnique_isPerfectMatching {V : Type*}
    (L : SimpleGraph V) :
    IsNearPerfectMatching L ↔
      ∃! δ : V, (∀ j : V, ¬ L.Adj δ j) ∧
        (⊤ : (L.induce {j : V | j ≠ δ}).Subgraph).IsPerfectMatching := by
  rw [isNearPerfectMatching_iff]
  constructor
  · rintro ⟨hmatch, δ, hδ_iso, hδ_uniq⟩
    refine ⟨δ, ⟨hδ_iso, ?_⟩, fun δ' ⟨hδ'_iso, _⟩ ↦ hδ_uniq δ' hδ'_iso⟩
    rw [Subgraph.isPerfectMatching_iff]
    rintro ⟨u, hu : u ≠ δ⟩
    have hex : ∃ v : V, L.Adj u v := by
      by_contra hno
      push Not at hno
      exact hu (hδ_uniq u hno)
    obtain ⟨v, huv⟩ := hex
    have hv : v ≠ δ := fun hvδ ↦ hδ_iso u (hvδ ▸ huv.symm)
    refine ⟨⟨v, hv⟩, ?_, ?_⟩
    · simpa using huv
    · rintro ⟨w, hw⟩ huw
      exact Subtype.ext (hmatch u w v (by simpa using huw) huv)
  · rintro ⟨δ, ⟨hδ_iso, hpm⟩, _⟩
    rw [Subgraph.isPerfectMatching_iff] at hpm
    refine ⟨fun u v w huv huw ↦ ?_, δ, hδ_iso, fun δ' hδ'_iso ↦ ?_⟩
    · have hu : u ≠ δ := fun huδ ↦ hδ_iso v (huδ ▸ huv)
      have hv : v ≠ δ := fun hvδ ↦ hδ_iso u (hvδ ▸ huv.symm)
      have hw : w ≠ δ := fun hwδ ↦ hδ_iso u (hwδ ▸ huw.symm)
      obtain ⟨z, _, hz_uniq⟩ := hpm ⟨u, hu⟩
      have hvz : (⟨v, hv⟩ : {j : V | j ≠ δ}) = z := hz_uniq ⟨v, hv⟩ (by simpa using huv)
      have hwz : (⟨w, hw⟩ : {j : V | j ≠ δ}) = z := hz_uniq ⟨w, hw⟩ (by simpa using huw)
      exact congrArg Subtype.val (hvz.trans hwz.symm)
    · by_contra hne
      obtain ⟨w, hw, _⟩ := hpm ⟨δ', hne⟩
      exact hδ'_iso w.1 (by simpa using hw)

/-- On a finite nonempty vertex type `V`, a graph `L` of maximum degree at most `1` whose edges
cover `Nat.card V - 1` vertices (`2 * |E(L)| = |V| - 1`) is a near-perfect matching. -/
theorem isNearPerfectMatching_of_adj_unique_of_two_mul_card_edgeSet {V : Type*} [Finite V]
    {L : SimpleGraph V} (hmatch : ∀ u v w : V, L.Adj u v → L.Adj u w → v = w)
    (hV : 1 ≤ Nat.card V) (hedges : 2 * Nat.card L.edgeSet = Nat.card V - 1) :
    IsNearPerfectMatching L := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [isNearPerfectMatching_iff]
  refine ⟨hmatch, ?_⟩
  have hdeg_le : ∀ u : V, L.degree u ≤ 1 := fun u ↦ by
    rw [← L.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun v hv w hw ↦ ?_
    exact hmatch u v w (by simpa using hv) (by simpa using hw)
  have hsum_deg : ∑ u : V, L.degree u = Fintype.card V - 1 := by
    rw [L.sum_degrees_eq_twice_card_edges]
    have hed : L.edgeFinset.card = Nat.card L.edgeSet := by
      rw [Nat.card_coe_set_eq, ← L.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hed, hedges, Nat.card_eq_fintype_card]
  let S₀ : Finset V := Finset.univ.filter fun u : V ↦ L.degree u = 0
  let S₁ : Finset V := Finset.univ.filter fun u : V ↦ L.degree u = 1
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_filter]
    intro u _ h0 h1
    omega
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₀, S₁]
    have hle := hdeg_le u
    omega
  have hcard_union : S₀.card + S₁.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsum_split : ∑ u : V, L.degree u = S₁.card := by
    rw [← hunion, Finset.sum_union hdisj]
    have h0 : ∑ u ∈ S₀, L.degree u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ (Finset.mem_filter.mp hu).2
    have h1 : ∑ u ∈ S₁, L.degree u = S₁.card := by
      calc ∑ u ∈ S₁, L.degree u = ∑ _u ∈ S₁, 1 :=
            Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2
        _ = S₁.card := by simp
    rw [h0, zero_add, h1]
  have hV' : 1 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  have hcard_S₀ : S₀.card = 1 := by omega
  obtain ⟨δ, hS₀_eq⟩ := Finset.card_eq_one.mp hcard_S₀
  have hmem_S₀ : ∀ u : V, u ∈ S₀ ↔ ∀ j : V, ¬ L.Adj u j := fun u ↦ by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, degree_eq_zero]
    rfl
  refine ⟨δ, (hmem_S₀ δ).mp (hS₀_eq ▸ Finset.mem_singleton_self δ), fun u hu ↦ ?_⟩
  have hu_mem : u ∈ ({δ} : Finset V) := hS₀_eq ▸ (hmem_S₀ u).mpr hu
  exact Finset.mem_singleton.mp hu_mem

/-- Every near-perfect matching on a finite vertex type `V` satisfies
`2 * Nat.card L.edgeSet = Nat.card V - 1`. -/
theorem two_mul_card_edgeSet_of_isNearPerfectMatching {V : Type*} [Finite V]
    {L : SimpleGraph V} (hL : IsNearPerfectMatching L) :
    2 * Nat.card L.edgeSet = Nat.card V - 1 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨δ, ⟨hδ_iso, hpm⟩, _⟩ :=
    (isNearPerfectMatching_iff_existsUnique_isPerfectMatching L).mp hL
  rw [Subgraph.isPerfectMatching_iff] at hpm
  have hdeg : ∀ u : V, L.degree u = if u = δ then 0 else 1 := fun u ↦ by
    by_cases hu : u = δ
    · subst hu
      simp only [↓reduceIte, degree_eq_zero]
      exact hδ_iso
    · simp only [hu, ↓reduceIte, degree_eq_one_iff_existsUnique_adj]
      obtain ⟨⟨v, hv⟩, huv, huniq⟩ := hpm ⟨u, hu⟩
      refine ⟨v, by simpa using huv, fun w huw ↦ ?_⟩
      have hw : w ≠ δ := fun hwδ ↦ hδ_iso u (hwδ ▸ huw.symm)
      exact congrArg Subtype.val (huniq ⟨w, hw⟩ (by simpa using huw))
  have hed : 2 * Nat.card L.edgeSet = ∑ u : V, L.degree u := by
    rw [L.sum_degrees_eq_twice_card_edges, Nat.card_coe_set_eq, ← L.coe_edgeFinset,
      Set.ncard_coe_finset]
  rw [hed, Nat.card_eq_fintype_card]
  simp_rw [hdeg]
  have hsum : (∑ u : V, if u = δ then 0 else 1) = (Finset.univ.erase δ).card := by
    rw [← Finset.add_sum_erase Finset.univ (fun u ↦ if u = δ then 0 else 1) (Finset.mem_univ δ)]
    simp only [↓reduceIte, zero_add]
    calc ∑ u ∈ Finset.univ.erase δ, (if u = δ then 0 else 1)
        = ∑ _u ∈ Finset.univ.erase δ, 1 :=
          Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
      _ = (Finset.univ.erase δ).card := by simp
  rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ δ), Finset.card_univ]

end LinkGraphAndNearPerfectMatching

section LocalDefect

/-- Canonical map sending a coordinate pair in `Sym2 (Fin d)` to the corresponding pair-flipped
vertex of `oddParity d`. -/
private def sym2FlipPairOdd {d : ℕ} (b : oddParity d) : Sym2 (Fin d) → oddParity d :=
  Sym2.lift ⟨fun j ℓ ↦ flipPairOdd j ℓ b, fun j ℓ ↦ flipPairOdd_comm j ℓ b⟩

@[simp]
private lemma sym2FlipPairOdd_mk {d : ℕ} (b : oddParity d) (j ℓ : Fin d) :
    sym2FlipPairOdd b s(j, ℓ) = flipPairOdd j ℓ b := rfl

/-- Bijection between the edges of the link graph `linkGraph B b.1` and the halved-cube
neighbours of `b` inside `B`. -/
noncomputable def linkGraphEdgeSetEquivNeighborSet {d : ℕ} (B : Set (oddParity d)) (b : B) :
    (linkGraph B b.1).edgeSet ≃ ((halvedOddCube d).induce B).neighborSet b := by
  refine Equiv.ofBijective
    (fun e ↦ ⟨⟨sym2FlipPairOdd b.1 e.1, ?_⟩, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ j ℓ =>
      have hadj : (linkGraph B b.1).Adj j ℓ := by simpa using he
      exact hadj.2
  · obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ j ℓ =>
      have hadj : (linkGraph B b.1).Adj j ℓ := by simpa using he
      exact halvedOddCube_adj_flipPairOdd hadj.1 b.1
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    have hval : sym2FlipPairOdd b.1 e₁ = sym2FlipPairOdd b.1 e₂ :=
      congrArg (Subtype.val ∘ Subtype.val) h
    induction e₁ using Sym2.ind with
    | _ j₁ ℓ₁ =>
      induction e₂ using Sym2.ind with
      | _ j₂ ℓ₂ =>
        have h₁ : (linkGraph B b.1).Adj j₁ ℓ₁ := by simpa using he₁
        have h₂ : (linkGraph B b.1).Adj j₂ ℓ₂ := by simpa using he₂
        exact Subtype.ext (sym2_eq_of_flipPairOdd_eq h₁.1 h₂.1 hval)
  · rintro ⟨u, hu_adj⟩
    have hdist : hammingDist b.1.1 u.1.1 = 2 := by
      simpa [halvedOddCube_adj] using hu_adj
    obtain ⟨j, ℓ, hjℓ, hu_eq⟩ := hammingDist_eq_two_iff_exists_flipCoord.mp hdist
    have hu_pair : flipPairOdd j ℓ b.1 = u.1 := by
      apply Subtype.ext
      rw [coe_flipPairOdd, hu_eq]
    have he : s(j, ℓ) ∈ (linkGraph B b.1).edgeSet := by
      simp only [mem_edgeSet, linkGraph_adj]
      exact ⟨hjℓ, hu_pair.symm ▸ u.2⟩
    refine ⟨⟨s(j, ℓ), he⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hu_pair)

/-- The number of edges of `linkGraph B b.1` equals the degree of `b` in the induced halved-cube
subgraph `(halvedOddCube d).induce B`. -/
theorem card_linkGraph_edgeSet_eq_degree {d : ℕ} (B : Set (oddParity d)) (b : B) :
    Nat.card (linkGraph B b.1).edgeSet = ((halvedOddCube d).induce B).degree b := by
  rw [Nat.card_congr (linkGraphEdgeSetEquivNeighborSet B b), Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree]

/-- In a `(q - 2)`-regular induced subgraph of `halvedOddCube (2 * q - 3)`, every link graph
has `q - 2` edges. -/
theorem card_linkGraph_edgeSet {q : ℕ} {B : Set (oddParity (2 * q - 3))}
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B) :
    Nat.card (linkGraph B b.1).edgeSet = q - 2 := by
  rw [card_linkGraph_edgeSet_eq_degree, hreg b]

/-- Triangle-freeness of `(halvedOddCube d).induce B` implies that no two edges of
`linkGraph B b.1` share a coordinate. -/
theorem linkGraph_adj_unique_of_cliqueFree {d : ℕ} {B : Set (oddParity d)}
    (hcf : ((halvedOddCube d).induce B).CliqueFree 3) (b : B) {j ℓ m : Fin d}
    (hℓ : (linkGraph B b.1).Adj j ℓ) (hm : (linkGraph B b.1).Adj j m) : ℓ = m := by
  classical
  by_contra hℓm
  let u : B := ⟨flipPairOdd j ℓ b.1, hℓ.2⟩
  let v : B := ⟨flipPairOdd j m b.1, hm.2⟩
  have hbu : ((halvedOddCube d).induce B).Adj b u := halvedOddCube_adj_flipPairOdd hℓ.1 b.1
  have hbv : ((halvedOddCube d).induce B).Adj b v := halvedOddCube_adj_flipPairOdd hm.1 b.1
  have huv : ((halvedOddCube d).induce B).Adj u v := by
    change (halvedOddCube d).Adj u.1 v.1
    rw [halvedOddCube_adj]
    have hv_eq : v.1.1 = flipCoord m (flipCoord ℓ u.1.1) := by
      change (flipPairOdd j m b.1 : Fin d → Bool) =
        flipCoord m (flipCoord ℓ (flipPairOdd j ℓ b.1 : Fin d → Bool))
      rw [coe_flipPairOdd, coe_flipPairOdd, flipCoord_self]
    rw [hv_eq]
    exact hammingDist_flipCoord_flipCoord hℓm u.1.1
  exact hcf {b, u, v} (is3Clique_triple_iff.mpr ⟨hbu, hbv, huv⟩)

/-- If `B` induces a triangle-free `(q - 2)`-regular subgraph of the halved `(2q - 3)`-cube
(`2 ≤ q`), then for every `b ∈ B`, `linkGraph B b.1` is a near-perfect matching of
`Fin (2 * q - 3)`. -/
theorem isNearPerfectMatching_linkGraph {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B) :
    IsNearPerfectMatching (linkGraph B b.1) := by
  refine isNearPerfectMatching_of_adj_unique_of_two_mul_card_edgeSet
    (fun j ℓ m hℓ hm ↦ linkGraph_adj_unique_of_cliqueFree hcf b hℓ hm) ?_ ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · rw [card_linkGraph_edgeSet hreg b, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

/-- The unique uncovered coordinate `δ(b) ∈ Fin (2 * q - 3)` of the near-perfect matching
`linkGraph B b.1`. -/
noncomputable def defectCoord {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B) :
    Fin (2 * q - 3) :=
  ((isNearPerfectMatching_iff _).mp (isNearPerfectMatching_linkGraph hq hcf hreg b)).2.choose

theorem defectCoord_def {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B) :
    defectCoord hq hcf hreg b =
      ((isNearPerfectMatching_iff _).mp
        (isNearPerfectMatching_linkGraph hq hcf hreg b)).2.choose := by rfl

/-- The defect coordinate `defectCoord hq hcf hreg b` has no incident edges in `linkGraph B b.1`. -/
theorem not_linkGraph_adj_defectCoord {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    ¬ (linkGraph B b.1).Adj (defectCoord hq hcf hreg b) j := by
  rw [defectCoord_def]
  exact ((isNearPerfectMatching_iff _).mp
    (isNearPerfectMatching_linkGraph hq hcf hreg b)).2.choose_spec.1 j

theorem not_linkGraph_adj_defectCoord_right {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    ¬ (linkGraph B b.1).Adj j (defectCoord hq hcf hreg b) :=
  fun hadj ↦ not_linkGraph_adj_defectCoord hq hcf hreg b j hadj.symm

/-- A coordinate `j` equals `defectCoord hq hcf hreg b` if and only if `j` is isolated in
`linkGraph B b.1`. -/
theorem eq_defectCoord_iff_forall_not_adj {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    j = defectCoord hq hcf hreg b ↔ ∀ ℓ : Fin (2 * q - 3), ¬ (linkGraph B b.1).Adj j ℓ :=
  ⟨fun h ↦ h ▸ not_linkGraph_adj_defectCoord hq hcf hreg b, fun h ↦ by
    rw [defectCoord_def]
    exact ((isNearPerfectMatching_iff _).mp
      (isNearPerfectMatching_linkGraph hq hcf hreg b)).2.choose_spec.2 j h⟩

/-- A coordinate `j` has degree `0` in `linkGraph B b.1` if and only if
`j = defectCoord hq hcf hreg b`. -/
theorem degree_linkGraph_eq_zero_iff_eq_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    (linkGraph B b.1).degree j = 0 ↔ j = defectCoord hq hcf hreg b := by
  rw [degree_eq_zero, eq_defectCoord_iff_forall_not_adj]
  rfl

@[simp]
theorem degree_linkGraph_defectCoord {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B) :
    (linkGraph B b.1).degree (defectCoord hq hcf hreg b) = 0 :=
  (degree_linkGraph_eq_zero_iff_eq_defectCoord hq hcf hreg b _).mpr rfl

/-- Removing `defectCoord hq hcf hreg b` from `Fin (2 * q - 3)` yields a spanning perfect
matching in `linkGraph B b.1`. -/
theorem isPerfectMatching_induce_ne_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B) :
    (⊤ : ((linkGraph B b.1).induce
      {j : Fin (2 * q - 3) | j ≠ defectCoord hq hcf hreg b}).Subgraph).IsPerfectMatching := by
  obtain ⟨δ, ⟨hδ_iso, hpm⟩, _⟩ :=
    (isNearPerfectMatching_iff_existsUnique_isPerfectMatching _).mp
      (isNearPerfectMatching_linkGraph hq hcf hreg b)
  have hδ_eq : δ = defectCoord hq hcf hreg b :=
    (eq_defectCoord_iff_forall_not_adj hq hcf hreg b δ).mpr hδ_iso
  exact hδ_eq ▸ hpm

/-- Every non-defect coordinate `j ≠ defectCoord hq hcf hreg b` has a unique neighbour in
`linkGraph B b.1`. -/
theorem existsUnique_linkGraph_adj_of_ne_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) {b : B}
    {j : Fin (2 * q - 3)} (hj : j ≠ defectCoord hq hcf hreg b) :
    ∃! ℓ : Fin (2 * q - 3), (linkGraph B b.1).Adj j ℓ := by
  have hnot : ¬ ∀ ℓ : Fin (2 * q - 3), ¬ (linkGraph B b.1).Adj j ℓ :=
    fun hall ↦ hj ((eq_defectCoord_iff_forall_not_adj hq hcf hreg b j).mpr hall)
  push Not at hnot
  obtain ⟨ℓ, hjℓ⟩ := hnot
  exact ⟨ℓ, hjℓ, fun m hjm ↦ linkGraph_adj_unique_of_cliqueFree hcf b hjm hjℓ⟩

/-- Every non-defect coordinate `j ≠ defectCoord hq hcf hreg b` has degree `1` in
`linkGraph B b.1`. -/
theorem degree_linkGraph_of_ne_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) {b : B}
    {j : Fin (2 * q - 3)} (hj : j ≠ defectCoord hq hcf hreg b) :
    (linkGraph B b.1).degree j = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr
    (existsUnique_linkGraph_adj_of_ne_defectCoord hq hcf hreg hj)

/-- A coordinate `j` has degree `1` in `linkGraph B b.1` if and only if
`j ≠ defectCoord hq hcf hreg b`. -/
theorem degree_linkGraph_eq_one_iff_ne_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    (linkGraph B b.1).degree j = 1 ↔ j ≠ defectCoord hq hcf hreg b :=
  ⟨fun h1 heq ↦ by rw [heq, degree_linkGraph_defectCoord] at h1; omega,
    degree_linkGraph_of_ne_defectCoord hq hcf hreg⟩

/-- Local open-neighbourhood counting formula: for any dimension `d`, block `B ⊆ oddParity d`,
`b ∈ B`, and coordinate `j : Fin d`, the number of `B`-defenders of `flipCoord j b` in `Q_d` is
`1 + (linkGraph B b.1).degree j`. -/
theorem ncard_adj_flipCoord_eq_one_add_degree_linkGraph {d : ℕ} (B : Set (oddParity d)) (b : B)
    (j : Fin d) :
    {u : oddParity d | u ∈ B ∧ (hypercubeGraph d).Adj (flipCoord j b.1.1) u.1}.ncard =
      1 + (linkGraph B b.1).degree j := by
  have hset : {u : oddParity d | u ∈ B ∧ (hypercubeGraph d).Adj (flipCoord j b.1.1) u.1} =
      insert b.1 ((fun ℓ : Fin d ↦ flipPairOdd j ℓ b.1) '' (linkGraph B b.1).neighborSet j) := by
    ext u
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_image, mem_neighborSet, linkGraph_adj]
    constructor
    · rintro ⟨huB, hadj⟩
      rw [hypercubeGraph_adj_iff_exists_update_not] at hadj
      obtain ⟨ℓ, hℓ⟩ := hadj
      have hu_eq : u = flipPairOdd j ℓ b.1 := by
        apply Subtype.ext
        rw [coe_flipPairOdd, flipCoord_def]
        exact hℓ
      by_cases hjℓ : j = ℓ
      · subst hjℓ
        left
        simpa using hu_eq
      · right
        exact ⟨ℓ, ⟨hjℓ, hu_eq ▸ huB⟩, hu_eq.symm⟩
    · rintro (rfl | ⟨ℓ, ⟨hjℓ, hmem⟩, rfl⟩)
      · exact ⟨b.2, (adj_flipCoord b.1.1 j).symm⟩
      · refine ⟨hmem, ?_⟩
        rw [coe_flipPairOdd]
        exact adj_flipCoord (flipCoord j b.1.1) ℓ
  have hnotMem :
      b.1 ∉ (fun ℓ : Fin d ↦ flipPairOdd j ℓ b.1) '' (linkGraph B b.1).neighborSet j := by
    rintro ⟨ℓ, hℓ, heq⟩
    have hjℓ : j ≠ ℓ := ((linkGraph B b.1).mem_neighborSet j ℓ |>.mp hℓ).1
    exact flipPairOdd_ne_self hjℓ b.1 heq
  have hinj : Injective (fun ℓ : Fin d ↦ flipPairOdd j ℓ b.1) :=
    fun _ _ h ↦ flipPairOdd_inj_right j h
  rw [hset, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
    Set.ncard_image_of_injective _ hinj, ncard_neighborSet, add_comm]

/-- Singleton-defender characterization of the defect coordinate: `b` is the sole `B`-neighbour
of `flipCoord j b` in `Q_{2q - 3}` if and only if `j = defectCoord hq hcf hreg b`. -/
theorem adj_flipCoord_eq_singleton_iff_eq_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    {u : oddParity (2 * q - 3) |
        u ∈ B ∧ (hypercubeGraph (2 * q - 3)).Adj (flipCoord j b.1.1) u.1} = {b.1} ↔
      j = defectCoord hq hcf hreg b := by
  let S : Set (oddParity (2 * q - 3)) :=
    {u | u ∈ B ∧ (hypercubeGraph (2 * q - 3)).Adj (flipCoord j b.1.1) u.1}
  have hb_mem : b.1 ∈ S := ⟨b.2, (adj_flipCoord b.1.1 j).symm⟩
  have hsing_iff : S = {b.1} ↔ S.ncard = 1 := by
    refine ⟨fun h ↦ by rw [h, Set.ncard_singleton], fun h1 ↦ ?_⟩
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp h1
    have hbw : b.1 = w := Set.mem_singleton_iff.mp (hw ▸ hb_mem)
    exact hbw ▸ hw
  rw [hsing_iff, ncard_adj_flipCoord_eq_one_add_degree_linkGraph]
  have hdeg0 : 1 + (linkGraph B b.1).degree j = 1 ↔ (linkGraph B b.1).degree j = 0 := by omega
  rw [hdeg0, degree_linkGraph_eq_zero_iff_eq_defectCoord]

/-- Cardinality version of the singleton-defender characterization: `flipCoord j b` has `1`
neighbour in `B` if and only if `j = defectCoord hq hcf hreg b`. -/
theorem ncard_adj_flipCoord_eq_one_iff_eq_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    {u : oddParity (2 * q - 3) |
        u ∈ B ∧ (hypercubeGraph (2 * q - 3)).Adj (flipCoord j b.1.1) u.1}.ncard = 1 ↔
      j = defectCoord hq hcf hreg b := by
  rw [ncard_adj_flipCoord_eq_one_add_degree_linkGraph]
  have hdeg0 : 1 + (linkGraph B b.1).degree j = 1 ↔ (linkGraph B b.1).degree j = 0 := by omega
  rw [hdeg0, degree_linkGraph_eq_zero_iff_eq_defectCoord]

/-- For every non-defect coordinate `j ≠ defectCoord hq hcf hreg b`, `flipCoord j b` has
`2` neighbours in `B`. -/
theorem ncard_adj_flipCoord_eq_two_of_ne_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) {b : B}
    {j : Fin (2 * q - 3)} (hj : j ≠ defectCoord hq hcf hreg b) :
    {u : oddParity (2 * q - 3) |
        u ∈ B ∧ (hypercubeGraph (2 * q - 3)).Adj (flipCoord j b.1.1) u.1}.ncard = 2 := by
  rw [ncard_adj_flipCoord_eq_one_add_degree_linkGraph,
    degree_linkGraph_of_ne_defectCoord hq hcf hreg hj]

/-- `flipCoord j b` has `2` neighbours in `B` if and only if `j ≠ defectCoord hq hcf hreg b`. -/
theorem ncard_adj_flipCoord_eq_two_iff_ne_defectCoord {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) (b : B)
    (j : Fin (2 * q - 3)) :
    {u : oddParity (2 * q - 3) |
        u ∈ B ∧ (hypercubeGraph (2 * q - 3)).Adj (flipCoord j b.1.1) u.1}.ncard = 2 ↔
      j ≠ defectCoord hq hcf hreg b := by
  rw [ncard_adj_flipCoord_eq_one_add_degree_linkGraph]
  have hdeg1 : 1 + (linkGraph B b.1).degree j = 2 ↔ (linkGraph B b.1).degree j = 1 := by omega
  rw [hdeg1, degree_linkGraph_eq_one_iff_ne_defectCoord]

end LocalDefect

section DefectCongruences

/-- Coordinate fibre `B_j^e = {v ∈ B : v_j = e}` of a defender block `B ⊆ oddParity d`. -/
def blockFiber {d : ℕ} (B : Set (oddParity d)) (j : Fin d) (e : Bool) : Set (oddParity d) :=
  {v ∈ B | v.1 j = e}

theorem blockFiber_def {d : ℕ} (B : Set (oddParity d)) (j : Fin d) (e : Bool) :
    blockFiber B j e = {v ∈ B | v.1 j = e} := by rfl

@[simp, grind =]
theorem mem_blockFiber {d : ℕ} {B : Set (oddParity d)} {j : Fin d} {e : Bool} {v : oddParity d} :
    v ∈ blockFiber B j e ↔ v ∈ B ∧ v.1 j = e := by rfl

theorem disjoint_blockFiber {d : ℕ} (B : Set (oddParity d)) (j : Fin d) :
    Disjoint (blockFiber B j false) (blockFiber B j true) := by
  rw [Set.disjoint_left]
  intro v h0 h1
  rw [mem_blockFiber] at h0 h1
  exact Bool.false_ne_true (h0.2.symm.trans h1.2)

theorem blockFiber_false_union_true {d : ℕ} (B : Set (oddParity d)) (j : Fin d) :
    blockFiber B j false ∪ blockFiber B j true = B := by
  ext v
  simp only [Set.mem_union, mem_blockFiber]
  rcases Bool.dichotomy (v.1 j) with h | h <;> simp [h]

theorem ncard_blockFiber_false_add_true {d : ℕ} (B : Set (oddParity d)) (j : Fin d) :
    (blockFiber B j false).ncard + (blockFiber B j true).ncard = B.ncard := by
  rw [← Set.ncard_union_eq (disjoint_blockFiber B j) (Set.toFinite _) (Set.toFinite _),
    blockFiber_false_union_true]

/-- Fibre defect count `n_j^e = |{v ∈ B_j^e : δ(v) = j}|`. -/
noncomputable def fiberDefectCount {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (e : Bool) : ℕ :=
  {v : B | v.1.1 j = e ∧ defectCoord hq hcf hreg v = j}.ncard

theorem fiberDefectCount_def {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (e : Bool) :
    fiberDefectCount hq hcf hreg j e =
      {v : B | v.1.1 j = e ∧ defectCoord hq hcf hreg v = j}.ncard := by rfl

/-- Total defect count `n_j = n_j^0 + n_j^1` in coordinate direction `j`. -/
noncomputable def totalDefectCount {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) : ℕ :=
  fiberDefectCount hq hcf hreg j false + fiberDefectCount hq hcf hreg j true

theorem totalDefectCount_def {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) :
    totalDefectCount hq hcf hreg j =
      fiberDefectCount hq hcf hreg j false + fiberDefectCount hq hcf hreg j true := by rfl

/-- The total defect count `totalDefectCount` equals `|{v ∈ B : δ(v) = j}|`. -/
theorem totalDefectCount_eq_ncard {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) :
    totalDefectCount hq hcf hreg j = {v : B | defectCoord hq hcf hreg v = j}.ncard := by
  rw [totalDefectCount_def, fiberDefectCount_def, fiberDefectCount_def]
  have hdisj :
      Disjoint {v : B | v.1.1 j = false ∧ defectCoord hq hcf hreg v = j}
        {v : B | v.1.1 j = true ∧ defectCoord hq hcf hreg v = j} := by
    rw [Set.disjoint_left]
    rintro v ⟨h0, _⟩ ⟨h1, _⟩
    exact Bool.false_ne_true (h0.symm.trans h1)
  have hunion :
      {v : B | v.1.1 j = false ∧ defectCoord hq hcf hreg v = j} ∪
          {v : B | v.1.1 j = true ∧ defectCoord hq hcf hreg v = j} =
        {v : B | defectCoord hq hcf hreg v = j} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred]
    rcases Bool.dichotomy (v.1.1 j) with h | h <;> simp [h]
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

/-- Fixed-point-free pair-flip involution: for any `j ≠ ℓ`, the set of vertices `v ∈ B` for
which `{j, ℓ}` is an edge of `linkGraph B v.1` has even cardinality. -/
theorem even_ncard_linkGraph_adj {d : ℕ} (B : Set (oddParity d)) {j ℓ : Fin d} (hjℓ : j ≠ ℓ) :
    Even {v : B | (linkGraph B v.1).Adj j ℓ}.ncard := by
  let S : Set B := {v : B | (linkGraph B v.1).Adj j ℓ}
  let S₀ : Set B := {v ∈ S | v.1.1 j = false}
  let S₁ : Set B := {v ∈ S | v.1.1 j = true}
  have hdisj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    rintro v ⟨_, h0⟩ ⟨_, h1⟩
    exact Bool.false_ne_true (h0.symm.trans h1)
  have hunion : S₀ ∪ S₁ = S := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred, S₀, S₁, S]
    rcases Bool.dichotomy (v.1.1 j) with h | h <;> simp [h]
  have hbij : S₀.ncard = S₁.ncard := by
    let g : S₀ → S₁ := fun ⟨v, hvS, hv0⟩ ↦
      ⟨⟨flipPairOdd j ℓ v.1, hvS.2⟩,
        ⟨⟨hjℓ, by simp⟩, by
          rw [coe_flipPairOdd, @flipCoord_apply_ne d ℓ j hjℓ, flipCoord_apply_self, hv0]
          rfl⟩⟩
    let g_inv : S₁ → S₀ := fun ⟨w, hwS, hw1⟩ ↦
      ⟨⟨flipPairOdd j ℓ w.1, hwS.2⟩,
        ⟨⟨hjℓ, by simp⟩, by
          rw [coe_flipPairOdd, @flipCoord_apply_ne d ℓ j hjℓ, flipCoord_apply_self, hw1]
          rfl⟩⟩
    have e : S₀ ≃ S₁ :=
      { toFun := g
        invFun := g_inv
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Subtype.ext (flipPairOdd_self j ℓ v.1))
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Subtype.ext (flipPairOdd_self j ℓ w.1)) }
    rw [← Nat.card_coe_set_eq S₀, ← Nat.card_coe_set_eq S₁, Nat.card_congr e]
  change Even S.ncard
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hbij]
  exact ⟨S₁.ncard, rfl⟩

/-- Non-defect subset of fibre `e` in `B`: vertices `v ∈ B` with `v_j = e` and `δ(v) ≠ j`. -/
private def fiberNonDefectSet {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (e : Bool) : Set B :=
  {v : B | v.1.1 j = e ∧ defectCoord hq hcf hreg v ≠ j}

private lemma fiberDefectCount_add_nonDefect_eq_ncard_blockFiber {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (e : Bool) :
    fiberDefectCount hq hcf hreg j e + (fiberNonDefectSet hq hcf hreg j e).ncard =
      (blockFiber B j e).ncard := by
  rw [fiberDefectCount_def]
  let D₀ : Set B := {v : B | v.1.1 j = e ∧ defectCoord hq hcf hreg v = j}
  let D₁ : Set B := fiberNonDefectSet hq hcf hreg j e
  have hdisj : Disjoint D₀ D₁ := by
    rw [Set.disjoint_left]
    rintro v ⟨_, heq⟩ ⟨_, hne⟩
    exact hne heq
  have hunion : D₀ ∪ D₁ = {v : B | v.1.1 j = e} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred, D₀, D₁, fiberNonDefectSet]
    by_cases h : defectCoord hq hcf hreg v = j <;> simp [h]
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  have himg : Subtype.val '' {v : B | v.1.1 j = e} = blockFiber B j e := by
    ext u
    constructor
    · rintro ⟨⟨v, hvB⟩, hvj : v.1 j = e, rfl⟩
      exact mem_blockFiber.mpr ⟨hvB, hvj⟩
    · intro hu
      obtain ⟨huB, huj⟩ := mem_blockFiber.mp hu
      exact ⟨⟨u, huB⟩, huj, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Crossing-edge involution between `fiberNonDefectSet ... j false` and
`fiberNonDefectSet ... j true`, sending each `v ∈ B` with `δ(v) ≠ j` across its unique
`j`-incident link edge. -/
private noncomputable def fiberNonDefectEquiv {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) :
    fiberNonDefectSet hq hcf hreg j false ≃ fiberNonDefectSet hq hcf hreg j true := by
  let step : ∀ e : Bool, fiberNonDefectSet hq hcf hreg j e →
      fiberNonDefectSet hq hcf hreg j (!e) := fun e ⟨v, hv_e, hv_ne⟩ ↦ by
    let hex := existsUnique_linkGraph_adj_of_ne_defectCoord hq hcf hreg (Ne.symm hv_ne)
    let ℓ : Fin (2 * q - 3) := hex.choose
    have hjℓ : (linkGraph B v.1).Adj j ℓ := hex.choose_spec.1
    let w : B := ⟨flipPairOdd j ℓ v.1, hjℓ.2⟩
    have hw_adj : (linkGraph B w.1).Adj j ℓ := by
      rw [linkGraph_adj]
      exact ⟨hjℓ.1, by simp [w]⟩
    have hw_ne : defectCoord hq hcf hreg w ≠ j :=
      fun hw_eq ↦ not_linkGraph_adj_defectCoord hq hcf hreg w ℓ (hw_eq ▸ hw_adj)
    have hw_e : w.1.1 j = !e := by
      change (flipPairOdd j ℓ v.1 : Fin (2 * q - 3) → Bool) j = !e
      rw [coe_flipPairOdd, @flipCoord_apply_ne (2 * q - 3) ℓ j hjℓ.1, flipCoord_apply_self, hv_e]
    exact ⟨w, hw_e, hw_ne⟩
  have hinv : ∀ (e : Bool) (x : fiberNonDefectSet hq hcf hreg j e),
      (step (!e) (step e x)).1 = x.1 := fun e ⟨v, hv_e, hv_ne⟩ ↦ by
    let hex := existsUnique_linkGraph_adj_of_ne_defectCoord hq hcf hreg (Ne.symm hv_ne)
    let ℓ : Fin (2 * q - 3) := hex.choose
    have hjℓ : (linkGraph B v.1).Adj j ℓ := hex.choose_spec.1
    let w : B := ⟨flipPairOdd j ℓ v.1, hjℓ.2⟩
    have hw_adj : (linkGraph B w.1).Adj j ℓ := by
      rw [linkGraph_adj]
      exact ⟨hjℓ.1, by simp [w]⟩
    have hw_ne : defectCoord hq hcf hreg w ≠ j :=
      fun hw_eq ↦ not_linkGraph_adj_defectCoord hq hcf hreg w ℓ (hw_eq ▸ hw_adj)
    let hex_w := existsUnique_linkGraph_adj_of_ne_defectCoord hq hcf hreg (Ne.symm hw_ne)
    have hℓ_eq : hex_w.choose = ℓ := (hex_w.choose_spec.2 ℓ hw_adj).symm
    change (⟨flipPairOdd j hex_w.choose w.1, hex_w.choose_spec.1.2⟩ : B) = v
    apply Subtype.ext
    change flipPairOdd j hex_w.choose (flipPairOdd j ℓ v.1) = v.1
    rw [hℓ_eq, flipPairOdd_self]
  exact
    { toFun := step false
      invFun := fun y ↦
        ⟨(step true y).1, by
          have h := (step true y).2
          simpa only [Bool.not_true] using h⟩
      left_inv := fun x ↦ Subtype.ext (hinv false x)
      right_inv := fun y ↦ Subtype.ext (hinv true y) }

private lemma ncard_fiberNonDefectSet_false_eq_true {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) :
    (fiberNonDefectSet hq hcf hreg j false).ncard =
      (fiberNonDefectSet hq hcf hreg j true).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (fiberNonDefectEquiv hq hcf hreg j)

private lemma ncard_eq_totalDefectCount_add_two_mul_nonDefect {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) :
    B.ncard = totalDefectCount hq hcf hreg j +
      2 * (fiberNonDefectSet hq hcf hreg j false).ncard := by
  have h0 := fiberDefectCount_add_nonDefect_eq_ncard_blockFiber hq hcf hreg j false
  have h1 := fiberDefectCount_add_nonDefect_eq_ncard_blockFiber hq hcf hreg j true
  have hm := ncard_fiberNonDefectSet_false_eq_true hq hcf hreg j
  have htot := ncard_blockFiber_false_add_true B j
  have hdef := totalDefectCount_def hq hcf hreg j
  omega

/-- Neighbourhood cardinality of a vertex `v ∈ B_j^e` inside the fibre subgraph
`(halvedOddCube (2 * q - 3)).induce (blockFiber B j e)`: equal to `q - 2` when `δ(v) = j` and
`q - 3` when `δ(v) ≠ j`. -/
private lemma ncard_neighborSet_induce_blockFiber {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (e : Bool) (v : blockFiber B j e) :
    (((halvedOddCube (2 * q - 3)).induce (blockFiber B j e)).neighborSet v).ncard =
      if defectCoord hq hcf hreg ⟨v.1, (mem_blockFiber.mp v.2).1⟩ = j then q - 2 else q - 3 := by
  have hv_pair := mem_blockFiber.mp v.2
  let vB : B := ⟨v.1, hv_pair.1⟩
  let Ge := (halvedOddCube (2 * q - 3)).induce (blockFiber B j e)
  let GB := (halvedOddCube (2 * q - 3)).induce B
  have hGB_deg : (GB.neighborSet vB).ncard = q - 2 := by
    rw [ncard_neighborSet, hreg vB]
  have himg_eq :
      (fun u : blockFiber B j e ↦ (⟨u.1, (mem_blockFiber.mp u.2).1⟩ : B)) '' (Ge.neighborSet v) =
        {u ∈ GB.neighborSet vB | u.1.1 j = e} := by
    ext u
    simp only [Set.mem_image, mem_neighborSet, Set.mem_ofPred]
    constructor
    · rintro ⟨w, hadj, rfl⟩
      exact ⟨hadj, (mem_blockFiber.mp w.2).2⟩
    · rintro ⟨hadj, hje⟩
      exact ⟨⟨u.1, mem_blockFiber.mpr ⟨u.2, hje⟩⟩, hadj, rfl⟩
  have hinj_emb : Injective (fun u : blockFiber B j e ↦ (⟨u.1, (mem_blockFiber.mp u.2).1⟩ : B)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hGe_deg : (Ge.neighborSet v).ncard = {u ∈ GB.neighborSet vB | u.1.1 j = e}.ncard := by
    rw [← Set.ncard_image_of_injective _ hinj_emb, himg_eq]
  change (Ge.neighborSet v).ncard = _
  rw [hGe_deg]
  split_ifs with hdef
  · have hall_in : {u ∈ GB.neighborSet vB | u.1.1 j = e} = GB.neighborSet vB := by
      ext u
      simp only [Set.mem_ofPred, and_iff_left_iff_imp, mem_neighborSet]
      intro hadj
      have hdist : hammingDist vB.1.1 u.1.1 = 2 := (halvedOddCube_adj vB.1 u.1).mp hadj
      obtain ⟨a, b, hab, hu_eq⟩ := hammingDist_eq_two_iff_exists_flipCoord.mp hdist
      have hadj_ab : (linkGraph B vB.1).Adj a b := by
        rw [linkGraph_adj]
        refine ⟨hab, ?_⟩
        have hfp : flipPairOdd a b vB.1 = u.1 := by
          apply Subtype.ext
          rw [coe_flipPairOdd, hu_eq]
        exact hfp.symm ▸ u.2
      have haj : j ≠ a := fun hja ↦
        not_linkGraph_adj_defectCoord hq hcf hreg vB b (hdef.trans hja ▸ hadj_ab)
      have hbj : j ≠ b := fun hjb ↦
        not_linkGraph_adj_defectCoord_right hq hcf hreg vB a (hdef.trans hjb ▸ hadj_ab)
      rw [hu_eq, @flipCoord_apply_ne (2 * q - 3) b j hbj,
        @flipCoord_apply_ne (2 * q - 3) a j haj]
      exact hv_pair.2
    rw [hall_in, hGB_deg]
  · have hq3 : 3 ≤ q := by
      by_contra hlt
      have hq2 : q = 2 := by omega
      subst hq2
      exact hdef (Fin.ext (by omega))
    obtain ⟨ℓ, hjℓ, hℓ_uniq⟩ :=
      existsUnique_linkGraph_adj_of_ne_defectCoord hq hcf hreg (Ne.symm hdef)
    let wB : B := ⟨flipPairOdd j ℓ vB.1, hjℓ.2⟩
    have hw_mem : wB ∈ GB.neighborSet vB := halvedOddCube_adj_flipPairOdd hjℓ.1 vB.1
    have hw_ne_e : wB.1.1 j ≠ e := by
      change (flipPairOdd j ℓ vB.1 : Fin (2 * q - 3) → Bool) j ≠ e
      rw [coe_flipPairOdd, @flipCoord_apply_ne (2 * q - 3) ℓ j hjℓ.1, flipCoord_apply_self,
        hv_pair.2]
      cases e <;> decide
    have hsplit : GB.neighborSet vB =
        insert wB {u ∈ GB.neighborSet vB | u.1.1 j = e} := by
      ext u
      simp only [Set.mem_insert_iff, Set.mem_ofPred]
      refine ⟨fun hu ↦ ?_, ?_⟩
      · by_cases huje : u.1.1 j = e
        · exact Or.inr ⟨hu, huje⟩
        · left
          have hdist : hammingDist vB.1.1 u.1.1 = 2 := (halvedOddCube_adj vB.1 u.1).mp hu
          obtain ⟨a, b, hab, hu_eq⟩ := hammingDist_eq_two_iff_exists_flipCoord.mp hdist
          have hadj_ab : (linkGraph B vB.1).Adj a b := by
            rw [linkGraph_adj]
            refine ⟨hab, ?_⟩
            have hfp : flipPairOdd a b vB.1 = u.1 := by
              apply Subtype.ext
              rw [coe_flipPairOdd, hu_eq]
            exact hfp.symm ▸ u.2
          have hja_or_jb : j = a ∨ j = b := by
            by_contra hnor
            push Not at hnor
            rw [hu_eq, @flipCoord_apply_ne (2 * q - 3) b j hnor.2,
              @flipCoord_apply_ne (2 * q - 3) a j hnor.1] at huje
            exact huje hv_pair.2
          rcases hja_or_jb with rfl | rfl
          · have hbℓ : b = ℓ := hℓ_uniq b hadj_ab
            apply Subtype.ext
            apply Subtype.ext
            rw [hu_eq, hbℓ, ← coe_flipPairOdd]
          · have haℓ : a = ℓ := hℓ_uniq a hadj_ab.symm
            apply Subtype.ext
            apply Subtype.ext
            rw [hu_eq, haℓ, flipCoord_comm j ℓ vB.1.1, ← coe_flipPairOdd]
      · rintro (rfl | ⟨hu, _⟩)
        · exact hw_mem
        · exact hu
    have hnotMem : wB ∉ {u ∈ GB.neighborSet vB | u.1.1 j = e} :=
      fun ⟨_, h⟩ ↦ hw_ne_e h
    have hcard_ins :
        (GB.neighborSet vB).ncard =
          {u ∈ GB.neighborSet vB | u.1.1 j = e}.ncard + 1 := by
      calc (GB.neighborSet vB).ncard
          = (insert wB {u ∈ GB.neighborSet vB | u.1.1 j = e}).ncard := congrArg Set.ncard hsplit
        _ = {u ∈ GB.neighborSet vB | u.1.1 j = e}.ncard + 1 :=
          Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)
    omega

/-- Fibre handshaking identity: the degree sum inside `(halvedOddCube (2 * q - 3)).induce (B_j^e)`
equals `(q - 3) * |{v ∈ B_j^e : δ(v) ≠ j}| + (q - 2) * n_j^e`, hence this quantity is even. -/
private lemma even_fiber_degree_sum {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (e : Bool) :
    Even ((q - 3) * (fiberNonDefectSet hq hcf hreg j e).ncard +
      (q - 2) * fiberDefectCount hq hcf hreg j e) := by
  classical
  let Ge := (halvedOddCube (2 * q - 3)).induce (blockFiber B j e)
  have hhand := Ge.sum_degrees_eq_twice_card_edges
  let P : blockFiber B j e → Prop :=
    fun v ↦ defectCoord hq hcf hreg ⟨v.1, (mem_blockFiber.mp v.2).1⟩ = j
  have hhand_ite :
      (∑ v : blockFiber B j e, if P v then q - 2 else q - 3) = 2 * Ge.edgeFinset.card := by
    rw [← hhand]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hncard : ∀ {inst : Fintype (Ge.neighborSet v)},
        @SimpleGraph.degree _ Ge v inst = (Ge.neighborSet v).ncard :=
      fun {_} ↦ (ncard_neighborSet _ _).symm
    rw [hncard]
    change (if P v then q - 2 else q - 3) =
      (((halvedOddCube (2 * q - 3)).induce (blockFiber B j e)).neighborSet v).ncard
    rw [ncard_neighborSet_induce_blockFiber hq hcf hreg j e v]
  let S_def : Finset (blockFiber B j e) := Finset.univ.filter P
  let S_non : Finset (blockFiber B j e) := Finset.univ.filter (fun v ↦ ¬ P v)
  have hdisj : Disjoint S_def S_non :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S_def ∪ S_non = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S_def,
      S_non]
    exact em (P v)
  have hsum :
      (∑ v : blockFiber B j e, if P v then q - 2 else q - 3) =
        (q - 3) * S_non.card + (q - 2) * S_def.card := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : (∑ v ∈ S_def, if P v then q - 2 else q - 3) = (q - 2) * S_def.card := by
      calc ∑ v ∈ S_def, (if P v then q - 2 else q - 3)
          = ∑ _v ∈ S_def, (q - 2) :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
        _ = S_def.card * (q - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (q - 2) * S_def.card := mul_comm _ _
    have h2 : (∑ v ∈ S_non, if P v then q - 2 else q - 3) = (q - 3) * S_non.card := by
      calc ∑ v ∈ S_non, (if P v then q - 2 else q - 3)
          = ∑ _v ∈ S_non, (q - 3) :=
            Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
        _ = S_non.card * (q - 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (q - 3) * S_non.card := mul_comm _ _
    rw [h1, h2, add_comm]
  have hcard_def : S_def.card = fiberDefectCount hq hcf hreg j e := by
    rw [fiberDefectCount_def, ← Fintype.card_coe]
    have e_def : S_def ≃ ({v : B | v.1.1 j = e ∧ defectCoord hq hcf hreg v = j} : Set B) :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨⟨v.1, (mem_blockFiber.mp v.2).1⟩, (mem_blockFiber.mp v.2).2,
            (Finset.mem_filter.mp hv).2⟩
        invFun := fun ⟨v, hve, hvd⟩ ↦
          ⟨⟨v.1, mem_blockFiber.mpr ⟨v.2, hve⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvd⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e_def, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcard_non : S_non.card = (fiberNonDefectSet hq hcf hreg j e).ncard := by
    rw [← Fintype.card_coe]
    have e_non : S_non ≃ fiberNonDefectSet hq hcf hreg j e :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨⟨v.1, (mem_blockFiber.mp v.2).1⟩, (mem_blockFiber.mp v.2).2,
            (Finset.mem_filter.mp hv).2⟩
        invFun := fun ⟨v, hve, hvd⟩ ↦
          ⟨⟨v.1, mem_blockFiber.mpr ⟨v.2, hve⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvd⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e_non, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← hcard_def, ← hcard_non, ← hsum, hhand_ite]
  exact ⟨Ge.edgeFinset.card, by ring⟩

private lemma even_ncard_fiberNonDefectSet_of_even {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (hq_even : Even q) :
    Even (fiberNonDefectSet hq hcf hreg j false).ncard := by
  by_cases hq2 : q = 2
  · subst hq2
    have hempty : fiberNonDefectSet hq hcf hreg j false = ∅ := by
      ext v
      simp only [fiberNonDefectSet, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hne
      exact hne (Fin.ext (by omega))
    rw [hempty, Set.ncard_empty]
    exact Even.zero
  · have hq3 : 3 ≤ q := by omega
    obtain ⟨r, rfl⟩ := hq_even
    obtain ⟨t, ht⟩ := even_fiber_degree_sum hq hcf hreg j false
    refine ⟨t - (r - 1) * fiberDefectCount hq hcf hreg j false -
        (r - 2) * (fiberNonDefectSet hq hcf hreg j false).ncard, ?_⟩
    have hr2 : 2 ≤ r := by omega
    have hq3_eq : r + r - 3 = 2 * (r - 2) + 1 := by omega
    have hq2_eq : r + r - 2 = 2 * (r - 1) := by omega
    rw [hq3_eq, hq2_eq] at ht
    have hlin : (2 * (r - 2) + 1) * (fiberNonDefectSet hq hcf hreg j false).ncard =
        2 * ((r - 2) * (fiberNonDefectSet hq hcf hreg j false).ncard) +
          (fiberNonDefectSet hq hcf hreg j false).ncard := by ring
    have hlin2 : 2 * (r - 1) * fiberDefectCount hq hcf hreg j false =
        2 * ((r - 1) * fiberDefectCount hq hcf hreg j false) := by ring
    rw [hlin, hlin2] at ht
    omega

/-- Total defect parity congruence: `n_j ≡ |B| (mod 2)` for every coordinate `j`. -/
theorem totalDefectCount_modEq_two {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) :
    totalDefectCount hq hcf hreg j ≡ B.ncard [MOD 2] := by
  have heq := ncard_eq_totalDefectCount_add_two_mul_nonDefect hq hcf hreg j
  rw [Nat.ModEq]
  omega

/-- Modulo-4 total defect congruence for even `q`: `n_j ≡ |B| (mod 4)`. -/
theorem totalDefectCount_modEq_four_of_even {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (hq_even : Even q) :
    totalDefectCount hq hcf hreg j ≡ B.ncard [MOD 4] := by
  have heq := ncard_eq_totalDefectCount_add_two_mul_nonDefect hq hcf hreg j
  obtain ⟨k, hk⟩ := even_ncard_fiberNonDefectSet_of_even hq hcf hreg j hq_even
  rw [Nat.ModEq]
  omega

/-- Fibre defect parity congruence for even `q`: `n_j^e ≡ |B_j^e| (mod 2)` for each `e : Bool`. -/
theorem fiberDefectCount_modEq_two_of_even {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (hq_even : Even q) (e : Bool) :
    fiberDefectCount hq hcf hreg j e ≡ (blockFiber B j e).ncard [MOD 2] := by
  have hfib := fiberDefectCount_add_nonDefect_eq_ncard_blockFiber hq hcf hreg j e
  have hev0 := even_ncard_fiberNonDefectSet_of_even hq hcf hreg j hq_even
  have hev : Even (fiberNonDefectSet hq hcf hreg j e).ncard := by
    cases e
    · exact hev0
    · rwa [← ncard_fiberNonDefectSet_false_eq_true hq hcf hreg j]
  obtain ⟨k, hk⟩ := hev
  rw [Nat.ModEq]
  omega

/-- Fibre defect evenness for odd `q`: both `n_j^false` and `n_j^true` are even when `q` is odd. -/
theorem even_fiberDefectCount_of_odd {q : ℕ} (hq : 2 ≤ q) {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2))
    (j : Fin (2 * q - 3)) (hq_odd : Odd q) (e : Bool) :
    Even (fiberDefectCount hq hcf hreg j e) := by
  obtain ⟨r, rfl⟩ := hq_odd
  have hr1 : 1 ≤ r := by omega
  obtain ⟨t, ht⟩ := even_fiber_degree_sum hq hcf hreg j e
  have hq3_eq : 2 * r + 1 - 3 = 2 * (r - 1) := by omega
  have hq2_eq : 2 * r + 1 - 2 = 2 * (r - 1) + 1 := by omega
  rw [hq3_eq, hq2_eq] at ht
  have hlin1 : 2 * (r - 1) * (fiberNonDefectSet hq hcf hreg j e).ncard =
      2 * ((r - 1) * (fiberNonDefectSet hq hcf hreg j e).ncard) := by ring
  have hlin2 : (2 * (r - 1) + 1) * fiberDefectCount hq hcf hreg j e =
      2 * ((r - 1) * fiberDefectCount hq hcf hreg j e) +
        fiberDefectCount hq hcf hreg j e := by ring
  rw [hlin1, hlin2] at ht
  refine ⟨t - (r - 1) * (fiberNonDefectSet hq hcf hreg j e).ncard -
      (r - 1) * fiberDefectCount hq hcf hreg j e, ?_⟩
  omega

end DefectCongruences

end Papers.arxiv_2609_38993

end
