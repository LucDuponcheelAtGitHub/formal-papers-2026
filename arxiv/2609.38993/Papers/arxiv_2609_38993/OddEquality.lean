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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2609_38993.LocalDefect
public import Papers.arxiv_2609_38993.OddPartition

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Odd Colour-Class Size Identity, Empty Blocks, and Conflict-Graph Formulation

Formalizes the colour-class cardinality identity, the empty-defender-block dyadic divisibility
obstruction, the explicit `Q_7` `(8, 8, 16, 16, 16)` non-converse witness, and the halved-cube
component conflict-graph characterization of `σ_2(Q_{2q-3}) = q` from Section 4
(lines 1265–1426) of *Pair-Defensive Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_38993.ncard_openBlockCount_eq_zero_add_mul_ncard`,
  `Papers.arxiv_2609_38993.mul_ncard_le_of_cliqueFree_of_isRegularOfDegree`,
  `Papers.arxiv_2609_38993.ncard_le_div_of_cliqueFree_of_isRegularOfDegree`,
  `Papers.arxiv_2609_38993.ncard_le_two_pow_div_add_one_of_cliqueFree_of_isRegularOfDegree`:
  induced triangle-free `(q - 2)`-regular block double-counting identity and packing size bound
  `|B| ≤ 2^(2q - 4) / (q - 1) = 2^(2q - 3) / ((2q - 3) + 1)`.
- `Papers.arxiv_2609_38993.ncard_attackedBlock_add_mul_defenderBlock`,
  `Papers.arxiv_2609_38993.ncard_attackedBlock_eq`,
  `Papers.arxiv_2609_38993.existsUnique_defenderBlock_eq_empty_of_exists`,
  `Papers.arxiv_2609_38993.exists_pow_two_add_one_of_defenderBlock_eq_empty`,
  `Papers.arxiv_2609_38993.exists_pos_pow_two_add_one_of_defenderBlock_eq_empty`,
  `Papers.arxiv_2609_38993.odd_sizes_empty_defenderBlock_summary`: attacked/defender
  cardinality identity `|A_i| = 2^(d - 1) - (q - 1)|B_i|` and empty-block structure.
- `Papers.arxiv_2609_38993.cubeOneEmptyBlockColoring`,
  `Papers.arxiv_2609_38993.cubeOne_empty_defenderBlock_u_eq_zero`: explicit `Q_1` (`q = 2`)
  extremal colouring with an empty defender block witnessing `q = 2^0 + 1` (`u = 0`).
- `Papers.arxiv_2609_38993.cubeSevenNonemptyBlocksColoring`,
  `Papers.arxiv_2609_38993.isDefensiveSilver_cubeSevenNonemptyBlocksColoring`: explicit
  extremal `5`-colouring of `Q_7` (`q = 5 = 2^2 + 1`) with defender-block sizes
  `8, 8, 16, 16, 16` (all nonempty).
- `Papers.arxiv_2609_38993.conflictGraph`,
  `Papers.arxiv_2609_38993.IsOddComponentPartition`,
  `Papers.arxiv_2609_38993.sub_one_le_ncard_of_isOddComponentPartition`,
  `Papers.arxiv_2609_38993.defensiveSilverCube_odd_eq_iff_exists_isOddComponentPartition`:
  conflict-graph characterization of `σ_2(Q_{2q-3}) = q` and the `q - 1` component lower bound.

## Source correspondence

- Proposition 4.3, Eq. (1) (L1265–1347):
  `attackedBlock_eq_openBlockCount_zero`, `ncard_attackedBlock_add_mul_defenderBlock`,
  `mul_ncard_defenderBlock_le`, `ncard_attackedBlock_eq`,
  `attackedBlock_eq_univ_of_defenderBlock_eq_empty`,
  `existsUnique_defenderBlock_eq_empty_of_exists`,
  `attackedBlock_eq_empty_of_ne_of_defenderBlock_eq_empty`,
  `ncard_defenderBlock_of_ne_of_defenderBlock_eq_empty`,
  `exists_pow_two_add_one_of_defenderBlock_eq_empty`,
  `exists_pos_pow_two_add_one_of_defenderBlock_eq_empty`,
  `odd_sizes_empty_defenderBlock_summary`.
- Non-converse `(8, 8, 16, 16, 16)` witness on `Q_7` (L1349–1354):
  `cubeSevenNonemptyBlocksPartition`, `isOddExtremalPartition_cubeSevenNonemptyBlocksPartition`,
  `cubeSevenNonemptyBlocksColoring`, `isDefensiveSilver_cubeSevenNonemptyBlocksColoring`.
- Corollary 4.4 and packing/Hoffman bound equivalence (L1356–1426):
  `ncard_openBlockCount_eq_zero_add_mul_ncard`,
  `mul_ncard_le_of_cliqueFree_of_isRegularOfDegree`,
  `ncard_le_div_of_cliqueFree_of_isRegularOfDegree`,
  `ncard_le_two_pow_div_add_one_of_cliqueFree_of_isRegularOfDegree`,
  `conflictGraph`, `IsOddComponentPartition`,
  `sub_one_le_ncard_of_isOddComponentPartition`,
  `defensiveSilverCube_odd_eq_iff_exists_isOddComponentPartition`.

## Formalization Notes

- In Proposition 4.3 (`arXiv:2609.38993v1`, line 1286), the empty-block divisibility
  conclusion is written `q = 2^u + 1` with `u ≥ 1`. At the boundary parameter `q = 2, d = 1`
  (`Q_1`), the proper `2`-colouring `cubeOneEmptyBlockColoring` is an extremal pair-defensive
  silver colouring (`σ_2(Q_1) = 2`) whose colour-`0` defender block on `oddParity 1` is empty,
  giving `q - 1 = 1 = 2^0`, i.e. `u = 0` (`cubeOne_empty_defenderBlock_u_eq_zero`). Accordingly,
  `exists_pow_two_add_one_of_defenderBlock_eq_empty` states the sharp conclusion `∃ u : ℕ,
  q = 2 ^ u + 1` for all `2 ≤ q`, and `exists_pos_pow_two_add_one_of_defenderBlock_eq_empty`
  records `1 ≤ u` for all `3 ≤ q`.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section InducedBlockPackingBound

/-- Double-counting hypercube edges between `evenParity d` and an arbitrary subset
`B ⊆ oddParity d`: summing `openBlockCount B x.1` over `x : evenParity d` equals `d * B.ncard`. -/
theorem sum_openBlockCount_evenParity {d : ℕ} (B : Set (oddParity d)) :
    ∑ x : evenParity d, openBlockCount B x.1 = d * B.ncard := by
  classical
  let Bfin : Finset (oddParity d) := Finset.univ.filter (· ∈ B)
  have hBcard : Bfin.card = B.ncard := by
    have hcoe : (Bfin : Set (oddParity d)) = B := by ext u; simp [Bfin]
    rw [← hcoe, Set.ncard_coe_finset]
  have hrow_x : ∀ x : evenParity d,
      openBlockCount B x.1 = ∑ u ∈ Bfin, if (hypercubeGraph d).Adj x.1 u.1 then 1 else 0 := by
    intro x
    rw [openBlockCount_eq_card_filter, ← Finset.card_filter]
    congr 1; ext u; simp [Bfin]
  have hrow_u : ∀ u : oddParity d,
      (∑ x : evenParity d, if (hypercubeGraph d).Adj x.1 u.1 then 1 else 0) = d := by
    intro u
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.filter fun x : evenParity d ↦ (hypercubeGraph d).Adj x.1 u.1).card =
        ((hypercubeGraph d).neighborFinset u.1).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
      · exact (mem_neighborFinset _ _ _).mpr ((Finset.mem_filter.mp hx).2).symm
      · have hadj : (hypercubeGraph d).Adj z u.1 := ((mem_neighborFinset _ _ _).mp hz).symm
        have hze : z ∈ evenParity d := by
          rcases (isBipartiteWith_evenParity_oddParity d).mem_of_adj hadj with
            ⟨hze, _⟩ | ⟨_, hue⟩
          · exact hze
          · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity d) hue u.2).elim
        exact ⟨⟨z, hze⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [hbij, card_neighborFinset_eq_degree, degree_hypercubeGraph]
  calc ∑ x : evenParity d, openBlockCount B x.1
      = ∑ x : evenParity d, ∑ u ∈ Bfin, if (hypercubeGraph d).Adj x.1 u.1 then 1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ hrow_x x
    _ = ∑ u ∈ Bfin, ∑ x : evenParity d, if (hypercubeGraph d).Adj x.1 u.1 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ _u ∈ Bfin, d := Finset.sum_congr rfl fun u _ ↦ hrow_u u
    _ = d * B.ncard := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hBcard]

/-- Bijection between a triangle-free `(q - 2)`-regular block `B ⊆ oddParity (2q - 3)` and the
set of even-parity vertices having a unique neighbour in `B`, sending each `b ∈ B` along its
defect coordinate `defectCoord hq hcf hreg b`. -/
noncomputable def defectSingletonEquiv {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) :
    B ≃ {x : evenParity (2 * q - 3) | openBlockCount B x.1 = 1} where
  toFun b :=
    ⟨⟨flipCoord (defectCoord hq hcf hreg b) b.1.1,
        mem_evenParity.mpr ((even_hammingDist_flipCoord_iff _ b.1.1).mpr
          (mem_oddParity.mp b.1.2))⟩, by
      change openBlockCount B (flipCoord (defectCoord hq hcf hreg b) b.1.1) = 1
      rw [openBlockCount_def]
      exact (ncard_adj_flipCoord_eq_one_iff_eq_defectCoord hq hcf hreg b _).mpr rfl⟩
  invFun x :=
    ⟨(openBlockCount_eq_one_iff.mp x.2).choose,
      (openBlockCount_eq_one_iff.mp x.2).choose_spec.1.1⟩
  left_inv b := by
    apply Subtype.ext
    have huniq := (openBlockCount_eq_one_iff.mp
      (show openBlockCount B (flipCoord (defectCoord hq hcf hreg b) b.1.1) = 1 from by
        rw [openBlockCount_def]
        exact (ncard_adj_flipCoord_eq_one_iff_eq_defectCoord hq hcf hreg b _).mpr rfl))
      |>.choose_spec.2
    exact (huniq b.1 ⟨b.2, (adj_flipCoord b.1.1 _).symm⟩).symm
  right_inv x := by
    set u := (openBlockCount_eq_one_iff.mp x.2).choose
    have hu := (openBlockCount_eq_one_iff.mp x.2).choose_spec.1
    let b : B := ⟨u, hu.1⟩
    obtain ⟨j, hj⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hu.2.symm
    change x.1.1 = flipCoord j b.1.1 at hj
    have hj_eq : j = defectCoord hq hcf hreg b := by
      rw [← ncard_adj_flipCoord_eq_one_iff_eq_defectCoord hq hcf hreg b j,
        ← hj, ← openBlockCount_def]
      exact x.2
    apply Subtype.ext (Subtype.ext ?_)
    change flipCoord (defectCoord hq hcf hreg b) b.1.1 = x.1.1
    rw [← hj_eq, hj]

/-- For any triangle-free `(q - 2)`-regular subset `B ⊆ oddParity (2q - 3)` (`2 ≤ q`), exactly
`B.ncard` vertices of `evenParity (2q - 3)` have `openBlockCount B x = 1`. -/
theorem ncard_openBlockCount_eq_one_of_cliqueFree_of_isRegularOfDegree {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) :
    {x : evenParity (2 * q - 3) | openBlockCount B x.1 = 1}.ncard = B.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (defectSingletonEquiv hq hcf hreg).symm]

/-- General double-counting identity for any triangle-free `(q - 2)`-regular induced block
`B ⊆ oddParity (2q - 3)` (`2 ≤ q`):
`|{x ∈ I : openBlockCount B x = 0}| + (q - 1) * |B| = 2 ^ (2 * q - 4)`. -/
theorem ncard_openBlockCount_eq_zero_add_mul_ncard {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) :
    {x : evenParity (2 * q - 3) | openBlockCount B x.1 = 0}.ncard + (q - 1) * B.ncard =
      2 ^ (2 * q - 4) := by
  classical
  have hd : 1 ≤ 2 * q - 3 := by omega
  have hle2 : ∀ x : evenParity (2 * q - 3), openBlockCount B x.1 ≤ 2 :=
    fun x ↦ (induce_halvedOddCube_cliqueFree_three_iff B).mp hcf x.1 x.2
  let F₀ : Finset (evenParity (2 * q - 3)) := Finset.univ.filter fun x ↦ openBlockCount B x.1 = 0
  let F₁ : Finset (evenParity (2 * q - 3)) := Finset.univ.filter fun x ↦ openBlockCount B x.1 = 1
  let F₂ : Finset (evenParity (2 * q - 3)) := Finset.univ.filter fun x ↦ openBlockCount B x.1 = 2
  have hF₀ : F₀.card = {x : evenParity (2 * q - 3) | openBlockCount B x.1 = 0}.ncard := by
    have hcoe : (F₀ : Set (evenParity (2 * q - 3))) = {x | openBlockCount B x.1 = 0} := by
      ext x; simp [F₀]
    rw [← hcoe, Set.ncard_coe_finset]
  have hF₁ : F₁.card = B.ncard := by
    have hcoe : (F₁ : Set (evenParity (2 * q - 3))) = {x | openBlockCount B x.1 = 1} := by
      ext x; simp [F₁]
    rw [← ncard_openBlockCount_eq_one_of_cliqueFree_of_isRegularOfDegree hq hcf hreg,
      ← hcoe, Set.ncard_coe_finset]
  have hd01 : Disjoint F₀ F₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hd012 : Disjoint (F₀ ∪ F₁) F₂ := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hunion : (F₀ ∪ F₁) ∪ F₂ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, F₀, F₁, F₂]
    have hx := hle2 x; omega
  have htot : F₀.card + F₁.card + F₂.card = 2 ^ (2 * q - 4) := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_evenParity hd] at hc
    have hexp : 2 * q - 3 - 1 = 2 * q - 4 := by omega
    rwa [hexp] at hc
  have hsum : F₁.card + 2 * F₂.card = (2 * q - 3) * B.ncard := by
    have hsplit := sum_openBlockCount_evenParity B
    rw [← hunion, Finset.sum_union hd012, Finset.sum_union hd01] at hsplit
    have hs0 : ∑ x ∈ F₀, openBlockCount B x.1 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hs1 : ∑ x ∈ F₁, openBlockCount B x.1 = F₁.card := by
      calc ∑ x ∈ F₁, openBlockCount B x.1
          = ∑ _x ∈ F₁, 1 := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = F₁.card := by simp
    have hs2 : ∑ x ∈ F₂, openBlockCount B x.1 = 2 * F₂.card := by
      calc ∑ x ∈ F₂, openBlockCount B x.1
          = ∑ _x ∈ F₂, 2 := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = 2 * F₂.card := by simp [mul_comm]
    rw [hs0, zero_add, hs1, hs2] at hsplit; exact hsplit
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hlin1 : (2 * (k + 2) - 3) * B.ncard = B.ncard + 2 * (k * B.ncard) := by
    change (2 * k + 1) * B.ncard = B.ncard + 2 * (k * B.ncard); ring
  have hlin2 : (k + 2 - 1) * B.ncard = B.ncard + k * B.ncard := by
    change (k + 1) * B.ncard = B.ncard + k * B.ncard; ring
  rw [← hF₀, hlin2]; omega

/-- Packing / spectral-ratio size bound in multiplicative form for any triangle-free
`(q - 2)`-regular induced subgraph `B` of `halvedOddCube (2q - 3)` (`2 ≤ q`):
`(q - 1) * B.ncard ≤ 2 ^ (2 * q - 4)`. -/
theorem mul_ncard_le_of_cliqueFree_of_isRegularOfDegree {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) :
    (q - 1) * B.ncard ≤ 2 ^ (2 * q - 4) := by
  have h := ncard_openBlockCount_eq_zero_add_mul_ncard hq hcf hreg; omega

/-- Arithmetic identity `2 ^ (2q - 3) / ((2q - 3) + 1) = 2 ^ (2q - 4) / (q - 1)` for `2 ≤ q`. -/
theorem two_pow_odd_div_add_one_eq {q : ℕ} (hq : 2 ≤ q) :
    2 ^ (2 * q - 3) / ((2 * q - 3) + 1) = 2 ^ (2 * q - 4) / (q - 1) := by
  have hpow : 2 ^ (2 * q - 3) = 2 * 2 ^ (2 * q - 4) := by
    have hexp : 2 * q - 3 = (2 * q - 4) + 1 := by omega
    rw [hexp, pow_succ, mul_comm]
  have hden : (2 * q - 3) + 1 = 2 * (q - 1) := by omega
  rw [hpow, hden, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

/-- Packing / spectral-ratio size bound in division form for any triangle-free
`(q - 2)`-regular induced subgraph `B` of `halvedOddCube (2q - 3)` (`2 ≤ q`):
`B.ncard ≤ 2 ^ (2 * q - 4) / (q - 1)` and `B.ncard ≤ 2 ^ (2 * q - 3) / ((2 * q - 3) + 1)`. -/
theorem ncard_le_div_of_cliqueFree_of_isRegularOfDegree {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) :
    B.ncard ≤ 2 ^ (2 * q - 4) / (q - 1) ∧
      B.ncard ≤ 2 ^ (2 * q - 3) / ((2 * q - 3) + 1) := by
  have hmul := mul_ncard_le_of_cliqueFree_of_isRegularOfDegree hq hcf hreg
  have hle : B.ncard ≤ 2 ^ (2 * q - 4) / (q - 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < q - 1)).mpr (by rwa [mul_comm])
  exact ⟨hle, by rwa [two_pow_odd_div_add_one_eq hq]⟩

/-- Dimension-form projection `B.ncard ≤ 2 ^ (2 * q - 3) / ((2 * q - 3) + 1)` of
`ncard_le_div_of_cliqueFree_of_isRegularOfDegree`. -/
theorem ncard_le_two_pow_div_add_one_of_cliqueFree_of_isRegularOfDegree {q : ℕ} (hq : 2 ≤ q)
    {B : Set (oddParity (2 * q - 3))}
    (hcf : ((halvedOddCube (2 * q - 3)).induce B).CliqueFree 3)
    (hreg : ((halvedOddCube (2 * q - 3)).induce B).IsRegularOfDegree (q - 2)) :
    B.ncard ≤ 2 ^ (2 * q - 3) / ((2 * q - 3) + 1) :=
  (ncard_le_div_of_cliqueFree_of_isRegularOfDegree hq hcf hreg).2

end InducedBlockPackingBound

section OddSizeIdentityAndEmptyBlocks

variable {α : Type*}

/-- In any pair-defensive silver colouring `c` of `Q_d`, the attacked colour block `A_i` consists
precisely of those `x : evenParity d` with `openBlockCount (defenderBlock c i) x.1 = 0`. -/
theorem attackedBlock_eq_openBlockCount_zero {d : ℕ} {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 c) (i : α) :
    attackedBlock c i =
      {x : evenParity d | openBlockCount (defenderBlock c i) x.1 = 0} := by
  ext x
  rw [mem_attackedBlock, Set.mem_ofPred, ← openProfileCount_apply,
    openProfileCount_eq_zero_iff_eq_self hc x.2 i, eq_comm]

private lemma cliqueFree_and_isRegularOfDegree_defenderBlock {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (i : α) :
    ((halvedOddCube (2 * q - 3)).induce (defenderBlock c i)).CliqueFree 3 ∧
      ((halvedOddCube (2 * q - 3)).induce (defenderBlock c i)).IsRegularOfDegree (q - 2) := by
  have hpart := isOddExtremalPartition_defenderBlock hq hα hc
  by_cases hne : (defenderBlock c i).Nonempty
  · exact ⟨hpart.cliqueFree hne, hpart.isRegularOfDegree hne⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨?_, fun z ↦ z.2.elim⟩
    rw [induce_halvedOddCube_cliqueFree_three_iff]
    intro x _
    rw [openBlockCount_empty]; omega

/-- Un-truncated colour-class size identity in an extremal `q`-colouring of `Q_{2q-3}` (`2 ≤ q`):
`|A_i| + (q - 1) * |B_i| = 2 ^ (2 * q - 4)`. -/
theorem ncard_attackedBlock_add_mul_defenderBlock {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (i : α) :
    (attackedBlock c i).ncard + (q - 1) * (defenderBlock c i).ncard = 2 ^ (2 * q - 4) := by
  obtain ⟨hcf, hreg⟩ := cliqueFree_and_isRegularOfDegree_defenderBlock hq hα hc i
  rw [attackedBlock_eq_openBlockCount_zero hc i]
  exact ncard_openBlockCount_eq_zero_add_mul_ncard hq hcf hreg

/-- Defender-block upper bound `(q - 1) * |B_i| ≤ 2 ^ (2 * q - 4)` in an extremal `q`-colouring
of `Q_{2q-3}` (`2 ≤ q`). -/
theorem mul_ncard_defenderBlock_le {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (i : α) :
    (q - 1) * (defenderBlock c i).ncard ≤ 2 ^ (2 * q - 4) := by
  have h := ncard_attackedBlock_add_mul_defenderBlock hq hα hc i; omega

/-- Attacked colour-class size formula `|A_i| = 2 ^ (2 * q - 4) - (q - 1) * |B_i|` in an extremal
`q`-colouring of `Q_{2q-3}` (`2 ≤ q`). -/
theorem ncard_attackedBlock_eq {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (i : α) :
    (attackedBlock c i).ncard = 2 ^ (2 * q - 4) - (q - 1) * (defenderBlock c i).ncard := by
  have h := ncard_attackedBlock_add_mul_defenderBlock hq hα hc i; omega

/-- If defender block `i₀` is empty in a pair-defensive silver colouring of `Q_d`, then every
attacked vertex receives colour `i₀` (`A_{i₀} = I`). -/
theorem attackedBlock_eq_univ_of_defenderBlock_eq_empty {d : ℕ} {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 c) {i₀ : α}
    (hi₀ : defenderBlock c i₀ = ∅) :
    attackedBlock c i₀ = Set.univ := by
  rw [attackedBlock_eq_openBlockCount_zero hc i₀, hi₀]; ext x; simp

/-- At most one defender block can be empty in a pair-defensive silver colouring of `Q_d`: if an
empty defender block exists, it is unique. -/
theorem existsUnique_defenderBlock_eq_empty_of_exists {d : ℕ} {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 c)
    (hemp : ∃ i : α, defenderBlock c i = ∅) :
    ∃! i : α, defenderBlock c i = ∅ := by
  obtain ⟨i₀, hi₀⟩ := hemp
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  let x₀ : evenParity d := ⟨fun _ ↦ false, by simp [mem_evenParity]⟩
  have h1 : x₀ ∈ attackedBlock c i₀ :=
    attackedBlock_eq_univ_of_defenderBlock_eq_empty hc hi₀ ▸ Set.mem_univ x₀
  have h2 : x₀ ∈ attackedBlock c j :=
    attackedBlock_eq_univ_of_defenderBlock_eq_empty hc hj ▸ Set.mem_univ x₀
  exact (mem_attackedBlock.mp h2).symm.trans (mem_attackedBlock.mp h1)

/-- If defender block `i₀` is empty in a pair-defensive silver colouring of `Q_d`, then every
other colour `j ≠ i₀` has empty attacked block `A_j = ∅` and nonempty defender block `B_j`. -/
theorem attackedBlock_eq_empty_of_ne_of_defenderBlock_eq_empty {d : ℕ} {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 c)
    {i₀ j : α} (hi₀ : defenderBlock c i₀ = ∅) (hj : j ≠ i₀) :
    attackedBlock c j = ∅ ∧ (defenderBlock c j).Nonempty := by
  have huniv := attackedBlock_eq_univ_of_defenderBlock_eq_empty hc hi₀
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_attackedBlock, Set.notMem_empty, iff_false]
    have hxi₀ : c x.1 = i₀ := mem_attackedBlock.mp (huniv ▸ Set.mem_univ x)
    exact fun h ↦ hj (h.symm.trans hxi₀)
  · rw [Set.nonempty_iff_ne_empty]
    intro hj_empty
    exact hj ((existsUnique_defenderBlock_eq_empty_of_exists hc ⟨i₀, hi₀⟩).unique hj_empty hi₀)

/-- If defender block `i₀` is empty in an extremal `q`-colouring of `Q_{2q-3}` (`2 ≤ q`), then
every colour `j ≠ i₀` satisfies `(q - 1) * |B_j| = 2 ^ (2 * q - 4)`,
`|B_j| = 2 ^ (2 * q - 4) / (q - 1)`, and `(q - 1) ∣ 2 ^ (2 * q - 4)`. -/
theorem ncard_defenderBlock_of_ne_of_defenderBlock_eq_empty {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {i₀ j : α} (hi₀ : defenderBlock c i₀ = ∅) (hj : j ≠ i₀) :
    (q - 1) * (defenderBlock c j).ncard = 2 ^ (2 * q - 4) ∧
      (defenderBlock c j).ncard = 2 ^ (2 * q - 4) / (q - 1) ∧
      (q - 1) ∣ 2 ^ (2 * q - 4) := by
  obtain ⟨hAempty, _⟩ := attackedBlock_eq_empty_of_ne_of_defenderBlock_eq_empty hc hi₀ hj
  have hmul : (q - 1) * (defenderBlock c j).ncard = 2 ^ (2 * q - 4) := by
    have h := ncard_attackedBlock_add_mul_defenderBlock hq hα hc j
    rw [hAempty, Set.ncard_empty, zero_add] at h; exact h
  have hdiv : (defenderBlock c j).ncard = 2 ^ (2 * q - 4) / (q - 1) := by
    rw [← hmul, Nat.mul_div_right _ (by omega : 0 < q - 1)]
  exact ⟨hmul, hdiv, ⟨(defenderBlock c j).ncard, hmul.symm⟩⟩

/-- Sharp dyadic divisibility consequence of an empty defender block for all `2 ≤ q`: if some
defender block of an extremal `q`-colouring of `Q_{2q-3}` is empty, then `q = 2 ^ u + 1` for
some `u : ℕ`. -/
theorem exists_pow_two_add_one_of_defenderBlock_eq_empty {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (hemp : ∃ i : α, defenderBlock c i = ∅) :
    ∃ u : ℕ, q = 2 ^ u + 1 := by
  obtain ⟨i₀, hi₀⟩ := hemp
  have _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := exists_ne i₀
  obtain ⟨_, _, hdvd⟩ := ncard_defenderBlock_of_ne_of_defenderBlock_eq_empty hq hα hc hi₀ hj
  obtain ⟨u, _, hqu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨u, by omega⟩

/-- For `3 ≤ q`, if some defender block of an extremal `q`-colouring of `Q_{2q-3}` is empty,
then `q = 2 ^ u + 1` for some `u ≥ 1`. -/
theorem exists_pos_pow_two_add_one_of_defenderBlock_eq_empty {q : ℕ} (hq : 3 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (hemp : ∃ i : α, defenderBlock c i = ∅) :
    ∃ u : ℕ, 1 ≤ u ∧ q = 2 ^ u + 1 := by
  obtain ⟨u, hqu⟩ :=
    exists_pow_two_add_one_of_defenderBlock_eq_empty (by omega : 2 ≤ q) hα hc hemp
  have hu : 1 ≤ u := by
    by_contra hlt
    have hu0 : u = 0 := by omega
    subst hu0; omega
  exact ⟨u, hu, hqu⟩

/-- Combined summary of the empty-defender-block structure in an extremal `q`-colouring of
`Q_{2q-3}` (`2 ≤ q`). -/
theorem odd_sizes_empty_defenderBlock_summary {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (hemp : ∃ i : α, defenderBlock c i = ∅) :
    (∃ u : ℕ, q = 2 ^ u + 1) ∧
      (3 ≤ q → ∃ u : ℕ, 1 ≤ u ∧ q = 2 ^ u + 1) ∧
      (∃! i : α, defenderBlock c i = ∅) ∧
      ∀ j : α, (defenderBlock c j).Nonempty →
        (defenderBlock c j).ncard = 2 ^ (2 * q - 4) / (q - 1) ∧
          attackedBlock c j = ∅ := by
  refine ⟨exists_pow_two_add_one_of_defenderBlock_eq_empty hq hα hc hemp,
    fun hq3 ↦ exists_pos_pow_two_add_one_of_defenderBlock_eq_empty hq3 hα hc hemp,
    existsUnique_defenderBlock_eq_empty_of_exists hc hemp, ?_⟩
  obtain ⟨i₀, hi₀⟩ := hemp
  intro j hjne
  have hj : j ≠ i₀ := fun h ↦ Set.not_nonempty_empty (hi₀ ▸ h ▸ hjne)
  exact ⟨(ncard_defenderBlock_of_ne_of_defenderBlock_eq_empty hq hα hc hi₀ hj).2.1,
    (attackedBlock_eq_empty_of_ne_of_defenderBlock_eq_empty hc hi₀ hj).1⟩

end OddSizeIdentityAndEmptyBlocks

section CubeOneBoundaryCounterexample

/-- Proper `2`-colouring of `Q_1` (`q = 2, 2q - 3 = 1`) assigning `0` to `![false]` and `1` to
`![true]`. -/
def cubeOneEmptyBlockColoring (v : Fin 1 → Bool) : Fin 2 :=
  if v 0 then 1 else 0

theorem cubeOneEmptyBlockColoring_def :
    cubeOneEmptyBlockColoring = fun v : Fin 1 → Bool ↦ if v 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem cubeOneEmptyBlockColoring_apply (v : Fin 1 → Bool) :
    cubeOneEmptyBlockColoring v = if v 0 then 1 else 0 := by rfl

/-- Boundary witness on `Q_1` (`q = 2, d = 2q - 3 = 1`): `cubeOneEmptyBlockColoring` is an
extremal pair-defensive `2`-colouring (`σ_2(Q_1) = 2`) with `defenderBlock ... 0 = ∅`, forcing
`q = 2 ^ 0 + 1` (`u = 0`) rather than `u ≥ 1`. -/
theorem cubeOne_empty_defenderBlock_u_eq_zero :
    IsDefensiveSilver (hypercubeGraph (2 * 2 - 3)) (evenParity (2 * 2 - 3)) 2
        cubeOneEmptyBlockColoring ∧
      Fintype.card (Fin 2) = 2 ∧
      defensiveSilverCube (2 * 2 - 3) 2 = 2 ∧
      defenderBlock cubeOneEmptyBlockColoring 0 = ∅ ∧
      ((2 : ℕ) = 2 ^ 0 + 1 ∧ ¬ ∃ u : ℕ, 1 ≤ u ∧ (2 : ℕ) = 2 ^ u + 1) := by
  have hc : IsDefensiveSilver (hypercubeGraph 1) (evenParity 1) 2 cubeOneEmptyBlockColoring := by
    refine ⟨hypercubeGraph_isIndepSet_evenParity 1, ?_, ?_, ?_⟩
    · intro v w hadj
      rw [hypercubeGraph_adj_iff_hammingDist_eq_one] at hadj
      revert v w hadj; decide
    · intro i; fin_cases i
      · exact ⟨fun _ ↦ false, by decide⟩
      · exact ⟨fun _ ↦ true, by decide⟩
    · intro i; rw [setDefends_iff_ncard_hall]; intro S hSI _
      by_cases hS : S = ∅
      · subst hS; simp
      · obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have heven_eq : ∀ y : Fin 1 → Bool, y ∈ evenParity 1 → y = (fun _ ↦ false) := by
          intro y hy; rw [mem_evenParity] at hy; ext j; fin_cases j; revert y hy; decide
        have hS_eq : S = {fun _ : Fin 1 ↦ false} := by
          ext y; simp only [Finset.mem_singleton]
          exact ⟨fun hy ↦ heven_eq y (hSI hy), fun hy ↦ hy ▸ heven_eq x (hSI hxS) ▸ hxS⟩
        subst hS_eq; rw [Finset.card_singleton]; fin_cases i
        · refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨fun _ ↦ false, ?_, by simp⟩
          rw [Finset.coe_singleton, setClosedNeighborSet_singleton]
          exact self_mem_closedNeighborSet _ _
        · refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨fun _ ↦ true, ?_, by simp⟩
          rw [Finset.coe_singleton, setClosedNeighborSet_singleton, mem_closedNeighborSet]
          right; rw [hypercubeGraph_adj_iff_hammingDist_eq_one]; decide
  have hσ : defensiveSilverCube 1 2 = 2 :=
    le_antisymm (defensiveSilverCube_le_pair_bound (by decide : 1 ≤ 1) (by decide : 2 ≤ 2))
      (two_le_defensiveSilverCube (by decide : 1 ≤ 1))
  have hemp : defenderBlock cubeOneEmptyBlockColoring 0 = ∅ := by
    ext u
    simp only [mem_defenderBlock, cubeOneEmptyBlockColoring_apply, Set.notMem_empty, iff_false]
    have hu : Odd (hammingDist u.1 (fun _ ↦ false)) := mem_oddParity.mp u.2
    generalize u.1 = v at hu ⊢; revert v hu; decide
  refine ⟨hc, Fintype.card_fin 2, hσ, hemp, rfl, ?_⟩
  rintro ⟨u, hu, heq⟩
  have hpow : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hu; omega

end CubeOneBoundaryCounterexample

section CubeSevenNonemptyBlocksWitness

/-- Folded `5`-colour assignment on `oddParity 7` via `(v_1 ⊕ v_2, v_3 ⊕ v_4, v_5 ⊕ v_6)`:
`(0,0,0) ↦ 0`, `(1,1,1) ↦ 1`, and the three antipodal pairs of `Q_3` map to `2, 3, 4`. -/
def cubeSevenOddColor (v : Fin 7 → Bool) : Fin 5 :=
  let b₁ := bne (v 1) (v 2)
  let b₂ := bne (v 3) (v 4)
  let b₃ := bne (v 5) (v 6)
  if !b₁ && !b₂ && !b₃ then 0
  else if b₁ && b₂ && b₃ then 1
  else if b₁ == b₂ then 2
  else if b₁ == b₃ then 3
  else 4

theorem cubeSevenOddColor_def :
    cubeSevenOddColor = fun v : Fin 7 → Bool ↦
      let b₁ := bne (v 1) (v 2)
      let b₂ := bne (v 3) (v 4)
      let b₃ := bne (v 5) (v 6)
      if !b₁ && !b₂ && !b₃ then 0
      else if b₁ && b₂ && b₃ then 1
      else if b₁ == b₂ then 2
      else if b₁ == b₃ then 3
      else 4 := by rfl

@[simp, grind =]
theorem cubeSevenOddColor_apply (v : Fin 7 → Bool) :
    cubeSevenOddColor v =
      (let b₁ := bne (v 1) (v 2)
       let b₂ := bne (v 3) (v 4)
       let b₃ := bne (v 5) (v 6)
       if !b₁ && !b₂ && !b₃ then 0
       else if b₁ && b₂ && b₃ then 1
       else if b₁ == b₂ then 2
       else if b₁ == b₃ then 3
       else 4) := by rfl

/-- Explicit `(8, 8, 16, 16, 16)` defender partition of `oddParity 7` (`q = 5, d = 7`). -/
def cubeSevenNonemptyBlocksPartition (i : Fin 5) : Set (oddParity 7) :=
  {u | cubeSevenOddColor u.1 = i}

theorem cubeSevenNonemptyBlocksPartition_def (i : Fin 5) :
    cubeSevenNonemptyBlocksPartition i = {u : oddParity 7 | cubeSevenOddColor u.1 = i} := by rfl

@[simp, grind =]
theorem mem_cubeSevenNonemptyBlocksPartition {i : Fin 5} {u : oddParity 7} :
    u ∈ cubeSevenNonemptyBlocksPartition i ↔ cubeSevenOddColor u.1 = i := by rfl

/-- Explicit extremal `5`-colouring of `Q_7` (`q = 5 = 2^2 + 1`) whose five defender blocks have
cardinalities `8, 8, 16, 16, 16`. -/
def cubeSevenNonemptyBlocksColoring (v : Fin 7 → Bool) : Fin 5 :=
  if Even (hammingDist v (fun _ ↦ false)) then
    let b₁ := bne (v 1) (v 2)
    let b₂ := bne (v 3) (v 4)
    let b₃ := bne (v 5) (v 6)
    if (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) ≤ 1 then 1 else 0
  else
    cubeSevenOddColor v

theorem cubeSevenNonemptyBlocksColoring_def :
    cubeSevenNonemptyBlocksColoring = fun v : Fin 7 → Bool ↦
      if Even (hammingDist v (fun _ ↦ false)) then
        let b₁ := bne (v 1) (v 2)
        let b₂ := bne (v 3) (v 4)
        let b₃ := bne (v 5) (v 6)
        if (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) ≤ 1 then 1 else 0
      else
        cubeSevenOddColor v := by rfl

@[simp, grind =]
theorem cubeSevenNonemptyBlocksColoring_apply (v : Fin 7 → Bool) :
    cubeSevenNonemptyBlocksColoring v =
      if Even (hammingDist v (fun _ ↦ false)) then
        let b₁ := bne (v 1) (v 2)
        let b₂ := bne (v 3) (v 4)
        let b₃ := bne (v 5) (v 6)
        if (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) ≤ 1 then 1 else 0
      else
        cubeSevenOddColor v := by rfl

theorem defenderBlock_cubeSevenNonemptyBlocksColoring :
    defenderBlock cubeSevenNonemptyBlocksColoring = cubeSevenNonemptyBlocksPartition := by
  ext i u
  have hnot_even : ¬ Even (hammingDist u.1 (fun _ ↦ false)) :=
    Nat.not_even_iff_odd.mpr (mem_oddParity.mp u.2)
  simp [hnot_even]

private def isCubeSevenMatchedPair (j ℓ : Fin 7) : Bool :=
  (j == 1 && ℓ == 2) || (j == 2 && ℓ == 1) ||
  (j == 3 && ℓ == 4) || (j == 4 && ℓ == 3) ||
  (j == 5 && ℓ == 6) || (j == 6 && ℓ == 5)

private lemma flipCoord_flipCoord_apply_eq_xor {d : ℕ} (w : Fin d → Bool) (x y : Fin d)
    (hxy : x ≠ y) (k : Fin d) :
    flipCoord y (flipCoord x w) k = xor (w k) (k == x || k == y) := by
  by_cases hky : k = y
  · subst hky
    rw [flipCoord_apply_self, @flipCoord_apply_ne d x k hxy.symm,
      show (k == x || k == k) = true by simp]
    cases w k <;> rfl
  · by_cases hkx : k = x
    · subst hkx
      rw [@flipCoord_apply_ne d y k hky, flipCoord_apply_self,
        show (k == k || k == y) = true by simp]
      cases w k <;> rfl
    · rw [@flipCoord_apply_ne d y k hky, @flipCoord_apply_ne d x k hkx,
        show (k == x || k == y) = false by
          simp [beq_eq_false_iff_ne.mpr hkx, beq_eq_false_iff_ne.mpr hky]]
      cases w k <;> rfl

private lemma flipCoord_apply_eq_xor {d : ℕ} (w : Fin d → Bool) (j k : Fin d) :
    flipCoord j w k = xor (w k) (k == j) := by
  by_cases hkj : k = j
  · subst hkj; rw [flipCoord_apply_self]; simp
  · rw [@flipCoord_apply_ne d j k hkj, beq_eq_false_iff_ne.mpr hkj]; cases w k <;> rfl

private lemma cubeSevenOddColor_flipCoord_flipCoord_eq_iff (v : Fin 7 → Bool) (j ℓ : Fin 7)
    (hjℓ : j ≠ ℓ) :
    cubeSevenOddColor (flipCoord ℓ (flipCoord j v)) = cubeSevenOddColor v ↔
      isCubeSevenMatchedPair j ℓ = true := by
  let f : Bool → Bool → Bool → Fin 5 := fun b₁ b₂ b₃ ↦
    if !b₁ && !b₂ && !b₃ then 0 else if b₁ && b₂ && b₃ then 1
    else if b₁ == b₂ then 2 else if b₁ == b₃ then 3 else 4
  let dbit : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Bool := fun a b x y ↦
    bne (a == x || a == y) (b == x || b == y)
  have hcheck : ∀ (b₁ b₂ b₃ : Bool) (x y : Fin 7), x ≠ y →
      (f (bne b₁ (dbit 1 2 x y)) (bne b₂ (dbit 3 4 x y)) (bne b₃ (dbit 5 6 x y)) =
        f b₁ b₂ b₃ ↔ isCubeSevenMatchedPair x y = true) := by decide
  have hb : ∀ (a b : Fin 7),
      bne (flipCoord ℓ (flipCoord j v) a) (flipCoord ℓ (flipCoord j v) b) =
        bne (bne (v a) (v b)) (dbit a b j ℓ) := by
    intro a b
    rw [flipCoord_flipCoord_apply_eq_xor v j ℓ hjℓ a,
      flipCoord_flipCoord_apply_eq_xor v j ℓ hjℓ b]
    have hbool : ∀ (u₁ u₂ p q : Bool),
        bne (xor u₁ p) (xor u₂ q) = bne (bne u₁ u₂) (bne p q) := by decide
    exact hbool (v a) (v b) (a == j || a == ℓ) (b == j || b == ℓ)
  change f (bne (flipCoord ℓ (flipCoord j v) 1) (flipCoord ℓ (flipCoord j v) 2))
      (bne (flipCoord ℓ (flipCoord j v) 3) (flipCoord ℓ (flipCoord j v) 4))
      (bne (flipCoord ℓ (flipCoord j v) 5) (flipCoord ℓ (flipCoord j v) 6)) =
    f (bne (v 1) (v 2)) (bne (v 3) (v 4)) (bne (v 5) (v 6)) ↔ _
  rw [hb 1 2, hb 3 4, hb 5 6]
  exact hcheck _ _ _ j ℓ hjℓ

/-- `cubeSevenNonemptyBlocksPartition` is an odd extremal partition for `q = 5` (`d = 7`). -/
theorem isOddExtremalPartition_cubeSevenNonemptyBlocksPartition :
    IsOddExtremalPartition 5 cubeSevenNonemptyBlocksPartition := by
  rw [isOddExtremalPartition_iff]
  refine ⟨?_, fun i _ ↦ ?_⟩
  · rw [← defenderBlock_cubeSevenNonemptyBlocksColoring]
    exact isOrderedNearPartition_defenderBlock cubeSevenNonemptyBlocksColoring
  · let M : SimpleGraph (Fin 7) :=
      { Adj := fun j ℓ ↦ isCubeSevenMatchedPair j ℓ = true
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ }
    have hlink_eq : ∀ z : cubeSevenNonemptyBlocksPartition i,
        linkGraph (cubeSevenNonemptyBlocksPartition i) z.1 = M := by
      intro z; ext j ℓ; rw [linkGraph_adj]
      have hz_col : cubeSevenOddColor z.1.1 = i := mem_cubeSevenNonemptyBlocksPartition.mp z.2
      have hmem_iff : (flipPairOdd j ℓ z.1 ∈ cubeSevenNonemptyBlocksPartition i) ↔
          cubeSevenOddColor (flipCoord ℓ (flipCoord j z.1.1)) = cubeSevenOddColor z.1.1 := by
        rw [mem_cubeSevenNonemptyBlocksPartition, coe_flipPairOdd, hz_col]
      rw [hmem_iff]
      by_cases hjℓ : j = ℓ
      · subst hjℓ
        have hfalse : isCubeSevenMatchedPair j j = false :=
          (by decide : ∀ x : Fin 7, isCubeSevenMatchedPair x x = false) j
        simp [M, hfalse]
      · rw [cubeSevenOddColor_flipCoord_flipCoord_eq_iff z.1.1 j ℓ hjℓ]; simp [M, hjℓ]
    have hreg :
        ((halvedOddCube 7).induce (cubeSevenNonemptyBlocksPartition i)).IsRegularOfDegree 3 := by
      intro z
      rw [← card_linkGraph_edgeSet_eq_degree, hlink_eq z]
      let E : Finset (Sym2 (Fin 7)) := {s(1, 2), s(3, 4), s(5, 6)}
      have hE : (E : Set (Sym2 (Fin 7))) = M.edgeSet := by
        ext e; induction e using Sym2.ind with | _ j ℓ =>
          change s(j, ℓ) ∈ (E : Set (Sym2 (Fin 7))) ↔ isCubeSevenMatchedPair j ℓ = true
          simp only [Finset.mem_coe, E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          revert j ℓ; decide
      rw [Nat.card_coe_set_eq, ← hE, Set.ncard_coe_finset]; decide
    refine ⟨?_, hreg⟩
    intro t ht; rw [is3Clique_iff] at ht
    obtain ⟨b, u, v, hbu, hbv, huv, _⟩ := ht
    obtain ⟨j₁, ℓ₁, hjℓ₁, hu_eq⟩ :=
      hammingDist_eq_two_iff_exists_flipCoord.mp ((halvedOddCube_adj b.1 u.1).mp hbu)
    obtain ⟨j₂, ℓ₂, hjℓ₂, hv_eq⟩ :=
      hammingDist_eq_two_iff_exists_flipCoord.mp ((halvedOddCube_adj b.1 v.1).mp hbv)
    have hm₁ : isCubeSevenMatchedPair j₁ ℓ₁ = true := by
      rw [← cubeSevenOddColor_flipCoord_flipCoord_eq_iff b.1.1 j₁ ℓ₁ hjℓ₁, ← hu_eq,
        mem_cubeSevenNonemptyBlocksPartition.mp u.2, mem_cubeSevenNonemptyBlocksPartition.mp b.2]
    have hm₂ : isCubeSevenMatchedPair j₂ ℓ₂ = true := by
      rw [← cubeSevenOddColor_flipCoord_flipCoord_eq_iff b.1.1 j₂ ℓ₂ hjℓ₂, ← hv_eq,
        mem_cubeSevenNonemptyBlocksPartition.mp v.2, mem_cubeSevenNonemptyBlocksPartition.mp b.2]
    have hno : ∀ (x₁ y₁ x₂ y₂ : Fin 7),
        isCubeSevenMatchedPair x₁ y₁ = true → isCubeSevenMatchedPair x₂ y₂ = true →
        (Finset.univ.filter fun k : Fin 7 ↦
          bne (k == x₁ || k == y₁) (k == x₂ || k == y₂) = true).card ≠ 2 := by decide
    have hcard_eq : hammingDist u.1.1 v.1.1 =
        (Finset.univ.filter fun k : Fin 7 ↦
          bne (k == j₁ || k == ℓ₁) (k == j₂ || k == ℓ₂) = true).card := by
      rw [hu_eq, hv_eq, hammingDist]; congr 1; ext k
      rw [Finset.mem_filter, Finset.mem_filter,
        flipCoord_flipCoord_apply_eq_xor b.1.1 j₁ ℓ₁ hjℓ₁ k,
        flipCoord_flipCoord_apply_eq_xor b.1.1 j₂ ℓ₂ hjℓ₂ k]
      simp only [Finset.mem_univ, true_and]
      cases b.1.1 k <;> cases (k == j₁ || k == ℓ₁) <;> cases (k == j₂ || k == ℓ₂) <;> decide
    exact hno j₁ ℓ₁ j₂ ℓ₂ hm₁ hm₂ (hcard_eq.symm.trans ((halvedOddCube_adj u.1 v.1).mp huv))

theorem extendOddPartition_cubeSevenNonemptyBlocksPartition :
    extendOddPartition (by decide : 2 ≤ 5) (Fintype.card_fin 5)
      cubeSevenNonemptyBlocksPartition isOddExtremalPartition_cubeSevenNonemptyBlocksPartition =
      cubeSevenNonemptyBlocksColoring := by
  funext v
  by_cases hv : v ∈ evenParity 7
  · rw [extendOddPartition_eq_iff_of_mem_evenParity (by decide : 2 ≤ 5) (Fintype.card_fin 5)
      isOddExtremalPartition_cubeSevenNonemptyBlocksPartition hv, openBlockCount_eq_zero_iff]
    have hve : Even (hammingDist v (fun _ ↦ false)) := mem_evenParity.mp hv
    intro u hu hadj
    obtain ⟨j, hj⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
    change u.1 = flipCoord j v at hj
    have hcol : cubeSevenOddColor (flipCoord j v) = cubeSevenNonemptyBlocksColoring v := by
      rw [← hj]; exact mem_cubeSevenNonemptyBlocksPartition.mp hu
    simp only [cubeSevenNonemptyBlocksColoring_apply, hve, ↓reduceIte] at hcol
    let fOdd : Bool → Bool → Bool → Fin 5 := fun b₁ b₂ b₃ ↦
      if !b₁ && !b₂ && !b₃ then 0 else if b₁ && b₂ && b₃ then 1
      else if b₁ == b₂ then 2 else if b₁ == b₃ then 3 else 4
    let fEven : Bool → Bool → Bool → Fin 5 := fun b₁ b₂ b₃ ↦
      if (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) ≤ 1 then 1 else 0
    have hmiss : ∀ (b₁ b₂ b₃ : Bool) (x : Fin 7),
        fOdd (bne b₁ (x == 1 || x == 2)) (bne b₂ (x == 3 || x == 4))
          (bne b₃ (x == 5 || x == 6)) ≠ fEven b₁ b₂ b₃ := by decide
    have hs : ∀ (a b : Fin 7), a ≠ b →
        bne (flipCoord j v a) (flipCoord j v b) = bne (bne (v a) (v b)) (j == a || j == b) := by
      intro a b hab
      rw [flipCoord_apply_eq_xor v j a, flipCoord_apply_eq_xor v j b]
      have hbool : ∀ (u₁ u₂ p₁ p₂ : Bool),
          bne (xor u₁ p₁) (xor u₂ p₂) = bne (bne u₁ u₂) (bne p₁ p₂) := by decide
      rw [hbool]; congr 1
      by_cases hja : a = j
      · have hjne : b ≠ j := fun h ↦ hab (hja.trans h.symm)
        simp [hja, beq_eq_false_iff_ne.mpr hjne, beq_eq_false_iff_ne.mpr hjne.symm]
      · by_cases hjb : b = j
        · simp [hjb, beq_eq_false_iff_ne.mpr hja, beq_eq_false_iff_ne.mpr (Ne.symm hja)]
        · rw [beq_eq_false_iff_ne.mpr hja, beq_eq_false_iff_ne.mpr hjb,
            beq_eq_false_iff_ne.mpr (Ne.symm hja), beq_eq_false_iff_ne.mpr (Ne.symm hjb)]
          rfl
    change fOdd (bne (flipCoord j v 1) (flipCoord j v 2))
        (bne (flipCoord j v 3) (flipCoord j v 4))
        (bne (flipCoord j v 5) (flipCoord j v 6)) =
      fEven (bne (v 1) (v 2)) (bne (v 3) (v 4)) (bne (v 5) (v 6)) at hcol
    rw [hs 1 2 (by decide), hs 3 4 (by decide), hs 5 6 (by decide)] at hcol
    exact hmiss _ _ _ j hcol
  · have hvo : v ∈ oddParity 7 := by simpa [oddParity_eq_compl_evenParity] using hv
    rw [extendOddPartition_eq_iff_of_mem_oddParity (by decide : 2 ≤ 5) (Fintype.card_fin 5)
      isOddExtremalPartition_cubeSevenNonemptyBlocksPartition hvo,
      ← defenderBlock_cubeSevenNonemptyBlocksColoring, mem_defenderBlock]

/-- Non-converse witness on `Q_7` (`q = 5 = 2^2 + 1`): `cubeSevenNonemptyBlocksColoring` is an
extremal pair-defensive `5`-colouring whose five defender blocks have sizes `8, 8, 16, 16, 16`
and are all nonempty. -/
theorem isDefensiveSilver_cubeSevenNonemptyBlocksColoring :
    IsDefensiveSilver (hypercubeGraph 7) (evenParity 7) 2 cubeSevenNonemptyBlocksColoring ∧
      (defenderBlock cubeSevenNonemptyBlocksColoring 0).ncard = 8 ∧
      (defenderBlock cubeSevenNonemptyBlocksColoring 1).ncard = 8 ∧
      (defenderBlock cubeSevenNonemptyBlocksColoring 2).ncard = 16 ∧
      (defenderBlock cubeSevenNonemptyBlocksColoring 3).ncard = 16 ∧
      (defenderBlock cubeSevenNonemptyBlocksColoring 4).ncard = 16 ∧
      ∀ i : Fin 5, (defenderBlock cubeSevenNonemptyBlocksColoring i).Nonempty := by
  have hc : IsDefensiveSilver (hypercubeGraph 7) (evenParity 7) 2
      cubeSevenNonemptyBlocksColoring := by
    rw [← extendOddPartition_cubeSevenNonemptyBlocksPartition]
    exact isDefensiveSilver_extendOddPartition (by decide : 2 ≤ 5) (Fintype.card_fin 5)
      isOddExtremalPartition_cubeSevenNonemptyBlocksPartition
  have hcard : ∀ i : Fin 5, (defenderBlock cubeSevenNonemptyBlocksColoring i).ncard =
      (Finset.univ.filter fun u : Fin 7 → Bool ↦
        Odd (hammingDist u (fun _ ↦ false)) ∧ cubeSevenOddColor u = i).card := by
    intro i; rw [defenderBlock_cubeSevenNonemptyBlocksColoring]
    let F := Finset.univ.filter fun u : Fin 7 → Bool ↦
      Odd (hammingDist u (fun _ ↦ false)) ∧ cubeSevenOddColor u = i
    have himg : Subtype.val '' cubeSevenNonemptyBlocksPartition i = (F : Set (Fin 7 → Bool)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ ⟨mem_oddParity.mp u.2,
          mem_cubeSevenNonemptyBlocksPartition.mp hu⟩,
        fun ⟨hodd, heq⟩ ↦ ⟨⟨v, mem_oddParity.mpr hodd⟩,
          mem_cubeSevenNonemptyBlocksPartition.mpr heq, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, himg, Set.ncard_coe_finset]
  have hc0 : (defenderBlock cubeSevenNonemptyBlocksColoring 0).ncard = 8 := by rw [hcard 0]; decide
  have hc1 : (defenderBlock cubeSevenNonemptyBlocksColoring 1).ncard = 8 := by rw [hcard 1]; decide
  have hc2 : (defenderBlock cubeSevenNonemptyBlocksColoring 2).ncard = 16 := by rw [hcard 2]; decide
  have hc3 : (defenderBlock cubeSevenNonemptyBlocksColoring 3).ncard = 16 := by rw [hcard 3]; decide
  have hc4 : (defenderBlock cubeSevenNonemptyBlocksColoring 4).ncard = 16 := by rw [hcard 4]; decide
  refine ⟨hc, hc0, hc1, hc2, hc3, hc4, fun i ↦ ?_⟩
  rw [← Set.ncard_pos (Set.toFinite _)]
  fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4]

end CubeSevenNonemptyBlocksWitness

section ConflictGraphFormulation

/-- The conflict graph of a family `P` of subsets of `oddParity d`: two distinct subsets in `P`
are adjacent if there is an edge of `halvedOddCube d` between them. -/
def conflictGraph {d : ℕ} (P : Set (Set (oddParity d))) : SimpleGraph P where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, (halvedOddCube d).Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem conflictGraph_def {d : ℕ} (P : Set (Set (oddParity d))) :
    conflictGraph P =
      { Adj := fun C₁ C₂ ↦ C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, (halvedOddCube d).Adj u v
        symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =]
theorem conflictGraph_adj {d : ℕ} {P : Set (Set (oddParity d))} (C₁ C₂ : P) :
    (conflictGraph P).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.1, ∃ v ∈ C₂.1, (halvedOddCube d).Adj u v := by rfl

/-- A partition `P` of `oddParity (2q - 3)` into connected induced triangle-free
`(q - 2)`-regular subgraphs of `halvedOddCube (2q - 3)`. -/
def IsOddComponentPartition (q : ℕ) (P : Set (Set (oddParity (2 * q - 3)))) : Prop :=
  Setoid.IsPartition P ∧
    ∀ C ∈ P,
      ((halvedOddCube (2 * q - 3)).induce C).Connected ∧
        ((halvedOddCube (2 * q - 3)).induce C).CliqueFree 3 ∧
        ((halvedOddCube (2 * q - 3)).induce C).IsRegularOfDegree (q - 2)

theorem isOddComponentPartition_def (q : ℕ) (P : Set (Set (oddParity (2 * q - 3)))) :
    IsOddComponentPartition q P =
      (Setoid.IsPartition P ∧
        ∀ C ∈ P,
          ((halvedOddCube (2 * q - 3)).induce C).Connected ∧
            ((halvedOddCube (2 * q - 3)).induce C).CliqueFree 3 ∧
            ((halvedOddCube (2 * q - 3)).induce C).IsRegularOfDegree (q - 2)) := by rfl

@[simp, grind =]
theorem isOddComponentPartition_iff (q : ℕ) (P : Set (Set (oddParity (2 * q - 3)))) :
    IsOddComponentPartition q P ↔
      Setoid.IsPartition P ∧
        ∀ C ∈ P,
          ((halvedOddCube (2 * q - 3)).induce C).Connected ∧
            ((halvedOddCube (2 * q - 3)).induce C).CliqueFree 3 ∧
            ((halvedOddCube (2 * q - 3)).induce C).IsRegularOfDegree (q - 2) := by rfl

/-- Every odd component partition `P` of `oddParity (2q - 3)` (`2 ≤ q`) has at least `q - 1`
components. -/
theorem sub_one_le_ncard_of_isOddComponentPartition {q : ℕ} (hq : 2 ≤ q)
    {P : Set (Set (oddParity (2 * q - 3)))} (hP : IsOddComponentPartition q P) :
    q - 1 ≤ P.ncard := by
  classical
  have hd : 1 ≤ 2 * q - 3 := by omega
  let Pfin : Finset (Set (oddParity (2 * q - 3))) := (Set.toFinite P).toFinset
  have hPcard : Pfin.card = P.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let partOf : oddParity (2 * q - 3) → Set (oddParity (2 * q - 3)) := fun u ↦ (hP.1.2 u).choose
  have hpartOf_mem : ∀ u, partOf u ∈ Pfin := fun u ↦
    (Set.Finite.mem_toFinset _).mpr (hP.1.2 u).choose_spec.1.1
  have hpartOf_iff : ∀ u, ∀ C ∈ Pfin, partOf u = C ↔ u ∈ C := fun u C hC ↦
    ⟨fun h ↦ h ▸ (hP.1.2 u).choose_spec.1.2,
      fun huC ↦ ((hP.1.2 u).choose_spec.2 C ⟨(Set.Finite.mem_toFinset _).mp hC, huC⟩).symm⟩
  have hsum_card : ∑ C ∈ Pfin, C.ncard = 2 ^ (2 * q - 4) := by
    have hfib : ∀ C ∈ Pfin,
        C.ncard = (Finset.univ.filter fun u : oddParity (2 * q - 3) ↦ partOf u = C).card := by
      intro C hC
      have hcoe : ((Finset.univ.filter fun u : oddParity (2 * q - 3) ↦
          partOf u = C : Finset _) : Set (oddParity (2 * q - 3))) = C := by
        ext u; simp [hpartOf_iff u C hC]
      rw [← Set.ncard_coe_finset, hcoe]
    rw [Finset.sum_congr rfl hfib,
      (Finset.card_eq_sum_card_fiberwise (f := partOf) (t := Pfin) fun u _ ↦ hpartOf_mem u).symm,
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_oddParity hd]
    have hexp : 2 * q - 3 - 1 = 2 * q - 4 := by omega
    rw [hexp]
  have hmul : (q - 1) * 2 ^ (2 * q - 4) ≤ P.ncard * 2 ^ (2 * q - 4) := by
    calc (q - 1) * 2 ^ (2 * q - 4)
        = (q - 1) * ∑ C ∈ Pfin, C.ncard := by rw [hsum_card]
      _ = ∑ C ∈ Pfin, (q - 1) * C.ncard := Finset.mul_sum _ _ _
      _ ≤ ∑ _C ∈ Pfin, 2 ^ (2 * q - 4) := Finset.sum_le_sum fun C hC ↦
          mul_ncard_le_of_cliqueFree_of_isRegularOfDegree hq
            (hP.2 C ((Set.Finite.mem_toFinset _).mp hC)).2.1
            (hP.2 C ((Set.Finite.mem_toFinset _).mp hC)).2.2
      _ = P.ncard * 2 ^ (2 * q - 4) := by rw [Finset.sum_const, smul_eq_mul, hPcard]
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma mem_image_supp_of_adj {d : ℕ} {B : Set (oddParity d)}
    (comp : ((halvedOddCube d).induce B).ConnectedComponent)
    {u v : oddParity d} (hu : u ∈ Subtype.val '' comp.supp) (hv : v ∈ B)
    (hadj : (halvedOddCube d).Adj u v) :
    v ∈ Subtype.val '' comp.supp := by
  obtain ⟨z, hz, rfl⟩ := hu
  exact ⟨⟨v, hv⟩, comp.mem_supp_of_adj_mem_supp hz hadj, rfl⟩

/-- Conflict-graph characterization of the odd equality case `σ_2(Q_{2q-3}) = q` (`2 ≤ q`):
`defensiveSilverCube (2 * q - 3) 2 = q` if and only if `oddParity (2q - 3)` admits an odd
component partition whose conflict graph is `q`-colourable. -/
theorem defensiveSilverCube_odd_eq_iff_exists_isOddComponentPartition {q : ℕ} (hq : 2 ≤ q) :
    defensiveSilverCube (2 * q - 3) 2 = q ↔
      ∃ P : Set (Set (oddParity (2 * q - 3))),
        IsOddComponentPartition q P ∧ (conflictGraph P).Colorable q := by
  classical
  have hd : 1 ≤ 2 * q - 3 := by omega
  let H := halvedOddCube (2 * q - 3)
  constructor
  · intro hσ
    obtain ⟨c₀, hc₀⟩ := exists_isDefensiveSilver_defensiveSilverNumber
      (G := hypercubeGraph (2 * q - 3)) (I := evenParity (2 * q - 3)) (k := 2)
      ⟨2, exists_isDefensiveSilver_hypercubeGraph_two hd⟩
    have hcFin : ∃ c : (Fin (2 * q - 3) → Bool) → Fin q,
        IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c := by
      rw [defensiveSilverCube_def] at hσ
      exact ⟨(Fin.cast hσ) ∘ c₀, hc₀.comp_equiv (finCongr hσ)⟩
    obtain ⟨c, hc⟩ := hcFin
    let B := defenderBlock c
    have hB : IsOddExtremalPartition q B :=
      isOddExtremalPartition_defenderBlock hq (Fintype.card_fin q) hc
    let P : Set (Set (oddParity (2 * q - 3))) :=
      {C | ∃ (i : Fin q) (comp : (H.induce (B i)).ConnectedComponent),
        C = Subtype.val '' comp.supp}
    have hP_part : Setoid.IsPartition P := by
      refine ⟨?_, fun v ↦ ?_⟩
      · rintro ⟨i, comp, hempty⟩
        obtain ⟨z, hz⟩ := comp.nonempty_supp
        exact Set.notMem_empty z.1 (hempty ▸ (⟨z, hz, rfl⟩ : z.1 ∈ Subtype.val '' comp.supp))
      · obtain ⟨i, hvi, hi_uniq⟩ := hB.isOrderedNearPartition.existsUnique_mem v
        let comp := (H.induce (B i)).connectedComponentMk ⟨v, hvi⟩
        refine ⟨Subtype.val '' comp.supp, ⟨⟨i, comp, rfl⟩, ⟨⟨v, hvi⟩, rfl, rfl⟩⟩, ?_⟩
        rintro C' ⟨⟨i', comp', rfl⟩, ⟨z', hz', hzv⟩⟩
        have hi'_eq : i' = i := hi_uniq i' (hzv ▸ z'.2)
        rcases hi'_eq with rfl
        have hcomp_eq : comp' = comp :=
          ConnectedComponent.eq_of_common_vertex
            ((Subtype.ext hzv : z' = ⟨v, _⟩) ▸ hz')
            ConnectedComponent.connectedComponentMk_mem
        rw [hcomp_eq]
    have hP_odd : IsOddComponentPartition q P := by
      rw [isOddComponentPartition_iff]
      refine ⟨hP_part, ?_⟩
      rintro C ⟨i, comp, rfl⟩
      have hCB : Subtype.val '' comp.supp ⊆ B i := by rintro _ ⟨z, _, rfl⟩; exact z.2
      obtain ⟨z₀, hz₀⟩ := comp.nonempty_supp
      have hBi_ne : (B i).Nonempty := ⟨z₀.1, z₀.2⟩
      have hconn : (H.induce (Subtype.val '' comp.supp)).Connected := by
        let eIso : comp.toSimpleGraph ≃g H.induce (Subtype.val '' comp.supp) :=
          { toFun := fun w ↦ ⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩
            invFun := fun u ↦ ⟨⟨u.1, hCB u.2⟩, by
              obtain ⟨z, hz, hzu⟩ := u.2
              exact (Subtype.ext hzu : z = ⟨u.1, hCB u.2⟩) ▸ hz⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have hc0 := comp.connected_toSimpleGraph
        have _ : Nonempty (Subtype.val '' comp.supp) := ⟨⟨z₀.1, z₀, hz₀, rfl⟩⟩
        refine ⟨fun u v ↦ ?_⟩
        obtain ⟨p⟩ := hc0.preconnected (eIso.symm u) (eIso.symm v)
        exact ⟨(p.map eIso.toHom).copy (eIso.apply_symm_apply u) (eIso.apply_symm_apply v)⟩
      have hcf : (H.induce (Subtype.val '' comp.supp)).CliqueFree 3 := by
        rw [induce_halvedOddCube_cliqueFree_three_iff]
        intro x hx
        have hsub : {u : oddParity (2 * q - 3) |
            u ∈ Subtype.val '' comp.supp ∧ (hypercubeGraph (2 * q - 3)).Adj x u.1} ⊆
            {u | u ∈ B i ∧ (hypercubeGraph (2 * q - 3)).Adj x u.1} :=
          fun u ⟨hu, hadj⟩ ↦ ⟨hCB hu, hadj⟩
        have hle2 := (induce_halvedOddCube_cliqueFree_three_iff (B i)).mp
          (hB.cliqueFree hBi_ne) x hx
        rw [openBlockCount_def] at hle2 ⊢
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle2
      have hreg : (H.induce (Subtype.val '' comp.supp)).IsRegularOfDegree (q - 2) := by
        intro u
        let u' : B i := ⟨u.1, hCB u.2⟩
        have hbij : (H.induce (Subtype.val '' comp.supp)).neighborSet u ≃
            (H.induce (B i)).neighborSet u' :=
          { toFun := fun w ↦ ⟨⟨w.1.1, hCB w.1.2⟩, w.2⟩
            invFun := fun w ↦ ⟨⟨w.1.1, mem_image_supp_of_adj comp u.2 w.1.2 w.2⟩, w.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← card_neighborSet_eq_degree, Fintype.card_congr hbij, card_neighborSet_eq_degree]
        exact hB.isRegularOfDegree hBi_ne u'
      exact ⟨hconn, hcf, hreg⟩
    have hcol : (conflictGraph P).Colorable q := by
      refine ⟨Coloring.mk (fun C ↦ C.2.choose) ?_⟩
      intro C₁ C₂ hadj heq
      rw [conflictGraph_adj] at hadj
      obtain ⟨hne, u, hu, v, hv, huv⟩ := hadj
      let i₁ : Fin q := C₁.2.choose
      have hi_eq : i₁ = C₂.2.choose := heq
      have hC_sub : ∀ (C : P) {w : oddParity (2 * q - 3)}, w ∈ C.1 → w ∈ B C.2.choose := by
        intro C w hw
        rw [C.2.choose_spec.choose_spec] at hw
        obtain ⟨z, _, rfl⟩ := hw; exact z.2
      have huB : u ∈ B i₁ := hC_sub C₁ hu
      have hvB : v ∈ B i₁ := hi_eq ▸ hC_sub C₂ hv
      let compU := (H.induce (B i₁)).connectedComponentMk ⟨u, huB⟩
      let compV := (H.induce (B i₁)).connectedComponentMk ⟨v, hvB⟩
      have hcomp_uv : compU = compV := ConnectedComponent.connectedComponentMk_eq_of_adj huv
      have hC₁_eq : C₁.1 = Subtype.val '' compU.supp :=
        (hP_part.2 u).unique ⟨C₁.2, hu⟩ ⟨⟨i₁, compU, rfl⟩, ⟨⟨u, huB⟩, rfl, rfl⟩⟩
      have hC₂_eq : C₂.1 = Subtype.val '' compV.supp :=
        (hP_part.2 v).unique ⟨C₂.2, hv⟩ ⟨⟨i₁, compV, rfl⟩, ⟨⟨v, hvB⟩, rfl, rfl⟩⟩
      exact hne (Subtype.ext (hC₁_eq.trans (hcomp_uv ▸ hC₂_eq.symm)))
    exact ⟨P, hP_odd, hcol⟩
  · rintro ⟨P, hP, ⟨κ⟩⟩
    let B : Fin q → Set (oddParity (2 * q - 3)) := fun i ↦ {u | ∃ C : P, κ C = i ∧ u ∈ C.1}
    have hclosed : ∀ {i : Fin q} (C : P), κ C = i →
        ∀ {u v : oddParity (2 * q - 3)}, u ∈ C.1 → v ∈ B i → H.Adj u v → v ∈ C.1 := by
      intro i C hκ u v hu ⟨C', hκ', hv'⟩ hadj
      by_cases hCC' : C = C'
      · exact hCC' ▸ hv'
      · exact (κ.valid ⟨hCC', u, hu, v, hv', hadj⟩ (hκ.trans hκ'.symm)).elim
    have hB : IsOddExtremalPartition q B := by
      rw [isOddExtremalPartition_iff]
      refine ⟨?_, fun i _ ↦ ⟨?_, ?_⟩⟩
      · rw [isOrderedNearPartition_iff]
        refine ⟨fun i j hij ↦ Set.disjoint_left.mpr ?_, ?_⟩
        · rintro u ⟨C₁, hκ₁, hu₁⟩ ⟨C₂, hκ₂, hu₂⟩
          have hsub : C₁ = C₂ := Subtype.ext ((hP.1.2 u).unique ⟨C₁.2, hu₁⟩ ⟨C₂.2, hu₂⟩)
          exact hij (hκ₁.symm.trans (hsub ▸ hκ₂))
        · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred]
          obtain ⟨C, ⟨hCP, huC⟩, _⟩ := hP.1.2 u
          exact ⟨κ ⟨C, hCP⟩, ⟨C, hCP⟩, rfl, huC⟩
      · intro t ht; rw [is3Clique_iff] at ht
        obtain ⟨u, v, w, huv, huw, hvw, _⟩ := ht
        obtain ⟨C, hκ, huC⟩ := u.2
        have hclC : (H.induce C.1).IsNClique 3
            {⟨u.1, huC⟩, ⟨v.1, hclosed C hκ huC v.2 huv⟩,
              ⟨w.1, hclosed C hκ huC w.2 huw⟩} := is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩
        exact (hP.2 C.1 C.2).2.1 _ hclC
      · intro z
        obtain ⟨C, hκ, hzC⟩ := z.2
        let z' : C.1 := ⟨z.1, hzC⟩
        have hbij : (H.induce (B i)).neighborSet z ≃ (H.induce C.1).neighborSet z' :=
          { toFun := fun w ↦ ⟨⟨w.1.1, hclosed C hκ hzC w.1.2 w.2⟩, w.2⟩
            invFun := fun w ↦ ⟨⟨w.1.1, ⟨C, hκ, w.1.2⟩⟩, w.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← card_neighborSet_eq_degree, Fintype.card_congr hbij, card_neighborSet_eq_degree]
        exact (hP.2 C.1 C.2).2.2 z'
    have hge : q ≤ defensiveSilverCube (2 * q - 3) 2 := by
      rw [defensiveSilverCube_def]
      simpa using le_defensiveSilverNumber_of_isDefensiveSilver
        (isDefensiveSilver_extendOddPartition hq (Fintype.card_fin q) hB)
    exact le_antisymm
      (by have hb := defensiveSilverCube_le_pair_bound hd (by decide : 2 ≤ 2); omega)
      hge

end ConflictGraphFormulation

end Papers.arxiv_2609_38993

end
