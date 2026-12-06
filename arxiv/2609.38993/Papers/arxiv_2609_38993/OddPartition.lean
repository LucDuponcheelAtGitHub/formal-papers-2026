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

public import Papers.arxiv_2609_38993.EqualityProfile

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# The Odd Extremal Partition Theorem

Formalizes the odd extremal partition theorem and the explicit
`Q_3` `(2, 2, 0)` empty-block example from Section 4 of
*Pair-Defensive Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`) under standard Lean
axioms: extremal pair-defensive `q`-colourings of `Q_{2q-3}` with attacked parity `I` are in
canonical bijection with ordered near-partitions `B_1, ..., B_q` of `D` whose every nonempty
block induces a triangle-free `(q - 2)`-regular subgraph of the halved cube `H_{2q-3}`, with
each attacked vertex `x ∈ I` receiving the unique colour `i` satisfying `N(x) ∩ B_i = ∅`.

## Main declarations

- `Papers.arxiv_2609_38993.IsOddExtremalPartition`: ordered near-partition of `oddParity (2q-3)`
  whose nonempty blocks induce triangle-free `(q - 2)`-regular subgraphs of `halvedOddCube`.
- `Papers.arxiv_2609_38993.isOddExtremalPartition_defenderBlock`: forward direction from an
  extremal pair-defensive `q`-colouring of `Q_{2q-3}` to an odd extremal partition.
- `Papers.arxiv_2609_38993.existsUnique_openBlockCount_eq_zero_of_isOddExtremalPartition`,
  `Papers.arxiv_2609_38993.extendOddPartition`,
  `Papers.arxiv_2609_38993.isDefensiveSilver_extendOddPartition`,
  `Papers.arxiv_2609_38993.eq_extendOddPartition_of_defenderBlock_eq`,
  `Papers.arxiv_2609_38993.oddExtremalColoringEquiv`: unique extension and full bijection.
- `Papers.arxiv_2609_38993.cubeThreeEmptyBlockPartition`,
  `Papers.arxiv_2609_38993.isOddExtremalPartition_cubeThreeEmptyBlockPartition`,
  `Papers.arxiv_2609_38993.cubeThreeEmptyBlockColoring`,
  `Papers.arxiv_2609_38993.isDefensiveSilver_cubeThreeEmptyBlockColoring`,
  `Papers.arxiv_2609_38993.isDefensiveSilver_cubeThreeEvenDefenderColoring`: explicit `(2, 2, 0)`
  empty-block witness on `Q_3`.

## Source correspondence

- Theorem 4.2: `IsOddExtremalPartition`,
  `isOddExtremalPartition_defenderBlock`,
  `existsUnique_openBlockCount_eq_zero_of_isOddExtremalPartition`,
  `extendOddPartition`, `isDefensiveSilver_extendOddPartition`,
  `eq_extendOddPartition_of_defenderBlock_eq`, `oddExtremalColoringEquiv`.
- Empty-block `Q_3` `(2, 2, 0)` example (L1213–1232): `cubeThreeEmptyBlockPartition`,
  `ncard_cubeThreeEmptyBlockPartition`,
  `isOddExtremalPartition_cubeThreeEmptyBlockPartition`, `cubeThreeEmptyBlockColoring`,
  `extendOddPartition_cubeThreeEmptyBlockPartition`,
  `isDefensiveSilver_cubeThreeEmptyBlockColoring`,
  `isDefensiveSilver_cubeThreeEvenDefenderColoring`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section OddExtremalPartitionTheorem

variable {α : Type*}

/-- An odd extremal partition of `oddParity (2q - 3)`: an ordered near-partition `B` whose
every nonempty block induces a triangle-free `(q - 2)`-regular subgraph of
`halvedOddCube (2q - 3)`. -/
def IsOddExtremalPartition (q : ℕ) (B : α → Set (oddParity (2 * q - 3))) : Prop :=
  IsOrderedNearPartition B ∧
    ∀ i : α, (B i).Nonempty →
      ((halvedOddCube (2 * q - 3)).induce (B i)).CliqueFree 3 ∧
        ((halvedOddCube (2 * q - 3)).induce (B i)).IsRegularOfDegree (q - 2)

theorem isOddExtremalPartition_def (q : ℕ) (B : α → Set (oddParity (2 * q - 3))) :
    IsOddExtremalPartition q B =
      (IsOrderedNearPartition B ∧
        ∀ i : α, (B i).Nonempty →
          ((halvedOddCube (2 * q - 3)).induce (B i)).CliqueFree 3 ∧
            ((halvedOddCube (2 * q - 3)).induce (B i)).IsRegularOfDegree (q - 2)) := by rfl

@[simp, grind =]
theorem isOddExtremalPartition_iff (q : ℕ) (B : α → Set (oddParity (2 * q - 3))) :
    IsOddExtremalPartition q B ↔
      IsOrderedNearPartition B ∧
        ∀ i : α, (B i).Nonempty →
          ((halvedOddCube (2 * q - 3)).induce (B i)).CliqueFree 3 ∧
            ((halvedOddCube (2 * q - 3)).induce (B i)).IsRegularOfDegree (q - 2) := by rfl

theorem IsOddExtremalPartition.isOrderedNearPartition {q : ℕ}
    {B : α → Set (oddParity (2 * q - 3))} (hB : IsOddExtremalPartition q B) :
    IsOrderedNearPartition B := hB.1

theorem IsOddExtremalPartition.cliqueFree {q : ℕ}
    {B : α → Set (oddParity (2 * q - 3))} (hB : IsOddExtremalPartition q B)
    {i : α} (hne : (B i).Nonempty) :
    ((halvedOddCube (2 * q - 3)).induce (B i)).CliqueFree 3 := (hB.2 i hne).1

theorem IsOddExtremalPartition.isRegularOfDegree {q : ℕ}
    {B : α → Set (oddParity (2 * q - 3))} (hB : IsOddExtremalPartition q B)
    {i : α} (hne : (B i).Nonempty) :
    ((halvedOddCube (2 * q - 3)).induce (B i)).IsRegularOfDegree (q - 2) := (hB.2 i hne).2

/-- Every extremal pair-defensive `q`-colouring of `Q_{2q-3}` induces an odd extremal partition
on `oddParity (2q - 3)`. -/
theorem isOddExtremalPartition_defenderBlock {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    IsOddExtremalPartition q (defenderBlock c) := by
  refine ⟨isOrderedNearPartition_defenderBlock c, fun i _ ↦ ⟨?_, ?_⟩⟩
  · rw [induce_halvedOddCube_cliqueFree_three_iff]
    intro x hx
    rw [← openProfileCount_apply]
    exact openProfileCount_le_two_odd_critical hq hα hc hx i
  · intro z
    have hdeg := two_mul_degree_induce_halvedOddCube (defenderBlock c i) z
    set Nz := (hypercubeGraph (2 * q - 3)).neighborFinset z.1.1
    let x₀ := ((singletonDefenderEquiv hq hα hc).symm z.1).1
    have hzx₀_iff := (singletonDefenderEquiv_symm_apply_eq_iff hq hα hc z.1
      ((singletonDefenderEquiv hq hα hc).symm z.1)).mp rfl
    have hx₀_mem : x₀ ∈ Nz := (mem_neighborFinset _ _ _).mpr hzx₀_iff.1.symm
    have hcz : c z.1.1 = i := mem_defenderBlock.mp z.2
    have hx₀_zero : openBlockCount (defenderBlock c i) x₀ - 1 = 0 := by
      have hop : openProfileCount c x₀ i = 1 := by
        rw [← hcz, openProfileCount_eq_one_iff_isSingletonIncidence hc.proper
          ((singletonDefenderEquiv hq hα hc).symm z.1).2]
        exact ⟨fun h ↦ hc.proper hzx₀_iff.1 h.symm, hzx₀_iff.2⟩
      rw [openProfileCount_apply] at hop
      omega
    have hother_one : ∀ x ∈ Nz.erase x₀,
        openBlockCount (defenderBlock c i) x - 1 = 1 := by
      intro x hx
      obtain ⟨hne, hxNz⟩ := Finset.mem_erase.mp hx
      have hzx : (hypercubeGraph (2 * q - 3)).Adj x z.1.1 :=
        ((mem_neighborFinset _ _ _).mp hxNz).symm
      have hxe : x ∈ evenParity (2 * q - 3) := by
        rcases (isBipartiteWith_evenParity_oddParity (2 * q - 3)).mem_of_adj hzx with
          ⟨hxe, _⟩ | ⟨_, hze⟩
        · exact hxe
        · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hze z.1.2).elim
      have hge1 : 1 ≤ openBlockCount (defenderBlock c i) x :=
        one_le_openBlockCount_of_mem_of_adj z.2 hzx
      have hle2 : openBlockCount (defenderBlock c i) x ≤ 2 := by
        rw [← openProfileCount_apply]
        exact openProfileCount_le_two_odd_critical hq hα hc hxe i
      have hne1 : openBlockCount (defenderBlock c i) x ≠ 1 := by
        rw [← openProfileCount_apply]
        intro h1
        have hsymm : (singletonDefenderEquiv hq hα hc).symm z.1 = ⟨x, hxe⟩ := by
          rw [Equiv.symm_apply_eq, eq_comm,
            singletonDefenderEquiv_apply_eq_iff_openProfileCount hq hα hc ⟨x, hxe⟩ z.1]
          exact ⟨hzx, hcz.symm ▸ h1⟩
        exact hne (congrArg Subtype.val hsymm).symm
      omega
    have hsum : ∑ x ∈ Nz, (openBlockCount (defenderBlock c i) x - 1) = 2 * (q - 2) := by
      rw [← Finset.add_sum_erase Nz _ hx₀_mem, hx₀_zero, zero_add,
        Finset.sum_congr rfl hother_one, Finset.sum_const, smul_eq_mul, mul_one]
      have herase := Finset.card_erase_add_one hx₀_mem
      have hcard : Nz.card = 2 * q - 3 := by
        simp [Nz, degree_hypercubeGraph]
      omega
    rw [hsum] at hdeg
    omega

/-- In any odd extremal partition `B`, every block meets the neighbourhood of each attacked
vertex `x ∈ evenParity (2q - 3)` in at most `2` vertices. -/
theorem openBlockCount_le_two_of_isOddExtremalPartition {q : ℕ}
    {B : α → Set (oddParity (2 * q - 3))} (hB : IsOddExtremalPartition q B)
    (i : α) {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) :
    openBlockCount (B i) x ≤ 2 := by
  by_cases hne : (B i).Nonempty
  · exact (induce_halvedOddCube_cliqueFree_three_iff (B i)).mp (hB.2 i hne).1 x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, openBlockCount_empty]
    omega

/-- In any odd extremal partition `B` (`q ≥ 2`), each defender `u ∈ B i` is the unique
`B i`-neighbour of a unique attacked vertex `x : evenParity (2q - 3)`. -/
theorem existsUnique_evenParity_adj_openBlockCount_eq_one_of_isOddExtremalPartition
    {q : ℕ} (hq : 2 ≤ q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) {i : α} {u : oddParity (2 * q - 3)} (hu : u ∈ B i) :
    ∃! x : evenParity (2 * q - 3),
      (hypercubeGraph (2 * q - 3)).Adj x.1 u.1 ∧ openBlockCount (B i) x.1 = 1 := by
  classical
  let z : B i := ⟨u, hu⟩
  have hdeg : ((halvedOddCube (2 * q - 3)).induce (B i)).degree z = q - 2 :=
    (hB.2 i ⟨u, hu⟩).2 z
  have hident := two_mul_degree_induce_halvedOddCube (B i) z
  rw [hdeg] at hident
  let Nz := (hypercubeGraph (2 * q - 3)).neighborFinset u.1
  have hNz_card : Nz.card = 2 * q - 3 := by simp [Nz, degree_hypercubeGraph]
  have hterm : ∀ x ∈ Nz,
      openBlockCount (B i) x = 1 ∨ openBlockCount (B i) x = 2 := by
    intro x hx
    have hux : (hypercubeGraph (2 * q - 3)).Adj x u.1 := ((mem_neighborFinset _ _ _).mp hx).symm
    have hxe : x ∈ evenParity (2 * q - 3) := by
      rcases (isBipartiteWith_evenParity_oddParity (2 * q - 3)).mem_of_adj hux with
        ⟨hxe, _⟩ | ⟨_, hue⟩
      · exact hxe
      · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hue u.2).elim
    have hge1 := one_le_openBlockCount_of_mem_of_adj hu hux
    have hle2 := openBlockCount_le_two_of_isOddExtremalPartition hB i hxe
    omega
  set S1 := Nz.filter fun x ↦ openBlockCount (B i) x = 1
  set S2 := Nz.filter fun x ↦ openBlockCount (B i) x ≠ 1
  have hpart : S1.card + S2.card = 2 * q - 3 := by
    simpa [S1, S2, hNz_card] using Finset.card_filter_add_card_filter_not (s := Nz)
      (fun x ↦ openBlockCount (B i) x = 1)
  have hsplit : ∑ x ∈ Nz, (openBlockCount (B i) x - 1) =
      (∑ x ∈ S1, (openBlockCount (B i) x - 1)) +
        ∑ x ∈ S2, (openBlockCount (B i) x - 1) := by
    simpa [S1, S2] using (Finset.sum_filter_add_sum_filter_not (s := Nz)
      (fun x ↦ openBlockCount (B i) x = 1)
      (fun x ↦ openBlockCount (B i) x - 1)).symm
  have hS1_sum : ∑ x ∈ S1, (openBlockCount (B i) x - 1) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h1 := (Finset.mem_filter.mp hx).2
    omega
  have hS2_sum : ∑ x ∈ S2, (openBlockCount (B i) x - 1) = S2.card := by
    calc ∑ x ∈ S2, (openBlockCount (B i) x - 1)
        = ∑ _x ∈ S2, 1 := Finset.sum_congr rfl fun x hx ↦ by
            obtain ⟨hxNz, hne1⟩ := Finset.mem_filter.mp hx
            rcases hterm x hxNz with h1 | h2 <;> omega
      _ = S2.card := by simp
  change 2 * (q - 2) = ∑ x ∈ Nz, (openBlockCount (B i) x - 1) at hident
  rw [hsplit, hS1_sum, zero_add, hS2_sum] at hident
  have hS1_card : S1.card = 1 := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hS1_card
  have hx₀_mem : x₀ ∈ S1 := hx₀ ▸ Finset.mem_singleton_self x₀
  obtain ⟨hx₀Nz, hx₀1⟩ := Finset.mem_filter.mp hx₀_mem
  have hadjx₀ : (hypercubeGraph (2 * q - 3)).Adj x₀ u.1 :=
    ((mem_neighborFinset _ _ _).mp hx₀Nz).symm
  have hx₀e : x₀ ∈ evenParity (2 * q - 3) := by
    rcases (isBipartiteWith_evenParity_oddParity (2 * q - 3)).mem_of_adj hadjx₀ with
      ⟨hxe, _⟩ | ⟨_, hue⟩
    · exact hxe
    · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hue u.2).elim
  refine ⟨⟨x₀, hx₀e⟩, ⟨hadjx₀, hx₀1⟩, fun y ⟨hadjy, hy1⟩ ↦ Subtype.ext ?_⟩
  have hyS1 : y.1 ∈ S1 := Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadjy.symm, hy1⟩
  exact Finset.mem_singleton.mp (hx₀ ▸ hyS1)

/-- In any odd extremal partition `B` (`q ≥ 2`, `|α| = q`), every attacked vertex
`x ∈ evenParity (2q - 3)` has a unique colour `i : α` with `openBlockCount (B i) x = 0`
(and a unique colour with `openBlockCount (B i) x = 1`). -/
theorem existsUnique_openBlockCount_eq_zero_of_isOddExtremalPartition {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) {x : Fin (2 * q - 3) → Bool}
    (hx : x ∈ evenParity (2 * q - 3)) :
    ∃! i : α, openBlockCount (B i) x = 0 := by
  classical
  have hd : 1 ≤ 2 * q - 3 := by omega
  let φ : {p : evenParity (2 * q - 3) × α // openBlockCount (B p.2) p.1.1 = 1} →
      oddParity (2 * q - 3) :=
    fun p ↦ (openBlockCount_eq_one_iff.mp p.2).choose
  let ψ : oddParity (2 * q - 3) →
      {p : evenParity (2 * q - 3) × α // openBlockCount (B p.2) p.1.1 = 1} :=
    fun u ↦
      let i := (hB.1.existsUnique_mem u).choose
      let hu : u ∈ B i := (hB.1.existsUnique_mem u).choose_spec.1
      let y := (existsUnique_evenParity_adj_openBlockCount_eq_one_of_isOddExtremalPartition
        hq hB hu).choose
      ⟨(y, i), (existsUnique_evenParity_adj_openBlockCount_eq_one_of_isOddExtremalPartition
        hq hB hu).choose_spec.1.2⟩
  have hleft : LeftInverse ψ φ := by
    intro p
    have hp_spec := (openBlockCount_eq_one_iff.mp p.2).choose_spec.1
    set u := φ p
    have hi_eq : (hB.1.existsUnique_mem u).choose = p.1.2 :=
      ((hB.1.existsUnique_mem u).choose_spec.2 p.1.2 hp_spec.1).symm
    refine Subtype.ext (Prod.ext ?_ hi_eq)
    have hu_mem : u ∈ B (hB.1.existsUnique_mem u).choose :=
      (hB.1.existsUnique_mem u).choose_spec.1
    have hp_one : openBlockCount (B (hB.1.existsUnique_mem u).choose) p.1.1.1 = 1 :=
      hi_eq.symm ▸ p.2
    exact ((existsUnique_evenParity_adj_openBlockCount_eq_one_of_isOddExtremalPartition
      hq hB hu_mem).choose_spec.2 p.1.1 ⟨hp_spec.2, hp_one⟩).symm
  have hright : RightInverse ψ φ := by
    intro u
    let i := (hB.1.existsUnique_mem u).choose
    have hu : u ∈ B i := (hB.1.existsUnique_mem u).choose_spec.1
    have hy_spec := (existsUnique_evenParity_adj_openBlockCount_eq_one_of_isOddExtremalPartition
      hq hB hu).choose_spec.1
    exact ((openBlockCount_eq_one_iff.mp (ψ u).2).choose_spec.2 u ⟨hu, hy_spec.1⟩).symm
  have hcard_pairs : Fintype.card
      {p : evenParity (2 * q - 3) × α // openBlockCount (B p.2) p.1.1 = 1} =
      Fintype.card (evenParity (2 * q - 3)) := by
    rw [Fintype.card_congr ⟨φ, ψ, hleft, hright⟩, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, card_oddParity hd, card_evenParity hd]
  let o : evenParity (2 * q - 3) → ℕ := fun y ↦
    (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 1).card
  let zc : evenParity (2 * q - 3) → ℕ := fun y ↦
    (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 0).card
  have h2z_add_o : ∀ y : evenParity (2 * q - 3), 2 * zc y + o y = 3 := by
    intro y
    let tc := (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 2).card
    have hval : ∀ i : α, openBlockCount (B i) y.1 = 0 ∨
        openBlockCount (B i) y.1 = 1 ∨ openBlockCount (B i) y.1 = 2 := by
      intro i
      have hle := openBlockCount_le_two_of_isOddExtremalPartition hB i y.2
      omega
    have htot_card : zc y + o y + tc = q := by
      have hunion : (Finset.univ : Finset α) =
          ((Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 0) ∪
            (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 1)) ∪
            (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 2) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases hval i with h | h | h <;> simp [h]
      have hd01 : Disjoint (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 0)
          (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 1) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hd012 : Disjoint
          ((Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 0) ∪
            (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 1))
          (Finset.univ.filter fun i : α ↦ openBlockCount (B i) y.1 = 2) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
      have hc := congrArg Finset.card hunion
      rw [Finset.card_univ, hα, Finset.card_union_of_disjoint hd012,
        Finset.card_union_of_disjoint hd01] at hc
      exact hc.symm
    have hsum_val : o y + 2 * tc = 2 * q - 3 := by
      have hsum_d := sum_openBlockCount_eq_of_isOrderedNearPartition hB.1 y.2
      have hpoint : ∀ i : α, openBlockCount (B i) y.1 =
          (if openBlockCount (B i) y.1 = 1 then 1 else 0) +
            (if openBlockCount (B i) y.1 = 2 then 2 else 0) := by
        intro i
        rcases hval i with h | h | h <;> simp [h]
      calc o y + 2 * tc
          = (∑ i : α, if openBlockCount (B i) y.1 = 1 then 1 else 0) +
              ∑ i : α, if openBlockCount (B i) y.1 = 2 then 2 else 0 := by
              have h1 : o y = ∑ i : α, if openBlockCount (B i) y.1 = 1 then 1 else 0 := by
                dsimp only [o]; rw [Finset.card_filter]
              have h2 : 2 * tc = ∑ i : α, if openBlockCount (B i) y.1 = 2 then 2 else 0 := by
                have htc : tc = ∑ i : α, if openBlockCount (B i) y.1 = 2 then 1 else 0 := by
                  dsimp only [tc]; rw [Finset.card_filter]
                rw [htc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs <;> omega
              rw [h1, h2]
        _ = ∑ i : α, openBlockCount (B i) y.1 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ (hpoint i).symm
        _ = 2 * q - 3 := hsum_d
    omega
  have ho_ge1 : ∀ y : evenParity (2 * q - 3), 1 ≤ o y := fun y ↦ by
    have h := h2z_add_o y; omega
  have hsum_o : ∑ y : evenParity (2 * q - 3), o y = Fintype.card (evenParity (2 * q - 3)) := by
    rw [← hcard_pairs]
    let eSigma : {p : evenParity (2 * q - 3) × α // openBlockCount (B p.2) p.1.1 = 1} ≃
        Σ y : evenParity (2 * q - 3), {i : α // openBlockCount (B i) y.1 = 1} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eSigma, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [o, Fintype.card_subtype]
  have ho_eq1 : o ⟨x, hx⟩ = 1 := by
    have hsum1 : ∑ _y : evenParity (2 * q - 3), 1 = ∑ y : evenParity (2 * q - 3), o y := by
      simp [hsum_o]
    exact ((Finset.sum_eq_sum_iff_of_le fun y _ ↦ ho_ge1 y).mp hsum1 ⟨x, hx⟩
      (Finset.mem_univ _)).symm
  have hzc_eq1 : zc ⟨x, hx⟩ = 1 := by
    have h := h2z_add_o ⟨x, hx⟩; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hzc_eq1
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : α ↦ openBlockCount (B i) x = 0) :=
    hi₀ ▸ Finset.mem_singleton_self i₀
  refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, fun j hj ↦ ?_⟩
  exact Finset.mem_singleton.mp
    (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Canonical extension of an odd extremal partition `B` of `oddParity (2q - 3)` to a full
vertex colouring of `Q_{2q-3}`: each vertex of `oddParity (2q - 3)` receives its unique block
index, and each vertex `x ∈ evenParity (2q - 3)` receives the unique colour `i` with
`openBlockCount (B i) x = 0`. -/
noncomputable def extendOddPartition {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (B : α → Set (oddParity (2 * q - 3)))
    (hB : IsOddExtremalPartition q B) (v : Fin (2 * q - 3) → Bool) : α :=
  if hv : v ∈ evenParity (2 * q - 3) then
    (existsUnique_openBlockCount_eq_zero_of_isOddExtremalPartition hq hα hB hv).choose
  else
    (hB.isOrderedNearPartition.existsUnique_mem
      ⟨v, by simpa [oddParity_eq_compl_evenParity] using hv⟩).choose

theorem extendOddPartition_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) (B : α → Set (oddParity (2 * q - 3)))
    (hB : IsOddExtremalPartition q B) (v : Fin (2 * q - 3) → Bool) :
    extendOddPartition hq hα B hB v =
      if hv : v ∈ evenParity (2 * q - 3) then
        (existsUnique_openBlockCount_eq_zero_of_isOddExtremalPartition hq hα hB hv).choose
      else
        (hB.isOrderedNearPartition.existsUnique_mem
          ⟨v, by simpa [oddParity_eq_compl_evenParity] using hv⟩).choose := by rfl

theorem extendOddPartition_eq_iff_of_mem_evenParity {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) {x : Fin (2 * q - 3) → Bool}
    (hx : x ∈ evenParity (2 * q - 3)) (i : α) :
    extendOddPartition hq hα B hB x = i ↔ openBlockCount (B i) x = 0 := by
  rw [extendOddPartition_def]
  simp only [hx, ↓reduceDIte]
  have hspec :=
    (existsUnique_openBlockCount_eq_zero_of_isOddExtremalPartition hq hα hB hx).choose_spec
  exact ⟨fun h ↦ h ▸ hspec.1, fun hi ↦ (hspec.2 i hi).symm⟩

theorem openBlockCount_extendOddPartition_of_mem_evenParity {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) {x : Fin (2 * q - 3) → Bool}
    (hx : x ∈ evenParity (2 * q - 3)) :
    openBlockCount (B (extendOddPartition hq hα B hB x)) x = 0 :=
  (extendOddPartition_eq_iff_of_mem_evenParity hq hα hB hx _).mp rfl

theorem extendOddPartition_eq_iff_of_mem_oddParity {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) {u : Fin (2 * q - 3) → Bool}
    (hu : u ∈ oddParity (2 * q - 3)) (i : α) :
    extendOddPartition hq hα B hB u = i ↔ ⟨u, hu⟩ ∈ B i := by
  have hne : u ∉ evenParity (2 * q - 3) :=
    Set.disjoint_left.mp (disjoint_evenParity_oddParity _).symm hu
  rw [extendOddPartition_def]
  simp only [hne, ↓reduceDIte]
  have hspec := (hB.isOrderedNearPartition.existsUnique_mem ⟨u, hu⟩).choose_spec
  exact ⟨fun h ↦ h ▸ hspec.1, fun hi ↦ (hspec.2 i hi).symm⟩

@[simp, grind =]
theorem defenderBlock_extendOddPartition {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) :
    defenderBlock (extendOddPartition hq hα B hB) = B := by
  ext i u
  rw [mem_defenderBlock, extendOddPartition_eq_iff_of_mem_oddParity hq hα hB u.2 i]

/-- Extending any odd extremal partition `B` yields an extremal pair-defensive `q`-colouring
of `Q_{2q-3}`. -/
theorem isDefensiveSilver_extendOddPartition {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {B : α → Set (oddParity (2 * q - 3))}
    (hB : IsOddExtremalPartition q B) :
    IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2
      (extendOddPartition hq hα B hB) := by
  classical
  let c := extendOddPartition hq hα B hB
  refine ⟨hypercubeGraph_isIndepSet_evenParity (2 * q - 3), ?_, ?_, ?_⟩
  · intro v w hadj hcvw
    rcases (isBipartiteWith_evenParity_oddParity (2 * q - 3)).mem_of_adj hadj with
      ⟨hv, hw⟩ | ⟨hv, hw⟩
    · have h0 := openBlockCount_extendOddPartition_of_mem_evenParity hq hα hB hv
      have hwB : ⟨w, hw⟩ ∈ B (c v) :=
        (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB hw (c v)).mp hcvw.symm
      exact openBlockCount_eq_zero_iff.mp h0 ⟨w, hw⟩ hwB hadj
    · have h0 := openBlockCount_extendOddPartition_of_mem_evenParity hq hα hB hw
      have hvB : ⟨v, hv⟩ ∈ B (c w) :=
        (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB hv (c w)).mp hcvw
      exact openBlockCount_eq_zero_iff.mp h0 ⟨v, hv⟩ hvB hadj.symm
  · intro i
    by_cases hne : (B i).Nonempty
    · obtain ⟨u, hu⟩ := hne
      exact ⟨u.1, (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB u.2 i).mpr hu⟩
    · have hempty : B i = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hx₀ : (fun _ : Fin (2 * q - 3) ↦ false) ∈ evenParity (2 * q - 3) := by
        simp [mem_evenParity]
      refine ⟨fun _ ↦ false,
        (extendOddPartition_eq_iff_of_mem_evenParity hq hα hB hx₀ i).mpr ?_⟩
      simp [hempty]
  · intro i
    rw [setDefends_iff_ncard_hall]
    have hsingle : ∀ x ∈ evenParity (2 * q - 3),
        1 ≤ ((hypercubeGraph (2 * q - 3)).closedNeighborSet x ∩ c ⁻¹' {i}).ncard := by
      intro x hx
      by_cases hcx : c x = i
      · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, self_mem_closedNeighborSet _ x, hcx⟩
      · have hne0 : openBlockCount (B i) x ≠ 0 :=
          fun h0 ↦ hcx ((extendOddPartition_eq_iff_of_mem_evenParity hq hα hB hx i).mpr h0)
        rw [Ne, openBlockCount_eq_zero_iff] at hne0
        push Not at hne0
        obtain ⟨u, huB, hadj⟩ := hne0
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u.1,
          (mem_closedNeighborSet _ _ _).mpr (Or.inr hadj),
          (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB u.2 i).mpr huB⟩
    intro S hSI hS2
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
    · omega
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hx : x ∈ evenParity (2 * q - 3) := hSI (Finset.mem_singleton_self x)
      simpa [setClosedNeighborSet_singleton] using hsingle x hx
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hx : x ∈ evenParity (2 * q - 3) := hSI (by simp)
      have hy : y ∈ evenParity (2 * q - 3) := hSI (by simp)
      by_contra hlt
      rw [Finset.card_pair hxy] at hlt
      let K := (hypercubeGraph (2 * q - 3)).setClosedNeighborSet
        (({x, y} : Finset (Fin (2 * q - 3) → Bool)) : Set _) ∩ c ⁻¹' {i}
      let Kx := (hypercubeGraph (2 * q - 3)).closedNeighborSet x ∩ c ⁻¹' {i}
      let Ky := (hypercubeGraph (2 * q - 3)).closedNeighborSet y ∩ c ⁻¹' {i}
      have hKx_sub : Kx ⊆ K := fun w ⟨hwN, hwc⟩ ↦
        ⟨(setClosedNeighborSet_eq_biUnion_closedNeighborSet _ _).symm ▸
          Set.mem_iUnion₂.mpr ⟨x, by simp, hwN⟩, hwc⟩
      have hKy_sub : Ky ⊆ K := fun w ⟨hwN, hwc⟩ ↦
        ⟨(setClosedNeighborSet_eq_biUnion_closedNeighborSet _ _).symm ▸
          Set.mem_iUnion₂.mpr ⟨y, by simp, hwN⟩, hwc⟩
      have hK1 : K.ncard = 1 := by
        have hge := (hsingle x hx).trans (Set.ncard_le_ncard hKx_sub (Set.toFinite K))
        change ¬ 2 ≤ K.ncard at hlt
        omega
      obtain ⟨z, hzK⟩ := Set.ncard_eq_one.mp hK1
      have hKx_eq : Kx = {z} := Set.eq_of_subset_of_ncard_le (hzK ▸ hKx_sub)
        (by simpa using hsingle x hx) (Set.finite_singleton z)
      have hKy_eq : Ky = {z} := Set.eq_of_subset_of_ncard_le (hzK ▸ hKy_sub)
        (by simpa using hsingle y hy) (Set.finite_singleton z)
      have hzKx : z ∈ Kx := hKx_eq ▸ Set.mem_singleton z
      have hzKy : z ∈ Ky := hKy_eq ▸ Set.mem_singleton z
      rcases Set.mem_union _ _ _ |>.mp
        (evenParity_union_oddParity (2 * q - 3) ▸ Set.mem_univ z) with hze | hzo
      · have hzx : x = z := by
          rcases (mem_closedNeighborSet _ _ _).mp hzKx.1 with rfl | hadj
          · rfl
          · exact (hypercubeGraph_isIndepSet_evenParity _ hx hze
              (fun h ↦ (hypercubeGraph _).loopless.irrefl _ (h ▸ hadj)) hadj).elim
        have hzy : y = z := by
          rcases (mem_closedNeighborSet _ _ _).mp hzKy.1 with rfl | hadj
          · rfl
          · exact (hypercubeGraph_isIndepSet_evenParity _ hy hze
              (fun h ↦ (hypercubeGraph _).loopless.irrefl _ (h ▸ hadj)) hadj).elim
        exact hxy (hzx.trans hzy.symm)
      · have hzB : ⟨z, hzo⟩ ∈ B i :=
          (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB hzo i).mp hzKx.2
        have hadj_xz : (hypercubeGraph (2 * q - 3)).Adj x z :=
          ((mem_closedNeighborSet _ _ _).mp hzKx.1).resolve_left fun hxz ↦
            Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hx (hxz.symm ▸ hzo)
        have hadj_yz : (hypercubeGraph (2 * q - 3)).Adj y z :=
          ((mem_closedNeighborSet _ _ _).mp hzKy.1).resolve_left fun hyz ↦
            Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hy (hyz.symm ▸ hzo)
        have hobc_x : openBlockCount (B i) x = 1 := by
          rw [openBlockCount_eq_one_iff]
          refine ⟨⟨z, hzo⟩, ⟨hzB, hadj_xz⟩, fun u ⟨huB, hadju⟩ ↦ Subtype.ext ?_⟩
          have huKx : u.1 ∈ Kx := ⟨(mem_closedNeighborSet _ _ _).mpr (Or.inr hadju),
            (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB u.2 i).mpr huB⟩
          exact Set.mem_singleton_iff.mp (hKx_eq ▸ huKx)
        have hobc_y : openBlockCount (B i) y = 1 := by
          rw [openBlockCount_eq_one_iff]
          refine ⟨⟨z, hzo⟩, ⟨hzB, hadj_yz⟩, fun u ⟨huB, hadju⟩ ↦ Subtype.ext ?_⟩
          have huKy : u.1 ∈ Ky := ⟨(mem_closedNeighborSet _ _ _).mpr (Or.inr hadju),
            (extendOddPartition_eq_iff_of_mem_oddParity hq hα hB u.2 i).mpr huB⟩
          exact Set.mem_singleton_iff.mp (hKy_eq ▸ huKy)
        have huniq := existsUnique_evenParity_adj_openBlockCount_eq_one_of_isOddExtremalPartition
          hq hB hzB
        have heq_xy : (⟨x, hx⟩ : evenParity (2 * q - 3)) = ⟨y, hy⟩ :=
          (huniq.choose_spec.2 ⟨x, hx⟩ ⟨hadj_xz, hobc_x⟩).trans
            (huniq.choose_spec.2 ⟨y, hy⟩ ⟨hadj_yz, hobc_y⟩).symm
        exact hxy (congrArg Subtype.val heq_xy)

/-- Uniqueness of extension: any extremal pair-defensive `q`-colouring of `Q_{2q-3}` with
defender partition `B` coincides with `extendOddPartition hq hα B hB`. -/
theorem eq_extendOddPartition_of_defenderBlock_eq {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {B : α → Set (oddParity (2 * q - 3))} (hB : IsOddExtremalPartition q B)
    (hBc : defenderBlock c = B) :
    c = extendOddPartition hq hα B hB := by
  funext v
  rcases Set.mem_union _ _ _ |>.mp (evenParity_union_oddParity (2 * q - 3) ▸ Set.mem_univ v)
    with hv | hv
  · symm
    rw [extendOddPartition_eq_iff_of_mem_evenParity hq hα hB hv, ← hBc, ← openProfileCount_apply]
    exact openProfileCount_self_of_isProperColoring hc.proper v
  · symm
    rw [extendOddPartition_eq_iff_of_mem_oddParity hq hα hB hv, ← hBc, mem_defenderBlock]

@[simp, grind =]
theorem extendOddPartition_defenderBlock {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    extendOddPartition hq hα (defenderBlock c)
      (isOddExtremalPartition_defenderBlock hq hα hc) = c :=
  (eq_extendOddPartition_of_defenderBlock_eq hq hα hc
    (isOddExtremalPartition_defenderBlock hq hα hc) rfl).symm

/-- Canonical bijection between extremal pair-defensive `q`-colourings of `Q_{2q-3}` and odd
extremal partitions of `oddParity (2q - 3)`. -/
noncomputable def oddExtremalColoringEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) :
    {c : (Fin (2 * q - 3) → Bool) → α //
      IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c} ≃
    {B : α → Set (oddParity (2 * q - 3)) // IsOddExtremalPartition q B} where
  toFun c := ⟨defenderBlock c.1, isOddExtremalPartition_defenderBlock hq hα c.2⟩
  invFun B := ⟨extendOddPartition hq hα B.1 B.2,
    isDefensiveSilver_extendOddPartition hq hα B.2⟩
  left_inv c := Subtype.ext (extendOddPartition_defenderBlock hq hα c.2)
  right_inv B := Subtype.ext (defenderBlock_extendOddPartition hq hα B.2)

theorem oddExtremalColoringEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) :
    (oddExtremalColoringEquiv hq hα).toFun =
      fun c ↦ ⟨defenderBlock c.1, isOddExtremalPartition_defenderBlock hq hα c.2⟩ := by rfl

@[simp, grind =]
theorem oddExtremalColoringEquiv_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (c : {c : (Fin (2 * q - 3) → Bool) → α //
      IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c}) :
    (oddExtremalColoringEquiv hq hα c).1 = defenderBlock c.1 := by rfl

@[simp, grind =]
theorem oddExtremalColoringEquiv_symm_apply {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q)
    (B : {B : α → Set (oddParity (2 * q - 3)) // IsOddExtremalPartition q B}) :
    ((oddExtremalColoringEquiv hq hα).symm B).1 = extendOddPartition hq hα B.1 B.2 := by rfl

end OddExtremalPartitionTheorem

section CubeThreeEmptyBlockExample

/-- Explicit `(2, 2, 0)` ordered near-partition of `oddParity 3` (`q = 3, d = 3`):
`B 0 = {100, 111}`, `B 1 = {001, 010}`, and `B 2 = ∅`. -/
def cubeThreeEmptyBlockPartition : Fin 3 → Set (oddParity 3)
  | 0 => {u | u.1 1 = u.1 2}
  | 1 => {u | u.1 1 ≠ u.1 2}
  | 2 => ∅

theorem cubeThreeEmptyBlockPartition_zero :
    cubeThreeEmptyBlockPartition 0 = {u : oddParity 3 | u.1 1 = u.1 2} := by rfl

theorem cubeThreeEmptyBlockPartition_one :
    cubeThreeEmptyBlockPartition 1 = {u : oddParity 3 | u.1 1 ≠ u.1 2} := by rfl

@[simp, grind =]
theorem mem_cubeThreeEmptyBlockPartition_zero {u : oddParity 3} :
    u ∈ cubeThreeEmptyBlockPartition 0 ↔ u.1 1 = u.1 2 := by rfl

@[simp, grind =]
theorem mem_cubeThreeEmptyBlockPartition_one {u : oddParity 3} :
    u ∈ cubeThreeEmptyBlockPartition 1 ↔ u.1 1 ≠ u.1 2 := by rfl

@[simp, grind =]
theorem cubeThreeEmptyBlockPartition_two :
    cubeThreeEmptyBlockPartition 2 = ∅ := by rfl

/-- Explicit extremal `3`-colouring of `Q_3` induced by `cubeThreeEmptyBlockPartition`,
assigning colour `2` (the empty defender block) to every vertex of `evenParity 3`. -/
def cubeThreeEmptyBlockColoring (v : Fin 3 → Bool) : Fin 3 :=
  if Even (hammingDist v (fun _ ↦ false)) then 2
  else if v 1 = v 2 then 0
  else 1

theorem cubeThreeEmptyBlockColoring_def :
    cubeThreeEmptyBlockColoring = fun v : Fin 3 → Bool ↦
      if Even (hammingDist v (fun _ ↦ false)) then 2
      else if v 1 = v 2 then 0
      else 1 := by rfl

@[simp, grind =]
theorem cubeThreeEmptyBlockColoring_apply (v : Fin 3 → Bool) :
    cubeThreeEmptyBlockColoring v =
      if Even (hammingDist v (fun _ ↦ false)) then 2
      else if v 1 = v 2 then 0
      else 1 := by rfl

theorem defenderBlock_cubeThreeEmptyBlockColoring :
    defenderBlock cubeThreeEmptyBlockColoring = cubeThreeEmptyBlockPartition := by
  ext i u
  have hnot_even : ¬ Even (hammingDist u.1 (fun _ ↦ false)) :=
    Nat.not_even_iff_odd.mpr u.2
  fin_cases i
  · simp [hnot_even]
  · simp [hnot_even]
  · change u ∈ defenderBlock cubeThreeEmptyBlockColoring 2 ↔ u ∈ cubeThreeEmptyBlockPartition 2
    simp only [mem_defenderBlock, cubeThreeEmptyBlockColoring_apply, hnot_even, ↓reduceIte,
      cubeThreeEmptyBlockPartition_two, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> decide

/-- Block cardinalities `(2, 2, 0)` of `cubeThreeEmptyBlockPartition`. -/
theorem ncard_cubeThreeEmptyBlockPartition :
    (cubeThreeEmptyBlockPartition 0).ncard = 2 ∧
      (cubeThreeEmptyBlockPartition 1).ncard = 2 ∧
      (cubeThreeEmptyBlockPartition 2).ncard = 0 := by
  have hcoe : ∀ i : Fin 3, (cubeThreeEmptyBlockPartition i).ncard =
      (Finset.univ.filter fun u : Fin 3 → Bool ↦
        Odd (hammingDist u (fun _ ↦ false)) ∧
          (if i = 0 then u 1 = u 2 else if i = 1 then u 1 ≠ u 2 else False)).card := by
    intro i
    let F := Finset.univ.filter fun u : Fin 3 → Bool ↦
      Odd (hammingDist u (fun _ ↦ false)) ∧
        (if i = 0 then u 1 = u 2 else if i = 1 then u 1 ≠ u 2 else False)
    have himg : Subtype.val '' cubeThreeEmptyBlockPartition i = (F : Set (Fin 3 → Bool)) := by
      ext v
      fin_cases i <;> simp [F, and_comm]
    rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, himg, Set.ncard_coe_finset]
  rw [hcoe 0, hcoe 1, hcoe 2]
  decide

private lemma cubeThree_odd_flip12 :
    ∀ v : Fin 3 → Bool, Odd (hammingDist v (fun _ ↦ false)) →
      Odd (hammingDist (fun j : Fin 3 ↦ if j = 0 then v 0 else !v j) (fun _ ↦ false)) := by
  decide

private lemma cubeThree_hammingDist_flip12 :
    ∀ v : Fin 3 → Bool,
      hammingDist v (fun j : Fin 3 ↦ if j = 0 then v 0 else !v j) = 2 := by
  decide

private lemma cubeThree_eq_flip12_zero :
    ∀ v yv : Fin 3 → Bool,
      Odd (hammingDist v (fun _ ↦ false)) →
      Odd (hammingDist yv (fun _ ↦ false)) →
      v 1 = v 2 → yv 1 = yv 2 → hammingDist v yv = 2 →
      yv = (fun j : Fin 3 ↦ if j = 0 then v 0 else !v j) := by
  intro v yv h1 h2 h3 h4 h5; funext j
  revert v yv j h1 h2 h3 h4 h5; decide

private lemma cubeThree_eq_flip12_one :
    ∀ v yv : Fin 3 → Bool,
      Odd (hammingDist v (fun _ ↦ false)) →
      Odd (hammingDist yv (fun _ ↦ false)) →
      v 1 ≠ v 2 → yv 1 ≠ yv 2 → hammingDist v yv = 2 →
      yv = (fun j : Fin 3 ↦ if j = 0 then v 0 else !v j) := by
  intro v yv h1 h2 h3 h4 h5; funext j
  revert v yv j h1 h2 h3 h4 h5; decide

/-- The `(2, 2, 0)` partition `cubeThreeEmptyBlockPartition` is an odd extremal partition
for `q = 3` (`d = 2 * 3 - 3 = 3`). -/
theorem isOddExtremalPartition_cubeThreeEmptyBlockPartition :
    IsOddExtremalPartition 3 cubeThreeEmptyBlockPartition := by
  rw [isOddExtremalPartition_iff]
  refine ⟨?_, fun i hne ↦ ?_⟩
  · rw [← defenderBlock_cubeThreeEmptyBlockColoring]
    exact isOrderedNearPartition_defenderBlock cubeThreeEmptyBlockColoring
  · fin_cases i
    · change ((halvedOddCube 3).induce (cubeThreeEmptyBlockPartition 0)).CliqueFree 3 ∧
        ((halvedOddCube 3).induce (cubeThreeEmptyBlockPartition 0)).IsRegularOfDegree 1
      refine ⟨?_, fun z ↦ ?_⟩
      · classical
        refine cliqueFree_of_card_lt ?_
        have hc : Fintype.card (cubeThreeEmptyBlockPartition 0) = 2 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
            ncard_cubeThreeEmptyBlockPartition.1]
        omega
      · rw [degree_eq_one_iff_existsUnique_adj]
        obtain ⟨⟨v, hv_odd⟩, hz0⟩ := z
        let wv : Fin 3 → Bool := fun j ↦ if j = 0 then v 0 else !v j
        have hw_odd : wv ∈ oddParity 3 :=
          mem_oddParity.mpr (cubeThree_odd_flip12 v (mem_oddParity.mp hv_odd))
        have hw0 : ⟨wv, hw_odd⟩ ∈ cubeThreeEmptyBlockPartition 0 :=
          mem_cubeThreeEmptyBlockPartition_zero.mpr
            (congrArg Bool.not (mem_cubeThreeEmptyBlockPartition_zero.mp hz0))
        refine ⟨⟨⟨wv, hw_odd⟩, hw0⟩, ?_, fun y hy ↦ ?_⟩
        · exact (halvedOddCube_adj _ _).mpr (cubeThree_hammingDist_flip12 v)
        · obtain ⟨⟨yv, hyv_odd⟩, hy0⟩ := y
          refine Subtype.ext (Subtype.ext ?_)
          exact cubeThree_eq_flip12_zero v yv (mem_oddParity.mp hv_odd)
            (mem_oddParity.mp hyv_odd) (mem_cubeThreeEmptyBlockPartition_zero.mp hz0)
            (mem_cubeThreeEmptyBlockPartition_zero.mp hy0) ((halvedOddCube_adj _ _).mp hy)
    · change ((halvedOddCube 3).induce (cubeThreeEmptyBlockPartition 1)).CliqueFree 3 ∧
        ((halvedOddCube 3).induce (cubeThreeEmptyBlockPartition 1)).IsRegularOfDegree 1
      refine ⟨?_, fun z ↦ ?_⟩
      · classical
        refine cliqueFree_of_card_lt ?_
        have hc : Fintype.card (cubeThreeEmptyBlockPartition 1) = 2 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
            ncard_cubeThreeEmptyBlockPartition.2.1]
        omega
      · rw [degree_eq_one_iff_existsUnique_adj]
        obtain ⟨⟨v, hv_odd⟩, hz1⟩ := z
        let wv : Fin 3 → Bool := fun j ↦ if j = 0 then v 0 else !v j
        have hw_odd : wv ∈ oddParity 3 :=
          mem_oddParity.mpr (cubeThree_odd_flip12 v (mem_oddParity.mp hv_odd))
        have hw1 : ⟨wv, hw_odd⟩ ∈ cubeThreeEmptyBlockPartition 1 := by
          rw [mem_cubeThreeEmptyBlockPartition_one]
          change (!v 1) ≠ (!v 2)
          simpa using mem_cubeThreeEmptyBlockPartition_one.mp hz1
        refine ⟨⟨⟨wv, hw_odd⟩, hw1⟩, ?_, fun y hy ↦ ?_⟩
        · exact (halvedOddCube_adj _ _).mpr (cubeThree_hammingDist_flip12 v)
        · obtain ⟨⟨yv, hyv_odd⟩, hy1⟩ := y
          refine Subtype.ext (Subtype.ext ?_)
          exact cubeThree_eq_flip12_one v yv (mem_oddParity.mp hv_odd)
            (mem_oddParity.mp hyv_odd) (mem_cubeThreeEmptyBlockPartition_one.mp hz1)
            (mem_cubeThreeEmptyBlockPartition_one.mp hy1) ((halvedOddCube_adj _ _).mp hy)
    · change (cubeThreeEmptyBlockPartition 2).Nonempty at hne
      rw [cubeThreeEmptyBlockPartition_two] at hne
      exact (Set.not_nonempty_empty hne).elim

/-- `cubeThreeEmptyBlockColoring` coincides with the canonical extension of
`cubeThreeEmptyBlockPartition` and is an extremal pair-defensive `3`-colouring of `Q_3` with
defender-block sizes `2, 2, 0`. -/
theorem extendOddPartition_cubeThreeEmptyBlockPartition :
    extendOddPartition (by decide : 2 ≤ 3) (Fintype.card_fin 3)
      cubeThreeEmptyBlockPartition isOddExtremalPartition_cubeThreeEmptyBlockPartition =
      cubeThreeEmptyBlockColoring := by
  funext v
  by_cases hv : v ∈ evenParity 3
  · rw [extendOddPartition_eq_iff_of_mem_evenParity (by decide) (Fintype.card_fin 3)
      isOddExtremalPartition_cubeThreeEmptyBlockPartition hv]
    have hve : Even (hammingDist v (fun _ ↦ false)) := hv
    simp [hve]
  · have hvo : v ∈ oddParity 3 := by simpa [oddParity_eq_compl_evenParity] using hv
    rw [extendOddPartition_eq_iff_of_mem_oddParity (by decide) (Fintype.card_fin 3)
      isOddExtremalPartition_cubeThreeEmptyBlockPartition hvo,
      ← defenderBlock_cubeThreeEmptyBlockColoring, mem_defenderBlock]

theorem isDefensiveSilver_cubeThreeEmptyBlockColoring :
    IsDefensiveSilver (hypercubeGraph 3) (evenParity 3) 2 cubeThreeEmptyBlockColoring := by
  rw [← extendOddPartition_cubeThreeEmptyBlockPartition]
  exact isDefensiveSilver_extendOddPartition (by decide : 2 ≤ 3) (Fintype.card_fin 3)
    isOddExtremalPartition_cubeThreeEmptyBlockPartition

/-- Counterpart on `Q_3` with `evenParity 3` as the defender parity (`I = oddParity 3`),
matching `B_1 = {000, 011}`, `B_2 = {101, 110}`, `B_3 = ∅` via `flipCoordIso 0`. -/
theorem isDefensiveSilver_cubeThreeEvenDefenderColoring :
    IsDefensiveSilver (hypercubeGraph 3) (oddParity 3) 2
      (cubeThreeEmptyBlockColoring ∘ flipCoordIso 0) ∧
    (evenParity 3 ∩ (cubeThreeEmptyBlockColoring ∘ flipCoordIso 0) ⁻¹' {0}) =
      {![false, false, false], ![false, true, true]} ∧
    (evenParity 3 ∩ (cubeThreeEmptyBlockColoring ∘ flipCoordIso 0) ⁻¹' {1}) =
      {![true, false, true], ![true, true, false]} ∧
    (evenParity 3 ∩ (cubeThreeEmptyBlockColoring ∘ flipCoordIso 0) ⁻¹' {2}) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← preimage_flipCoordIso_evenParity 0]
    exact isDefensiveSilver_cubeThreeEmptyBlockColoring.comap_iso (flipCoordIso 0)
  · ext v
    simp only [Set.mem_inter_iff, mem_evenParity, Set.mem_preimage, Function.comp_apply,
      flipCoordIso_apply, Set.mem_singleton_iff, Set.mem_insert_iff,
      cubeThreeEmptyBlockColoring_apply]
    revert v; decide
  · ext v
    simp only [Set.mem_inter_iff, mem_evenParity, Set.mem_preimage, Function.comp_apply,
      flipCoordIso_apply, Set.mem_singleton_iff, Set.mem_insert_iff,
      cubeThreeEmptyBlockColoring_apply]
    revert v; decide
  · ext v
    simp only [Set.mem_inter_iff, mem_evenParity, Set.mem_preimage, Function.comp_apply,
      flipCoordIso_apply, Set.mem_singleton_iff, Set.notMem_empty, iff_false,
      cubeThreeEmptyBlockColoring_apply]
    revert v; decide

end CubeThreeEmptyBlockExample

end Papers.arxiv_2609_38993

end
