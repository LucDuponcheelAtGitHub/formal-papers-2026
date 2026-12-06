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

public import Papers.arxiv_2609_38993.PairBound
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Set.Card

/-!
# Equality Profile and Halved-Cube Two-Fold Packings

Formalizes the neighbourhood-profile setup, equality-profile lemma, and halved-cube two-fold
packing / degree identities from Section 4 of
*Pair-Defensive Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`) under standard Lean
axioms: open and closed neighbourhood profiles in the odd critical dimension `d = 2q - 3`,
the singleton-defender perfect matching between `I` and `D`, the equivalence between two-fold
radius-one packings and triangle-free induced subgraphs of the halved cube, and the halved-cube
induced degree-sum identity.

## Main declarations

- `Papers.arxiv_2609_38993.attackedBlock`, `Papers.arxiv_2609_38993.defenderBlock`,
  `Papers.arxiv_2609_38993.openBlockCount`, `Papers.arxiv_2609_38993.openProfileCount`,
  `Papers.arxiv_2609_38993.IsOrderedNearPartition`.
- `Papers.arxiv_2609_38993.closedProfile_multiset_odd_critical`,
  `Papers.arxiv_2609_38993.openProfile_multiset_odd_critical`,
  `Papers.arxiv_2609_38993.singletonDefenderEquiv`,
  `Papers.arxiv_2609_38993.singletonDefenderSubgraph`,
  `Papers.arxiv_2609_38993.isPerfectMatching_singletonDefenderSubgraph`.
- `Papers.arxiv_2609_38993.halvedOddCube_is3Clique_iff_exists_common_even_neighbor`,
  `Papers.arxiv_2609_38993.induce_halvedOddCube_cliqueFree_three_iff`,
  `Papers.arxiv_2609_38993.two_mul_degree_induce_halvedOddCube`.

## Source correspondence

- Section setup (L991–1024): `attackedBlock`, `defenderBlock`, `openBlockCount`,
  `openProfileCount`, `IsOrderedNearPartition`.
- Lemma 4.1: `closedProfile_multiset_odd_critical`,
  `openProfile_multiset_odd_critical`, `existsUnique_ne_self_isSingletonIncidence_odd_critical`,
  `existsUnique_openProfileCount_eq_one_odd_critical`, `singletonDefenderEquiv`,
  `singletonDefenderSubgraph`, `isPerfectMatching_singletonDefenderSubgraph`.
- Two-fold packing & halved-cube degree identity (L1109–1128, L1142–1154, L1234–1240):
  `halvedOddCube_is3Clique_iff_exists_common_even_neighbor`,
  `induce_halvedOddCube_cliqueFree_three_iff`, `two_mul_degree_induce_halvedOddCube`.

## Formalization Notes

None.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2609_38993

section OpenProfileAndNearPartitions

variable {X α : Type*} {d : ℕ}

instance instDecidablePredMemEvenParity (d : ℕ) : DecidablePred (· ∈ evenParity d) :=
  fun x ↦ inferInstanceAs (Decidable (Even (hammingDist x (fun _ ↦ false))))

instance instDecidablePredMemOddParity (d : ℕ) : DecidablePred (· ∈ oddParity d) :=
  fun x ↦ inferInstanceAs (Decidable (Odd (hammingDist x (fun _ ↦ false))))

/-- Attacked part `A_i = C_i ∩ I` of colour `i`, viewed as a subset of `evenParity d`. -/
def attackedBlock (c : (Fin d → Bool) → α) (i : α) : Set (evenParity d) := {x | c x.1 = i}

theorem attackedBlock_def (c : (Fin d → Bool) → α) (i : α) :
    attackedBlock c i = {x | c x.1 = i} := by rfl

@[simp, grind =]
theorem mem_attackedBlock {c : (Fin d → Bool) → α} {i : α} {x : evenParity d} :
    x ∈ attackedBlock c i ↔ c x.1 = i := by rfl

/-- Defender part `B_i = C_i ∩ D` of colour `i`, viewed as a subset of `oddParity d`. -/
def defenderBlock (c : (Fin d → Bool) → α) (i : α) : Set (oddParity d) := {u | c u.1 = i}

theorem defenderBlock_def (c : (Fin d → Bool) → α) (i : α) :
    defenderBlock c i = {u | c u.1 = i} := by rfl

@[simp, grind =]
theorem mem_defenderBlock {c : (Fin d → Bool) → α} {i : α} {u : oddParity d} :
    u ∈ defenderBlock c i ↔ c u.1 = i := by rfl

/-- Decomposing the full colour class `C_i` across the parity bipartition gives
`|C_i| = |A_i| + |B_i|`. -/
theorem ncard_preimage_eq_add_ncard_blocks (c : (Fin d → Bool) → α) (i : α) :
    (c ⁻¹' {i}).ncard = (attackedBlock c i).ncard + (defenderBlock c i).ncard := by
  have hsplit : c ⁻¹' {i} =
      (Subtype.val '' attackedBlock c i) ∪ (Subtype.val '' defenderBlock c i) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_image,
      Subtype.exists, mem_attackedBlock, mem_defenderBlock]
    refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
    · rcases Set.mem_union _ _ _ |>.mp (evenParity_union_oddParity d ▸ Set.mem_univ v) with h | h
      · exact Or.inl ⟨v, h, hv, rfl⟩
      · exact Or.inr ⟨v, h, hv, rfl⟩
    · rcases h with ⟨w, _, hw, rfl⟩ | ⟨w, _, hw, rfl⟩ <;> exact hw
  have hdisj : Disjoint (Subtype.val '' attackedBlock c i)
      (Subtype.val '' defenderBlock c i) := by
    refine Set.disjoint_left.mpr fun _ ⟨x, _, hxv⟩ ⟨u, _, huv⟩ ↦ ?_
    exact Set.disjoint_left.mp (disjoint_evenParity_oddParity d) (hxv ▸ x.2) (huv ▸ u.2)
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.coe_injective,
    Set.ncard_image_of_injective _ Subtype.coe_injective]

/-- Number of neighbours of `x` in `Q_d` belonging to a defender subset `B ⊆ oddParity d`. -/
noncomputable def openBlockCount (B : Set (oddParity d)) (x : Fin d → Bool) : ℕ :=
  {u : oddParity d | u ∈ B ∧ (hypercubeGraph d).Adj x u.1}.ncard

theorem openBlockCount_def (B : Set (oddParity d)) (x : Fin d → Bool) :
    openBlockCount B x = {u : oddParity d | u ∈ B ∧ (hypercubeGraph d).Adj x u.1}.ncard := by rfl

theorem openBlockCount_eq_card_filter (B : Set (oddParity d)) (x : Fin d → Bool)
    [DecidablePred fun u : oddParity d ↦ u ∈ B ∧ (hypercubeGraph d).Adj x u.1] :
    openBlockCount B x =
      (Finset.univ.filter fun u : oddParity d ↦ u ∈ B ∧ (hypercubeGraph d).Adj x u.1).card := by
  rw [openBlockCount_def]
  have hcoe : ((Finset.univ.filter fun u : oddParity d ↦
      u ∈ B ∧ (hypercubeGraph d).Adj x u.1 : Finset (oddParity d)) : Set (oddParity d)) =
      {u : oddParity d | u ∈ B ∧ (hypercubeGraph d).Adj x u.1} := by ext u; simp
  rw [← hcoe, Set.ncard_coe_finset]

@[simp, grind =]
theorem openBlockCount_empty (x : Fin d → Bool) :
    openBlockCount (∅ : Set (oddParity d)) x = 0 := by simp [openBlockCount_def]

theorem openBlockCount_eq_zero_iff {B : Set (oddParity d)} {x : Fin d → Bool} :
    openBlockCount B x = 0 ↔ ∀ u ∈ B, ¬ (hypercubeGraph d).Adj x u.1 := by
  rw [openBlockCount_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

theorem openBlockCount_eq_one_iff {B : Set (oddParity d)} {x : Fin d → Bool} :
    openBlockCount B x = 1 ↔ ∃! u : oddParity d, u ∈ B ∧ (hypercubeGraph d).Adj x u.1 := by
  rw [openBlockCount_def, Set.ncard_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, show u ∈ {w | w ∈ B ∧ (hypercubeGraph d).Adj x w.1} from hu ▸ Set.mem_singleton u,
      fun w hw ↦ Set.mem_singleton_iff.mp (hu ▸ hw)⟩
  · rintro ⟨u, hu, huniq⟩
    refine ⟨u, Set.ext fun w ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hu⟩

theorem one_le_openBlockCount_of_mem_of_adj {B : Set (oddParity d)} {u : oddParity d}
    (hu : u ∈ B) {x : Fin d → Bool} (hadj : (hypercubeGraph d).Adj x u.1) :
    1 ≤ openBlockCount B x := by
  rw [openBlockCount_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu, hadj⟩

/-- Open-neighbourhood colour multiplicity `n_i(x) = |N(x) ∩ B_i|` of defender colour `i`. -/
noncomputable def openProfileCount (c : (Fin d → Bool) → α) (x : Fin d → Bool) (i : α) : ℕ :=
  openBlockCount (defenderBlock c i) x

theorem openProfileCount_def (c : (Fin d → Bool) → α) :
    openProfileCount c = fun x i ↦ openBlockCount (defenderBlock c i) x := by rfl

@[simp, grind =]
theorem openProfileCount_apply (c : (Fin d → Bool) → α) (x : Fin d → Bool) (i : α) :
    openProfileCount c x i = openBlockCount (defenderBlock c i) x := by rfl

private lemma mem_oddParity_of_mem_evenParity_of_adj {x z : Fin d → Bool}
    (hx : x ∈ evenParity d) (hadj : (hypercubeGraph d).Adj x z) : z ∈ oddParity d := by
  rcases (isBipartiteWith_evenParity_oddParity d).mem_of_adj hadj with ⟨_, hz⟩ | ⟨hx', _⟩
  · exact hz
  · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity d) hx hx').elim

/-- For an attacked vertex `x ∈ evenParity d`, every neighbour of `x` lies in `oddParity d`, so
`openProfileCount c x i` equals `|N(x) ∩ C_i|`. -/
theorem openProfileCount_eq_ncard_neighborSet_inter (c : (Fin d → Bool) → α)
    {x : Fin d → Bool} (hx : x ∈ evenParity d) (i : α) :
    openProfileCount c x i = ((hypercubeGraph d).neighborSet x ∩ c ⁻¹' {i}).ncard := by
  rw [openProfileCount_apply, openBlockCount_def]
  have himg : Subtype.val '' {u : oddParity d | u ∈ defenderBlock c i ∧
      (hypercubeGraph d).Adj x u.1} = (hypercubeGraph d).neighborSet x ∩ c ⁻¹' {i} := by
    ext z
    simp only [Set.mem_image, Subtype.exists, mem_defenderBlock, Set.mem_ofPred_eq,
      Set.mem_inter_iff, mem_neighborSet, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, ⟨hcz, hadj⟩, rfl⟩ ↦ ⟨hadj, hcz⟩,
      fun ⟨hadj, hcz⟩ ↦ ⟨z, mem_oddParity_of_mem_evenParity_of_adj hx hadj, ⟨hcz, hadj⟩, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]

/-- Relation between closed and open profiles at an attacked vertex `x ∈ evenParity d`:
`a_i(x) = n_i(x) + [c(x) = i]`. -/
theorem closedProfileCount_eq_openProfileCount_add_ite [DecidableEq α]
    (c : (Fin d → Bool) → α) {x : Fin d → Bool} (hx : x ∈ evenParity d) (i : α) :
    closedProfileCount (hypercubeGraph d) c x i =
      openProfileCount c x i + if c x = i then 1 else 0 := by
  by_cases hxi : c x = i
  · subst hxi
    simp only [↓reduceIte, closedProfileCount_def,
      openProfileCount_eq_ncard_neighborSet_inter c hx]
    have hsplit : (hypercubeGraph d).closedNeighborSet x ∩ c ⁻¹' {c x} =
        insert x ((hypercubeGraph d).neighborSet x ∩ c ⁻¹' {c x}) := by
      ext z
      simp only [Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_insert_iff, mem_neighborSet]
      exact ⟨fun ⟨h, hcz⟩ ↦ h.elim Or.inl fun hadj ↦ Or.inr ⟨hadj, hcz⟩,
        fun h ↦ h.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ rfl⟩) fun ⟨hadj, hcz⟩ ↦ ⟨Or.inr hadj, hcz⟩⟩
    have hnot : x ∉ (hypercubeGraph d).neighborSet x ∩ c ⁻¹' {c x} :=
      fun h ↦ (hypercubeGraph d).loopless.irrefl x h.1
    rw [hsplit, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  · simp only [hxi, ↓reduceIte, add_zero]
    rw [closedProfileCount_eq_ncard_neighborSet_inter_of_ne _ _ _ hxi,
      openProfileCount_eq_ncard_neighborSet_inter c hx]

/-- For `i ≠ c x` and `x ∈ evenParity d`, the closed and open profile counts agree. -/
theorem closedProfileCount_eq_openProfileCount_of_ne (c : (Fin d → Bool) → α)
    {x : Fin d → Bool} (hx : x ∈ evenParity d) {i : α} (hi : i ≠ c x) :
    closedProfileCount (hypercubeGraph d) c x i = openProfileCount c x i := by
  classical
  rw [closedProfileCount_eq_openProfileCount_add_ite c hx i,
    ite_eq_right_iff.mpr fun h ↦ (hi h.symm).elim, add_zero]

/-- In a proper colouring of `Q_d`, the open profile entry of `x`'s own colour vanishes. -/
theorem openProfileCount_self_of_isProperColoring {c : (Fin d → Bool) → α}
    (hc : (hypercubeGraph d).IsProperColoring c) (x : Fin d → Bool) :
    openProfileCount c x (c x) = 0 := by
  rw [openProfileCount_apply, openBlockCount_eq_zero_iff]
  exact fun u hu hadj ↦ hc hadj (mem_defenderBlock.mp hu).symm

/-- An ordered near-partition of `X` indexed by `α`: pairwise disjoint subsets whose union is
all of `X`, allowing empty blocks. -/
def IsOrderedNearPartition (B : α → Set X) : Prop :=
  Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ

theorem isOrderedNearPartition_def (B : α → Set X) :
    IsOrderedNearPartition B = (Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ) := by rfl

@[simp, grind =]
theorem isOrderedNearPartition_iff (B : α → Set X) :
    IsOrderedNearPartition B ↔ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ := by rfl

/-- Every element of `X` belongs to a unique block of an ordered near-partition. -/
theorem IsOrderedNearPartition.existsUnique_mem {B : α → Set X}
    (hB : IsOrderedNearPartition B) (u : X) : ∃! i : α, u ∈ B i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB.2 ▸ Set.mem_univ u)
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hij
  exact Set.disjoint_left.mp (hB.1 hij) hj hi

/-- The defender colour blocks `defenderBlock c` form an ordered near-partition of
`oddParity d`. -/
theorem isOrderedNearPartition_defenderBlock (c : (Fin d → Bool) → α) :
    IsOrderedNearPartition (defenderBlock c) := by
  rw [isOrderedNearPartition_iff]
  refine ⟨fun i j hij ↦ Set.disjoint_left.mpr fun u hui huj ↦
    hij ((mem_defenderBlock.mp hui).symm.trans (mem_defenderBlock.mp huj)), ?_⟩
  ext u; simp

/-- Summing `openBlockCount (B i) x` across an ordered near-partition of `oddParity d` at any
attacked vertex `x ∈ evenParity d` recovers `deg(x) = d`. -/
theorem sum_openBlockCount_eq_of_isOrderedNearPartition [Fintype α]
    {B : α → Set (oddParity d)} (hB : IsOrderedNearPartition B)
    {x : Fin d → Bool} (hx : x ∈ evenParity d) :
    ∑ i : α, openBlockCount (B i) x = d := by
  classical
  let idx : oddParity d → α := fun u ↦ (hB.existsUnique_mem u).choose
  have hidx_iff : ∀ (u : oddParity d) (i : α), idx u = i ↔ u ∈ B i := fun u i ↦
    ⟨fun h ↦ h ▸ (hB.existsUnique_mem u).choose_spec.1,
      fun hu ↦ ((hB.existsUnique_mem u).choose_spec.2 i hu).symm⟩
  let Nodd : Finset (oddParity d) := Finset.univ.filter fun u : oddParity d ↦
    (hypercubeGraph d).Adj x u.1
  have hfib : ∀ i : α, openBlockCount (B i) x = (Nodd.filter fun u ↦ idx u = i).card := by
    intro i; rw [openBlockCount_eq_card_filter]; congr 1; ext u; simp [Nodd, hidx_iff, and_comm]
  simp_rw [hfib]
  rw [(Finset.card_eq_sum_card_fiberwise (f := idx) (t := Finset.univ) fun _ _ ↦
    Finset.mem_univ _).symm]
  have hcard : Nodd.card = ((hypercubeGraph d).neighborFinset x).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
    · exact (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hu).2
    · have hadj : (hypercubeGraph d).Adj x z := (mem_neighborFinset _ _ _).mp hz
      exact ⟨⟨z, mem_oddParity_of_mem_evenParity_of_adj hx hadj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  rw [hcard, card_neighborFinset_eq_degree, degree_hypercubeGraph]

end OpenProfileAndNearPartitions

section EqualityProfile

variable {α : Type*}

private lemma card_singletonIncidence_colors_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) :
    (Finset.univ.filter fun i : α ↦
      closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1).card = 2 := by
  set S1 := Finset.univ.filter fun i : α ↦
    closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1
  set S2 := Finset.univ.filter fun i : α ↦
    closedProfileCount (hypercubeGraph (2 * q - 3)) c x i ≠ 1
  have hpart : S1.card + S2.card = q := by
    simpa [S1, S2, hα] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α))
      (fun i : α ↦ closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1)
  have hsum : ∑ i : α, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i =
      (2 * q - 3) + 1 :=
    sum_closedProfileCount_eq_of_isRegularOfDegree
      (isRegularOfDegree_hypercubeGraph (2 * q - 3)) c x
  have hsplit : ∑ i : α, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i =
      (∑ i ∈ S1, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i) +
        ∑ i ∈ S2, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i := by
    simpa [S1, S2] using (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
      (fun i : α ↦ closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1)
      (fun i : α ↦ closedProfileCount (hypercubeGraph (2 * q - 3)) c x i)).symm
  have hS1_sum : ∑ i ∈ S1, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = S1.card := by
    calc ∑ i ∈ S1, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i
        = ∑ _i ∈ S1, 1 := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = S1.card := by simp
  have hS2_sum : ∑ i ∈ S2, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i =
      2 * S2.card := by
    calc ∑ i ∈ S2, closedProfileCount (hypercubeGraph (2 * q - 3)) c x i
        = ∑ _i ∈ S2, 2 := Finset.sum_congr rfl fun i hi ↦ by
            rcases closedProfileCount_eq_one_or_two_odd_critical hq hα hc hx i with h1 | h2
            · exact ((Finset.mem_filter.mp hi).2 h1).elim
            · exact h2
      _ = 2 * S2.card := by simp [mul_comm]
  rw [hsplit, hS1_sum, hS2_sum] at hsum
  omega

/-- Every closed profile `(|N[x] ∩ C_i|)_{i : α}` (`x ∈ evenParity (2q - 3)`) in an extremal
`q`-colouring of `Q_{2q-3}` is a permutation of `(1, 1, 2, ..., 2)`. -/
theorem closedProfile_multiset_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) :
    Finset.univ.val.map (fun i : α ↦ closedProfileCount (hypercubeGraph (2 * q - 3)) c x i) =
      1 ::ₘ 1 ::ₘ Multiset.replicate (q - 2) 2 := by
  classical
  have hc1 := card_singletonIncidence_colors_odd_critical hq hα hc hx
  have hpart : (Finset.univ.filter fun i : α ↦
        closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1).card +
      (Finset.univ.filter fun i : α ↦
        closedProfileCount (hypercubeGraph (2 * q - 3)) c x i ≠ 1).card = q := by
    simpa [hα] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α))
      (fun i : α ↦ closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1)
  have hc2 : (Finset.univ.filter fun i : α ↦
      closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 2).card = q - 2 := by
    have heq : (Finset.univ.filter fun i : α ↦
        closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 2) =
        Finset.univ.filter fun i : α ↦
          closedProfileCount (hypercubeGraph (2 * q - 3)) c x i ≠ 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases closedProfileCount_eq_one_or_two_odd_critical hq hα hc hx i with h | h <;> omega
    rw [heq]
    omega
  rw [Multiset.ext]
  intro k
  rw [Multiset.count_map]
  change (Finset.univ.filter fun i : α ↦
    k = closedProfileCount (hypercubeGraph (2 * q - 3)) c x i).card =
    Multiset.count k (1 ::ₘ 1 ::ₘ Multiset.replicate (q - 2) 2)
  have hswap : (Finset.univ.filter fun i : α ↦
      k = closedProfileCount (hypercubeGraph (2 * q - 3)) c x i) =
      Finset.univ.filter fun i : α ↦
        closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = k := by ext i; simp [eq_comm]
  rw [hswap]
  by_cases hk1 : k = 1
  · subst hk1; rw [hc1]; simp [Multiset.count_replicate]
  · by_cases hk2 : k = 2
    · subst hk2; rw [hc2]; simp
    · have hempty : (Finset.univ.filter fun i : α ↦
          closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = k) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rcases closedProfileCount_eq_one_or_two_odd_critical hq hα hc hx i with h | h <;> omega
      rw [hempty]; simp [Multiset.count_replicate, hk1, Ne.symm hk2]

/-- In an extremal `q`-colouring of `Q_{2q-3}`, besides `c x` itself there is a unique colour
`i ≠ c x` forming a singleton incidence at `x ∈ evenParity (2q - 3)`. -/
theorem existsUnique_ne_self_isSingletonIncidence_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) :
    ∃! i : α, i ≠ c x ∧ IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x i := by
  classical
  have hc1 := card_singletonIncidence_colors_odd_critical hq hα hc hx
  set S1 := Finset.univ.filter fun i : α ↦
    closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1
  have hcx : c x ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    closedProfileCount_self_of_isProperColoring hc.proper x⟩
  have hcard1 : (S1.erase (c x)).card = 1 := by
    have herase := Finset.card_erase_add_one hcx; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
  have himem : i ∈ S1.erase (c x) := hi ▸ Finset.mem_singleton_self i
  refine ⟨i, ⟨(Finset.mem_erase.mp himem).1,
    (isSingletonIncidence_iff _ _ _ _).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp himem).2).2⟩,
    fun j ⟨hjne, hjs⟩ ↦ ?_⟩
  have hjmem : j ∈ S1.erase (c x) := Finset.mem_erase.mpr ⟨hjne,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isSingletonIncidence_iff _ _ _ _).mp hjs⟩⟩
  exact Finset.mem_singleton.mp (hi ▸ hjmem)

/-- At an attacked vertex `x ∈ evenParity d` in a pair-defensive colouring,
`openProfileCount c x i = 0` iff `i = c x`. -/
theorem openProfileCount_eq_zero_iff_eq_self {d : ℕ} {c : (Fin d → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph d) (evenParity d) 2 c)
    {x : Fin d → Bool} (hx : x ∈ evenParity d) (i : α) :
    openProfileCount c x i = 0 ↔ i = c x := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ openProfileCount_self_of_isProperColoring hc.proper x⟩
  by_contra hne
  have hge1 := one_le_closedProfileCount hc (by omega) hx i
  rw [closedProfileCount_eq_openProfileCount_of_ne c hx hne, h0] at hge1; omega

/-- At `x ∈ evenParity d`, `openProfileCount c x i = 1` iff `i ≠ c x` and `(x, i)` is a
singleton incidence. -/
theorem openProfileCount_eq_one_iff_isSingletonIncidence {d : ℕ}
    {c : (Fin d → Bool) → α} (hc : (hypercubeGraph d).IsProperColoring c)
    {x : Fin d → Bool} (hx : x ∈ evenParity d) (i : α) :
    openProfileCount c x i = 1 ↔
      i ≠ c x ∧ IsSingletonIncidence (hypercubeGraph d) c x i := by
  by_cases hne : i = c x
  · subst hne; rw [openProfileCount_self_of_isProperColoring hc x]; simp
  · rw [isSingletonIncidence_iff, closedProfileCount_eq_openProfileCount_of_ne c hx hne]
    simp [hne]

/-- Every attacked vertex `x ∈ evenParity (2q - 3)` in an extremal `q`-colouring has a unique
colour `i` with `openProfileCount c x i = 1`. -/
theorem existsUnique_openProfileCount_eq_one_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) :
    ∃! i : α, openProfileCount c x i = 1 := by
  simp_rw [openProfileCount_eq_one_iff_isSingletonIncidence hc.proper hx]
  exact existsUnique_ne_self_isSingletonIncidence_odd_critical hq hα hc hx

/-- Every open profile `(n_i(x))_{i : α}` (`x ∈ evenParity (2q - 3)`) in an extremal
`q`-colouring of `Q_{2q-3}` is a permutation of `(0, 1, 2, ..., 2)`. -/
theorem openProfile_multiset_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) :
    Finset.univ.val.map (fun i : α ↦ openProfileCount c x i) =
      0 ::ₘ 1 ::ₘ Multiset.replicate (q - 2) 2 := by
  classical
  have hval : ∀ i : α,
      openProfileCount c x i = 0 ∨ openProfileCount c x i = 1 ∨ openProfileCount c x i = 2 := by
    intro i
    by_cases hne : i = c x
    · subst hne; exact Or.inl (openProfileCount_self_of_isProperColoring hc.proper x)
    · have hcl := closedProfileCount_eq_one_or_two_odd_critical hq hα hc hx i
      rw [closedProfileCount_eq_openProfileCount_of_ne c hx hne] at hcl; omega
  have hc0 : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = 0).card = 1 := by
    have heq : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = 0) = {c x} := by
      ext i; simp_rw [openProfileCount_eq_zero_iff_eq_self hc hx]; simp
    rw [heq, Finset.card_singleton]
  have hc1 : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = 1).card = 1 := by
    obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_openProfileCount_eq_one_odd_critical hq hα hc hx
    have heq : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = 1) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq i h, fun h ↦ h ▸ hi₀⟩
    rw [heq, Finset.card_singleton]
  have hc2 : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = 2).card = q - 2 := by
    have h2iff : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = 2) =
        Finset.univ.filter fun i : α ↦
          closedProfileCount (hypercubeGraph (2 * q - 3)) c x i ≠ 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hne : i = c x
      · subst hne
        rw [openProfileCount_self_of_isProperColoring hc.proper x,
          closedProfileCount_self_of_isProperColoring hc.proper x]; simp
      · rw [closedProfileCount_eq_openProfileCount_of_ne c hx hne]
        rcases hval i with h0 | h1 | h2
        · exact (hne ((openProfileCount_eq_zero_iff_eq_self hc hx i).mp h0)).elim
        · omega
        · omega
    have hpart : (Finset.univ.filter fun i : α ↦
          closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1).card +
        (Finset.univ.filter fun i : α ↦
          closedProfileCount (hypercubeGraph (2 * q - 3)) c x i ≠ 1).card = q := by
      simpa [hα] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun i : α ↦ closedProfileCount (hypercubeGraph (2 * q - 3)) c x i = 1)
    have hcs := card_singletonIncidence_colors_odd_critical hq hα hc hx
    rw [h2iff]; omega
  rw [Multiset.ext]; intro k; rw [Multiset.count_map]
  change (Finset.univ.filter fun i : α ↦ k = openProfileCount c x i).card =
    Multiset.count k (0 ::ₘ 1 ::ₘ Multiset.replicate (q - 2) 2)
  have hswap : (Finset.univ.filter fun i : α ↦ k = openProfileCount c x i) =
      Finset.univ.filter fun i : α ↦ openProfileCount c x i = k := by ext i; simp [eq_comm]
  rw [hswap]
  by_cases hk0 : k = 0
  · subst hk0; rw [hc0]; simp [Multiset.count_replicate]
  · by_cases hk1 : k = 1
    · subst hk1; rw [hc1]; simp [Multiset.count_replicate]
    · by_cases hk2 : k = 2
      · subst hk2; rw [hc2]; simp
      · have hempty : (Finset.univ.filter fun i : α ↦ openProfileCount c x i = k) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rcases hval i with h | h | h <;> omega
        rw [hempty]; simp [Multiset.count_replicate, hk0, hk1, Ne.symm hk2]

/-- In an extremal `q`-colouring of `Q_{2q-3}`, every open profile entry at
`x ∈ evenParity (2q - 3)` is at most `2`. -/
theorem openProfileCount_le_two_odd_critical {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    {x : Fin (2 * q - 3) → Bool} (hx : x ∈ evenParity (2 * q - 3)) (i : α) :
    openProfileCount c x i ≤ 2 := by
  by_cases hne : i = c x
  · subst hne; rw [openProfileCount_self_of_isProperColoring hc.proper x]; omega
  · have hcl := closedProfileCount_eq_one_or_two_odd_critical hq hα hc hx i
    rw [closedProfileCount_eq_openProfileCount_of_ne c hx hne] at hcl; omega

/-- Every attacked vertex `x : evenParity (2q - 3)` has a unique adjacent defender
`u : oddParity (2q - 3)` whose colour forms a singleton incidence at `x`. -/
theorem existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    ∃! u : oddParity (2 * q - 3),
      (hypercubeGraph (2 * q - 3)).Adj x.1 u.1 ∧
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1 (c u.1) := by
  obtain ⟨i, ⟨hine, his⟩, hiuniq⟩ :=
    existsUnique_ne_self_isSingletonIncidence_odd_critical hq hα hc x.2
  let z := uniqueDefender (hypercubeGraph (2 * q - 3)) c x.1 i his
  have hcz : c z = i := color_uniqueDefender his
  have hzN : z ∈ (hypercubeGraph (2 * q - 3)).closedNeighborSet x.1 :=
    uniqueDefender_mem_closedNeighborSet his
  rw [mem_closedNeighborSet] at hzN
  have hadjz : (hypercubeGraph (2 * q - 3)).Adj x.1 z :=
    hzN.resolve_left fun hzx ↦ hine (hzx ▸ hcz).symm
  refine ⟨⟨z, mem_oddParity_of_mem_evenParity_of_adj x.2 hadjz⟩, ⟨hadjz, hcz.symm ▸ his⟩,
    fun u ⟨hadju, hus⟩ ↦ Subtype.ext ?_⟩
  exact eq_uniqueDefender_of_mem his (Or.inr hadju)
    (hiuniq (c u.1) ⟨fun h ↦ hc.proper hadju h.symm, hus⟩)

/-- Bijection between `evenParity (2q - 3)` and `oddParity (2q - 3)` sending each attacked vertex
`x` to its unique adjacent singleton defender in `D`. -/
noncomputable def singletonDefenderEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    evenParity (2 * q - 3) ≃ oddParity (2 * q - 3) where
  toFun x :=
    (existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity hq hα hc x).choose
  invFun u :=
    (existsUnique_evenParity_adj_singletonIncidence_of_mem_oddParity hq hα hc u.2).choose
  left_inv x := by
    set u := (existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity hq hα hc x).choose
    have hu :=
      (existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity hq hα hc x).choose_spec.1
    exact ((existsUnique_evenParity_adj_singletonIncidence_of_mem_oddParity
      hq hα hc u.2).choose_spec.2 x hu).symm
  right_inv u := by
    set x :=
      (existsUnique_evenParity_adj_singletonIncidence_of_mem_oddParity hq hα hc u.2).choose
    have hx :=
      (existsUnique_evenParity_adj_singletonIncidence_of_mem_oddParity
        hq hα hc u.2).choose_spec.1
    exact ((existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity
      hq hα hc x).choose_spec.2 u hx).symm

theorem singletonDefenderEquiv_def {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    singletonDefenderEquiv hq hα hc x =
      (existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity hq hα hc x).choose := by rfl

theorem adj_singletonDefenderEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    (hypercubeGraph (2 * q - 3)).Adj x.1 (singletonDefenderEquiv hq hα hc x).1 := by
  exact (existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity
    hq hα hc x).choose_spec.1.1

theorem isSingletonIncidence_singletonDefenderEquiv {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) :
    IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1
      (c (singletonDefenderEquiv hq hα hc x).1) := by
  exact (existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity
    hq hα hc x).choose_spec.1.2

/-- Characterization of `singletonDefenderEquiv` by adjacency and `IsSingletonIncidence`. -/
theorem singletonDefenderEquiv_apply_eq_iff {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) (u : oddParity (2 * q - 3)) :
    singletonDefenderEquiv hq hα hc x = u ↔
      (hypercubeGraph (2 * q - 3)).Adj x.1 u.1 ∧
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1 (c u.1) := by
  refine ⟨?_, fun hu ↦ ((existsUnique_oddParity_adj_singletonIncidence_of_mem_evenParity
    hq hα hc x).choose_spec.2 u hu).symm⟩
  rintro rfl
  exact ⟨adj_singletonDefenderEquiv hq hα hc x,
    isSingletonIncidence_singletonDefenderEquiv hq hα hc x⟩

/-- Equivalent characterization of `singletonDefenderEquiv` via `openProfileCount = 1`. -/
theorem singletonDefenderEquiv_apply_eq_iff_openProfileCount {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) (u : oddParity (2 * q - 3)) :
    singletonDefenderEquiv hq hα hc x = u ↔
      (hypercubeGraph (2 * q - 3)).Adj x.1 u.1 ∧ openProfileCount c x.1 (c u.1) = 1 := by
  rw [singletonDefenderEquiv_apply_eq_iff hq hα hc x u,
    openProfileCount_eq_one_iff_isSingletonIncidence hc.proper x.2]
  exact ⟨fun ⟨hadj, hs⟩ ↦ ⟨hadj, fun h ↦ hc.proper hadj h.symm, hs⟩,
    fun ⟨hadj, _, hs⟩ ↦ ⟨hadj, hs⟩⟩

/-- At `x : evenParity (2q - 3)`, `openProfileCount c x.1 i = 1` if and only if
`singletonDefenderEquiv` maps `x` into `defenderBlock c i`. -/
theorem openProfileCount_eq_one_iff_singletonDefenderEquiv_mem {q : ℕ} (hq : 2 ≤ q)
    [Fintype α] (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (x : evenParity (2 * q - 3)) (i : α) :
    openProfileCount c x.1 i = 1 ↔
      singletonDefenderEquiv hq hα hc x ∈ defenderBlock c i := by
  rw [mem_defenderBlock]
  have hop : openProfileCount c x.1 (c (singletonDefenderEquiv hq hα hc x).1) = 1 :=
    ((singletonDefenderEquiv_apply_eq_iff_openProfileCount hq hα hc x
      (singletonDefenderEquiv hq hα hc x)).mp rfl).2
  refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ hop⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_openProfileCount_eq_one_odd_critical hq hα hc x.2
  exact (huniq _ hop).trans (huniq _ hi).symm

theorem singletonDefenderEquiv_symm_apply_eq_iff {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (u : oddParity (2 * q - 3)) (x : evenParity (2 * q - 3)) :
    (singletonDefenderEquiv hq hα hc).symm u = x ↔
      (hypercubeGraph (2 * q - 3)).Adj x.1 u.1 ∧
        IsSingletonIncidence (hypercubeGraph (2 * q - 3)) c x.1 (c u.1) := by
  rw [Equiv.symm_apply_eq, eq_comm, singletonDefenderEquiv_apply_eq_iff hq hα hc]

/-- Spanning subgraph of `Q_{2q-3}` formed by the singleton-defender edges between
`evenParity (2q - 3)` and `oddParity (2q - 3)`. -/
noncomputable def singletonDefenderSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (hypercubeGraph (2 * q - 3)).Subgraph where
  verts := Set.univ
  Adj v w :=
    (∃ (hv : v ∈ evenParity (2 * q - 3)) (hw : w ∈ oddParity (2 * q - 3)),
      singletonDefenderEquiv hq hα hc ⟨v, hv⟩ = ⟨w, hw⟩) ∨
    (∃ (hv : v ∈ oddParity (2 * q - 3)) (hw : w ∈ evenParity (2 * q - 3)),
      singletonDefenderEquiv hq hα hc ⟨w, hw⟩ = ⟨v, hv⟩)
  adj_sub := by
    rintro v w (⟨hv, hw, heq⟩ | ⟨hv, hw, heq⟩)
    · exact ((singletonDefenderEquiv_apply_eq_iff hq hα hc ⟨v, hv⟩ ⟨w, hw⟩).mp heq).1
    · exact (((singletonDefenderEquiv_apply_eq_iff hq hα hc ⟨w, hw⟩ ⟨v, hv⟩).mp heq).1).symm
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    rintro v w (⟨hv, hw, heq⟩ | ⟨hv, hw, heq⟩)
    · exact Or.inr ⟨hw, hv, heq⟩
    · exact Or.inl ⟨hw, hv, heq⟩⟩

@[simp, grind =]
theorem verts_singletonDefenderSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (singletonDefenderSubgraph hq hα hc).verts = Set.univ := by rfl

@[simp, grind =]
theorem singletonDefenderSubgraph_adj_iff {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c)
    (v w : Fin (2 * q - 3) → Bool) :
    (singletonDefenderSubgraph hq hα hc).Adj v w ↔
      (∃ (hv : v ∈ evenParity (2 * q - 3)) (hw : w ∈ oddParity (2 * q - 3)),
        singletonDefenderEquiv hq hα hc ⟨v, hv⟩ = ⟨w, hw⟩) ∨
      (∃ (hv : v ∈ oddParity (2 * q - 3)) (hw : w ∈ evenParity (2 * q - 3)),
        singletonDefenderEquiv hq hα hc ⟨w, hw⟩ = ⟨v, hv⟩) := by rfl

/-- The singleton defenders in an extremal `q`-colouring of `Q_{2q-3}` define a perfect matching
of `Q_{2q-3}` matching `evenParity (2q - 3)` with `oddParity (2q - 3)`. -/
theorem isPerfectMatching_singletonDefenderSubgraph {q : ℕ} (hq : 2 ≤ q) [Fintype α]
    (hα : Fintype.card α = q) {c : (Fin (2 * q - 3) → Bool) → α}
    (hc : IsDefensiveSilver (hypercubeGraph (2 * q - 3)) (evenParity (2 * q - 3)) 2 c) :
    (singletonDefenderSubgraph hq hα hc).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  rcases Set.mem_union _ _ _ |>.mp (evenParity_union_oddParity (2 * q - 3) ▸ Set.mem_univ v)
    with hv | hv
  · let u := singletonDefenderEquiv hq hα hc ⟨v, hv⟩
    refine ⟨u.1, Or.inl ⟨hv, u.2, rfl⟩, ?_⟩
    rintro w (⟨_, hw, heq⟩ | ⟨hvo, _, _⟩)
    · exact (congrArg Subtype.val heq).symm
    · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hv hvo).elim
  · let x := (singletonDefenderEquiv hq hα hc).symm ⟨v, hv⟩
    have hx : singletonDefenderEquiv hq hα hc x = ⟨v, hv⟩ := Equiv.apply_symm_apply _ _
    refine ⟨x.1, Or.inr ⟨hv, x.2, hx⟩, ?_⟩
    rintro w (⟨hve, _, _⟩ | ⟨_, hw, heq⟩)
    · exact (Set.disjoint_left.mp (disjoint_evenParity_oddParity _) hve hv).elim
    · have hxeq : (⟨w, hw⟩ : evenParity (2 * q - 3)) = x := by
        apply (singletonDefenderEquiv hq hα hc).injective
        exact heq.trans hx.symm
      exact congrArg Subtype.val hxeq

end EqualityProfile

section HalvedCubePackingAndDegree

/-- Three vertices of `oddParity d` form a triangle in `halvedOddCube d` if and only if they are
pairwise distinct and have a common neighbour in `evenParity d`. -/
theorem halvedOddCube_is3Clique_iff_exists_common_even_neighbor {d : ℕ}
    (u v w : oddParity d) :
    (halvedOddCube d).IsNClique 3 ({u, v, w} : Finset (oddParity d)) ↔
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ∃ x ∈ evenParity d,
          (hypercubeGraph d).Adj x u.1 ∧
            (hypercubeGraph d).Adj x v.1 ∧
            (hypercubeGraph d).Adj x w.1 := by
  rw [is3Clique_triple_iff, halvedOddCube_adj, halvedOddCube_adj, halvedOddCube_adj]
  constructor
  · rintro ⟨huv, huw, hvw⟩
    have hne_uv : u ≠ v := fun h ↦ by simp [h] at huv
    have hne_uw : u ≠ w := fun h ↦ by simp [h] at huw
    have hne_vw : v ≠ w := fun h ↦ by simp [h] at hvw
    refine ⟨hne_uv, hne_uw, hne_vw, ?_⟩
    obtain ⟨a, b, hab, hv_eq⟩ := hammingDist_eq_two_iff_exists_flipCoord.mp huv
    have hex : (u.1 a ≠ w.1 a ∧ u.1 b = w.1 b) ∨ (u.1 b ≠ w.1 b ∧ u.1 a = w.1 a) := by
      by_cases ha : u.1 a = w.1 a <;> by_cases hb : u.1 b = w.1 b
      · exfalso
        obtain ⟨c, d', hcd', hw_eq⟩ := hammingDist_eq_two_iff_exists_flipCoord.mp huw
        have huc : u.1 c ≠ w.1 c := by
          rw [hw_eq, @flipCoord_apply_ne d d' c hcd', flipCoord_apply_self]
          exact (Bool.not_ne_self (u.1 c)).symm
        have hca : c ≠ a := fun h ↦ huc (h ▸ ha)
        have hcb : c ≠ b := fun h ↦ huc (h ▸ hb)
        have hsub : ({a, b, c} : Finset (Fin d)) ⊆
            Finset.univ.filter (fun i ↦ v.1 i ≠ w.1 i) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl | rfl
          · rw [hv_eq, ← ha, @flipCoord_apply_ne d b i hab, flipCoord_apply_self]
            exact Bool.not_ne_self _
          · rw [hv_eq, ← hb, flipCoord_apply_self, @flipCoord_apply_ne d a i hab.symm]
            exact Bool.not_ne_self _
          · rw [hv_eq, @flipCoord_apply_ne d b i hcb, @flipCoord_apply_ne d a i hca]
            exact huc
        have hcard3 : ({a, b, c} : Finset (Fin d)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_pair hcb.symm]
        have hle : 3 ≤ hammingDist v.1 w.1 := hcard3 ▸ Finset.card_le_card hsub
        omega
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨ha, hb⟩
      · exfalso
        have hpair : ({a, b} : Finset (Fin d)) ⊆
            Finset.univ.filter (fun i ↦ u.1 i ≠ w.1 i) := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
          · rw [Finset.mem_singleton.mp hi']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
        have hfeq : Finset.univ.filter (fun i ↦ u.1 i ≠ w.1 i) = {a, b} :=
          (Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hab]; exact huw.le)).symm
        have hvw_eq : v.1 = w.1 := by
          ext i
          by_cases hia : i = a
          · subst hia
            rw [hv_eq, @flipCoord_apply_ne d b i hab, flipCoord_apply_self]
            cases h1 : u.1 i <;> cases h2 : w.1 i <;> simp_all
          · by_cases hib : i = b
            · subst hib
              rw [hv_eq, flipCoord_apply_self, @flipCoord_apply_ne d a i hab.symm]
              cases h1 : u.1 i <;> cases h2 : w.1 i <;> simp_all
            · rw [hv_eq, @flipCoord_apply_ne d b i hib, @flipCoord_apply_ne d a i hia]
              by_contra hne
              have him : i ∈ ({a, b} : Finset (Fin d)) :=
                hfeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              simp [hia, hib] at him
        exact hne_vw (Subtype.ext hvw_eq)
    have hcommon : ∀ j₀ j₁ : Fin d, j₀ ≠ j₁ → v.1 = flipCoord j₁ (flipCoord j₀ u.1) →
        u.1 j₀ ≠ w.1 j₀ →
        ∃ x ∈ evenParity d, (hypercubeGraph d).Adj x u.1 ∧
          (hypercubeGraph d).Adj x v.1 ∧ (hypercubeGraph d).Adj x w.1 := by
      intro j₀ j₁ _ hv' huj₀
      refine ⟨flipCoord j₀ u.1, (even_hammingDist_flipCoord_iff j₀ u.1).mpr u.2,
        (adj_flipCoord u.1 j₀).symm, hv' ▸ adj_flipCoord (flipCoord j₀ u.1) j₁, ?_⟩
      rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
      have hfilt : (Finset.univ.filter fun i ↦ flipCoord j₀ u.1 i ≠ w.1 i) =
          (Finset.univ.filter fun i ↦ u.1 i ≠ w.1 i).erase j₀ := by
        ext i
        by_cases hi : i = j₀
        · subst hi; cases h1 : u.1 i <;> cases h2 : w.1 i <;> simp_all
        · simp [hi]
      have hjmem : j₀ ∈ Finset.univ.filter (fun i ↦ u.1 i ≠ w.1 i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj₀⟩
      have herase := Finset.card_erase_add_one hjmem
      rw [hammingDist, hfilt]
      change ((Finset.univ.filter fun i ↦ u.1 i ≠ w.1 i).erase j₀).card = 1
      have hcard2 : (Finset.univ.filter fun i ↦ u.1 i ≠ w.1 i).card = 2 := huw
      omega
    rcases hex with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact hcommon a b hab hv_eq ha
    · exact hcommon b a hab.symm (hv_eq.trans (flipCoord_comm a b u.1).symm) hb
  · rintro ⟨hne_uv, hne_uw, hne_vw, x, _, hxu, hxv, hxw⟩
    have hdist2 : ∀ p q : oddParity d, p ≠ q →
        (hypercubeGraph d).Adj x p.1 → (hypercubeGraph d).Adj x q.1 →
        hammingDist p.1 q.1 = 2 := by
      intro p q hpq hxp hxq
      obtain ⟨jp, hjp⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxp
      obtain ⟨jq, hjq⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxq
      change p.1 = flipCoord jp x at hjp; change q.1 = flipCoord jq x at hjq
      have hne_j : jp ≠ jq := fun h ↦ hpq (Subtype.ext (hjp.trans (h ▸ hjq.symm)))
      rw [show q.1 = flipCoord jq (flipCoord jp p.1) by rw [hjp, flipCoord_self, hjq]]
      exact hammingDist_flipCoord_flipCoord hne_j p.1
    exact ⟨hdist2 u v hne_uv hxu hxv, hdist2 u w hne_uw hxu hxw, hdist2 v w hne_vw hxv hxw⟩

/-- Two-fold radius-one packing / triangle-freeness equivalence: for any `B ⊆ oddParity d`,
the induced subgraph `(halvedOddCube d).induce B` is triangle-free if and only if every
attacked vertex `x ∈ evenParity d` has at most two neighbours in `B`. -/
theorem induce_halvedOddCube_cliqueFree_three_iff {d : ℕ} (B : Set (oddParity d)) :
    ((halvedOddCube d).induce B).CliqueFree 3 ↔
      ∀ x ∈ evenParity d, openBlockCount B x ≤ 2 := by
  classical
  constructor
  · intro hcf x hx
    by_contra hgt
    have hge3 : 3 ≤ (Finset.univ.filter fun u : oddParity d ↦
        u ∈ B ∧ (hypercubeGraph d).Adj x u.1).card := by
      rw [← openBlockCount_eq_card_filter]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hu := (Finset.mem_filter.mp (hTsub (show u ∈ {u, v, w} by simp))).2
    have hv := (Finset.mem_filter.mp (hTsub (show v ∈ {u, v, w} by simp))).2
    have hw := (Finset.mem_filter.mp (hTsub (show w ∈ {u, v, w} by simp))).2
    have hcl3 : (halvedOddCube d).IsNClique 3 {u, v, w} :=
      (halvedOddCube_is3Clique_iff_exists_common_even_neighbor u v w).mpr
        ⟨huv, huw, hvw, x, hx, hu.2, hv.2, hw.2⟩
    rw [is3Clique_triple_iff] at hcl3
    have hind : ((halvedOddCube d).induce B).IsNClique 3
        {⟨u, hu.1⟩, ⟨v, hv.1⟩, ⟨w, hw.1⟩} :=
      is3Clique_triple_iff.mpr hcl3
    exact hcf _ hind
  · intro hle t ht
    rw [is3Clique_iff] at ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := ht
    have hcl3 : (halvedOddCube d).IsNClique 3 {u.1, v.1, w.1} :=
      is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩
    obtain ⟨hne_uv, hne_uw, hne_vw, x, hx, hxu, hxv, hxw⟩ :=
      (halvedOddCube_is3Clique_iff_exists_common_even_neighbor u.1 v.1 w.1).mp hcl3
    have hsub : ({u.1, v.1, w.1} : Finset (oddParity d)) ⊆
        Finset.univ.filter fun y : oddParity d ↦ y ∈ B ∧ (hypercubeGraph d).Adj x y.1 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hxu⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hxv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hxw⟩
    have hcard3 : ({u.1, v.1, w.1} : Finset (oddParity d)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_uw]),
        Finset.card_pair hne_vw]
    have hge3 : 3 ≤ openBlockCount B x := by
      rw [openBlockCount_eq_card_filter, ← hcard3]
      exact Finset.card_le_card hsub
    exact absurd (hle x hx) (by omega)

/-- Halved-cube degree-sum identity: for every `B ⊆ oddParity d` and `z : B`,
`2 * deg_{H_d[B]}(z) = ∑_{x ∈ N(z)} (openBlockCount B x - 1)`. -/
theorem two_mul_degree_induce_halvedOddCube {d : ℕ} (B : Set (oddParity d)) (z : B) :
    2 * ((halvedOddCube d).induce B).degree z =
      ∑ x ∈ (hypercubeGraph d).neighborFinset z.1.1, (openBlockCount B x - 1) := by
  classical
  let Wz := ((halvedOddCube d).induce B).neighborFinset z
  let Nz := (hypercubeGraph d).neighborFinset z.1.1
  have hrow_w : ∀ w ∈ Wz,
      (Nz.filter fun x ↦ (hypercubeGraph d).Adj w.1.1 x).card = 2 := by
    intro w hw
    have hadj : hammingDist z.1.1 w.1.1 = 2 :=
      (halvedOddCube_adj z.1 w.1).mp ((mem_neighborFinset ((halvedOddCube d).induce B) z w).mp hw)
    obtain ⟨j, ℓ, hjℓ, hw_eq⟩ := hammingDist_eq_two_iff_exists_flipCoord.mp hadj
    have hfilt : (Nz.filter fun x ↦ (hypercubeGraph d).Adj w.1.1 x) =
        {flipCoord j z.1.1, flipCoord ℓ z.1.1} := by
      rw [← common_neighbors_flipCoord_flipCoord hjℓ]
      ext x
      simp [Nz, hw_eq]
    have hne : flipCoord j z.1.1 ≠ flipCoord ℓ z.1.1 := by
      intro h
      have hjv := congrFun h j
      rw [flipCoord_apply_self, @flipCoord_apply_ne d ℓ j hjℓ] at hjv
      exact Bool.not_ne_self _ hjv
    rw [hfilt, Finset.card_pair hne]
  have hrow_x : ∀ x ∈ Nz,
      (Wz.filter fun w ↦ (hypercubeGraph d).Adj w.1.1 x).card = openBlockCount B x - 1 := by
    intro x hx
    have hzx : (hypercubeGraph d).Adj z.1.1 x := (mem_neighborFinset _ _ _).mp hx
    let Sx := Finset.univ.filter fun u : oddParity d ↦ u ∈ B ∧ (hypercubeGraph d).Adj x u.1
    have hzSx : z.1 ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hzx.symm⟩
    have hbij : (Wz.filter fun w ↦ (hypercubeGraph d).Adj w.1.1 x).card =
        (Sx.erase z.1).card := by
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
      · obtain ⟨hwWz, hwx⟩ := Finset.mem_filter.mp hw
        have hdist2 : hammingDist z.1.1 w.1.1 = 2 :=
          (halvedOddCube_adj z.1 w.1).mp
            ((mem_neighborFinset ((halvedOddCube d).induce B) z w).mp hwWz)
        have hne : w.1 ≠ z.1 := fun h ↦ by simp [h] at hdist2
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hwx.symm⟩⟩
      · obtain ⟨huz, huSx⟩ := Finset.mem_erase.mp hu
        obtain ⟨_, huB, hux⟩ := Finset.mem_filter.mp huSx
        obtain ⟨j, hj⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hzx
        obtain ⟨ℓ, hℓ⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hux
        change x = flipCoord j z.1.1 at hj
        change u.1 = flipCoord ℓ x at hℓ
        have hjℓ : j ≠ ℓ := by
          intro h
          apply huz (Subtype.ext ?_)
          rw [hℓ, hj, h, flipCoord_self]
        have hdist2 : hammingDist z.1.1 u.1 = 2 := by
          rw [hℓ, hj]
          exact hammingDist_flipCoord_flipCoord hjℓ z.1.1
        refine ⟨⟨u, huB⟩, Finset.mem_filter.mpr ⟨?_, hux.symm⟩, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr ((halvedOddCube_adj z.1 u).mpr hdist2)
    have herase := Finset.card_erase_add_one hzSx
    have hobc : Sx.card = openBlockCount B x := (openBlockCount_eq_card_filter B x).symm
    omega
  calc 2 * ((halvedOddCube d).induce B).degree z
      = ∑ w ∈ Wz, 2 := by
          rw [← card_neighborFinset_eq_degree, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ w ∈ Wz, (Nz.filter fun x ↦ (hypercubeGraph d).Adj w.1.1 x).card :=
          Finset.sum_congr rfl fun w hw ↦ (hrow_w w hw).symm
    _ = ∑ w ∈ Wz, ∑ x ∈ Nz, if (hypercubeGraph d).Adj w.1.1 x then 1 else 0 := by
          simp_rw [Finset.card_filter]
    _ = ∑ x ∈ Nz, ∑ w ∈ Wz, if (hypercubeGraph d).Adj w.1.1 x then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ x ∈ Nz, (Wz.filter fun w ↦ (hypercubeGraph d).Adj w.1.1 x).card := by
          simp_rw [Finset.card_filter]
    _ = ∑ x ∈ Nz, (openBlockCount B x - 1) :=
          Finset.sum_congr rfl hrow_x

end HalvedCubePackingAndDegree

end Papers.arxiv_2609_38993

end
