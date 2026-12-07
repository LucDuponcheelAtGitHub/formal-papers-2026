module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Baptiste Joinet, Carlos Olarte,
   "Collusion Relations and their Applications to Balance Theory", arXiv:2605.01843 (v2),
   https://arxiv.org/abs/2605.01843, DOI: https://doi.org/10.4204/EPTCS.449.10. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01843.Balance

import Mathlib.Tactic.FinCases

/-!
# Generalized Balance from Collusions

Formalization of Section 4.3 of Joinet and Olarte,
*Collusion Relations and their Applications to Balance Theory* (`arXiv:2605.01843`),
under standard Lean axioms. Starting from a single binary relation $R$ on $X$ (without a priori
symmetry of $R$), this module develops equi-targeting and co-targeting equivalence relations,
partitions induced by irreflexive collusions, generalized weak balance for non-symmetric relations
and their symmetrizations, absence of odd cycles in symmetric irreflexive collusions, and induced
strongly balanced signed frames.

## Main declarations

- `Papers.arxiv_2605_01843.friendsL`, `Papers.arxiv_2605_01843.friendsR`,
  `Papers.arxiv_2605_01843.friends`: equi-targeting ($\friendsL_R$), co-targeting ($\friendsR_R$),
  and unified ($\friends_R$) friendship relations, with equivalence and converse identities.
- `Papers.arxiv_2605_01843.succPartition`,
  `Papers.arxiv_2605_01843.isCollusion_iff_isPartition_range_succ`,
  `Papers.arxiv_2605_01843.irrefl_collusion_partition`: partition of `Set.univ` by successor
  sets `R.succ x` for collusions, Joinet's partition characterization, and intra-part absence of
  `R`-edges for irreflexive collusions.
- `Papers.arxiv_2605_01843.leftFriendsSignedFrame`,
  `Papers.arxiv_2605_01843.rightFriendsSignedFrame`,
  `Papers.arxiv_2605_01843.leftFriendsSymmSignedFrame`,
  `Papers.arxiv_2605_01843.rightFriendsSymmSignedFrame`,
  `Papers.arxiv_2605_01843.generalized_weak_balance`: generalized weak balance theorems for
  non-symmetric irreflexive collusions and their symmetrized symmetric signed frames.
- `Papers.arxiv_2605_01843.relSimpleGraph`,
  `Papers.arxiv_2605_01843.even_length_closed_walk_of_isSymm_of_isIrrefl_of_isCollusive`,
  `Papers.arxiv_2605_01843.no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusive`,
  `Papers.arxiv_2605_01843.no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusion`: absence of odd
  cycles in symmetric irreflexive collusive relations and collusions.
- `Papers.arxiv_2605_01843.friendsSignedFrame`,
  `Papers.arxiv_2605_01843.SignedFrame.IsLocalBalanced.hasEvenNegCycles`,
  `Papers.arxiv_2605_01843.friendsSignedFrame_isLocalBalanced`,
  `Papers.arxiv_2605_01843.friendsSignedFrame_stronglyBalanced`: strong balance of
  $(X, \friends_R, R)$ for symmetric irreflexive collusive relations and collusions.
- `Papers.arxiv_2605_01843.cycle3Rel`, `Papers.arxiv_2605_01843.fin4AsymCollusion`,
  `Papers.arxiv_2605_01843.k22DisjUnionRel`: concrete non-vacuity and sharpness examples on
  `Fin 3`, `Fin 4`, and `Fin 8`.

## Source correspondence

- `arxiv.tex`, Section 4.3:
  - `\label{eq:rels}`: `SetRel.succ` (reused from `PaperLib.Logic.Modal.Defs`), `friendsL`,
    `friendsR`, `friends`.
  - `\label{fr:equiv}`: `friendsL_equivalence`, `friendsR_equivalence`,
    `friendsL_eq_friendsR_of_isSymm`, `mem_friends_iff_friendsR_of_isSymm`,
    `friendsL_eq_friendsR_inv`, `friendsR_eq_friendsL_inv`, `succ_eq_succ_iff_mem_friendsR`.
  - `\label{th:irr-col}`: `succPartition`, `isCollusion_iff_isPartition_range_succ`,
    `irrefl_collusion_partition`.
  - Example (`arxiv.tex:1514`): `cycle3Rel`, `cycle3Rel_isCollusion`, `cycle3Rel_isIrrefl`,
    `cycle3Rel_not_isSymm`, `cycle3Rel_succPartition_parts`.
  - `\label{th:new-balance}`: `leftFriendsSignedFrame`, `rightFriendsSignedFrame`,
    `leftFriendsSignedFrame_hasClusterPartition`, `leftFriendsSignedFrame_isWeaklyBalanced`,
    `rightFriendsSignedFrame_hasClusterPartition`, `rightFriendsSignedFrame_isWeaklyBalanced`,
    `generalized_weak_balance`.
  - Corollary (`arxiv.tex:1559`): `leftFriendsSymmSignedFrame`, `rightFriendsSymmSignedFrame`,
    `leftFriendsSymmSignedFrame_weaklyBalanced`, `rightFriendsSymmSignedFrame_weaklyBalanced`.
  - `\label{th:odd}`: `relSimpleGraph`,
    `even_length_closed_walk_of_isSymm_of_isIrrefl_of_isCollusive`,
    `no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusive`,
    `no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusion`.
  - `\label{th:str-balance}`: `friendsSignedFrame`,
    `SignedFrame.IsLocalBalanced.hasEvenNegCycles`, `friendsSignedFrame_isLocalBalanced`,
    `friendsSignedFrame_stronglyBalanced`, `friendsSignedFrame_stronglyBalanced_of_isCollusion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

universe u

section EquiTargetingRelations

variable {X : Type u}

/-- Equi-targeted relation induced by $R$: `x` and `y` have the exact same incoming
`R`-preimages (`∀ z, (z, x) ∈ R ↔ (z, y) ∈ R`). -/
def friendsL (R : SetRel X X) : SetRel X X :=
  {p | ∀ z : X, (z, p.1) ∈ R ↔ (z, p.2) ∈ R}

/-- Definitional expansion of `friendsL`. -/
lemma friendsL_def (R : SetRel X X) :
    friendsL R = {p | ∀ z : X, (z, p.1) ∈ R ↔ (z, p.2) ∈ R} :=
  rfl

/-- Unfolding characterization of membership in `friendsL`. -/
@[simp, grind =]
theorem mem_friendsL_iff {R : SetRel X X} {x y : X} :
    (x, y) ∈ friendsL R ↔ ∀ z : X, (z, x) ∈ R ↔ (z, y) ∈ R :=
  Iff.rfl

/-- Co-targeting (equi-targeters) relation induced by $R$: `x` and `y` have the exact same
outgoing `R`-targets (`∀ z, (x, z) ∈ R ↔ (y, z) ∈ R`). -/
def friendsR (R : SetRel X X) : SetRel X X :=
  {p | ∀ z : X, (p.1, z) ∈ R ↔ (p.2, z) ∈ R}

/-- Definitional expansion of `friendsR`. -/
lemma friendsR_def (R : SetRel X X) :
    friendsR R = {p | ∀ z : X, (p.1, z) ∈ R ↔ (p.2, z) ∈ R} :=
  rfl

/-- Unfolding characterization of membership in `friendsR`. -/
@[simp, grind =]
theorem mem_friendsR_iff {R : SetRel X X} {x y : X} :
    (x, y) ∈ friendsR R ↔ ∀ z : X, (x, z) ∈ R ↔ (y, z) ∈ R :=
  Iff.rfl

/-- Unified friendship relation induced by $R$, agreeing with `friendsL R` (and with `friendsR R`
when `R` is symmetric). -/
def friends (R : SetRel X X) : SetRel X X :=
  friendsL R

/-- Definitional expansion of `friends`. -/
lemma friends_def (R : SetRel X X) : friends R = friendsL R :=
  rfl

/-- Unfolding characterization of membership in `friends`. -/
@[simp, grind =]
theorem mem_friends_iff {R : SetRel X X} {x y : X} :
    (x, y) ∈ friends R ↔ ∀ z : X, (z, x) ∈ R ↔ (z, y) ∈ R :=
  Iff.rfl

/-- `friendsL R` is an equivalence relation on `X`. -/
theorem friendsL_equivalence (R : SetRel X X) :
    Equivalence (fun x y ↦ (x, y) ∈ friendsL R) where
  refl _ _ := Iff.rfl
  symm h z := (h z).symm
  trans hxy hyz z := (hxy z).trans (hyz z)

/-- `friendsR R` is an equivalence relation on `X`. -/
theorem friendsR_equivalence (R : SetRel X X) :
    Equivalence (fun x y ↦ (x, y) ∈ friendsR R) where
  refl _ _ := Iff.rfl
  symm h z := (h z).symm
  trans hxy hyz z := (hxy z).trans (hyz z)

/-- `friends R` is an equivalence relation on `X`. -/
theorem friends_equivalence (R : SetRel X X) :
    Equivalence (fun x y ↦ (x, y) ∈ friends R) :=
  friendsL_equivalence R

/-- `friendsL R` is reflexive (`SetRel.IsRefl`). -/
theorem friendsL_isRefl (R : SetRel X X) : (friendsL R).IsRefl :=
  ⟨(friendsL_equivalence R).refl⟩

/-- `friendsL R` is symmetric (`SetRel.IsSymm`). -/
theorem friendsL_isSymm (R : SetRel X X) : (friendsL R).IsSymm :=
  ⟨fun _ _ h ↦ (friendsL_equivalence R).symm h⟩

/-- `friendsL R` is transitive (`SetRel.IsTrans`). -/
theorem friendsL_isTrans (R : SetRel X X) : (friendsL R).IsTrans :=
  ⟨fun _ _ _ h₁ h₂ ↦ (friendsL_equivalence R).trans h₁ h₂⟩

/-- `friendsR R` is reflexive (`SetRel.IsRefl`). -/
theorem friendsR_isRefl (R : SetRel X X) : (friendsR R).IsRefl :=
  ⟨(friendsR_equivalence R).refl⟩

/-- `friendsR R` is symmetric (`SetRel.IsSymm`). -/
theorem friendsR_isSymm (R : SetRel X X) : (friendsR R).IsSymm :=
  ⟨fun _ _ h ↦ (friendsR_equivalence R).symm h⟩

/-- `friendsR R` is transitive (`SetRel.IsTrans`). -/
theorem friendsR_isTrans (R : SetRel X X) : (friendsR R).IsTrans :=
  ⟨fun _ _ _ h₁ h₂ ↦ (friendsR_equivalence R).trans h₁ h₂⟩

/-- `friends R` is reflexive (`SetRel.IsRefl`). -/
theorem friends_isRefl (R : SetRel X X) : (friends R).IsRefl :=
  friendsL_isRefl R

/-- `friends R` is symmetric (`SetRel.IsSymm`). -/
theorem friends_isSymm (R : SetRel X X) : (friends R).IsSymm :=
  friendsL_isSymm R

/-- `friends R` is transitive (`SetRel.IsTrans`). -/
theorem friends_isTrans (R : SetRel X X) : (friends R).IsTrans :=
  friendsL_isTrans R

/-- When `R` is symmetric, `friendsL R` coincides with `friendsR R`. -/
theorem friendsL_eq_friendsR_of_isSymm {R : SetRel X X} [R.IsSymm] :
    friendsL R = friendsR R := by
  ext ⟨x, y⟩
  simp only [mem_friendsL_iff, mem_friendsR_iff]
  exact ⟨fun h z ↦ ⟨fun hxz ↦ R.symm ((h z).mp (R.symm hxz)),
      fun hyz ↦ R.symm ((h z).mpr (R.symm hyz))⟩,
    fun h z ↦ ⟨fun hzx ↦ R.symm ((h z).mp (R.symm hzx)),
      fun hzy ↦ R.symm ((h z).mpr (R.symm hzy))⟩⟩

/-- When `R` is symmetric, membership in `friends R` is equivalent to membership in `friendsR R`. -/
theorem mem_friends_iff_friendsR_of_isSymm {R : SetRel X X} [R.IsSymm] {x y : X} :
    (x, y) ∈ friends R ↔ (x, y) ∈ friendsR R := by
  rw [friends_def, friendsL_eq_friendsR_of_isSymm]

/-- `friendsL R` equals `friendsR R.inv`. -/
theorem friendsL_eq_friendsR_inv (R : SetRel X X) : friendsL R = friendsR R.inv := by
  ext ⟨x, y⟩
  simp [SetRel.mem_inv]

/-- `friendsR R` equals `friendsL R.inv`. -/
theorem friendsR_eq_friendsL_inv (R : SetRel X X) : friendsR R = friendsL R.inv := by
  ext ⟨x, y⟩
  simp [SetRel.mem_inv]

/-- Two elements have identical `R`-successor sets iff they are co-targeting (`friendsR R`). -/
theorem succ_eq_succ_iff_mem_friendsR {R : SetRel X X} {x y : X} :
    R.succ x = R.succ y ↔ (x, y) ∈ friendsR R := by
  simp [Set.ext_iff, SetRel.mem_succ_iff]

end EquiTargetingRelations

section IrreflCollusionPartitions

variable {X : Type u}

/-- The partition of `Set.univ : Set X` whose parts are the `R`-successor sets
`Set.range R.succ` for any collusion `R`. -/
def succPartition (R : SetRel X X) (hcol : IsCollusion R) : Partition (Set.univ : Set X) where
  parts := Set.range R.succ
  sSupIndep' := Set.PairwiseDisjoint.sSupIndep <| by
    rintro _ ⟨x, rfl⟩ _ ⟨w, rfl⟩ hne
    refine Set.disjoint_left.mpr fun y hx hw ↦ hne ?_
    exact (isCollusive_iff_succ_eq_of_inter_nonempty.mp hcol.isCollusive) ⟨y, hx, hw⟩
  bot_notMem' := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hcol.isSerial x
    have hmem : y ∈ R.succ x := SetRel.mem_succ_iff.mpr hy
    simp only [Set.bot_eq_empty] at hx
    rw [hx] at hmem
    exact hmem
  sSup_eq' := by
    rw [Set.sSup_eq_sUnion, Set.sUnion_range]
    ext y
    simp only [Set.mem_iUnion, SetRel.mem_succ_iff, Set.mem_univ, iff_true]
    exact hcol.isSurjectiveRel y

/-- Definitional equality for the set of parts of `succPartition`. -/
lemma succPartition_parts (R : SetRel X X) (hcol : IsCollusion R) :
    (succPartition R hcol).parts = Set.range R.succ :=
  rfl

/-- Membership characterization for parts of `succPartition`. -/
@[simp, grind =]
theorem mem_succPartition_iff {R : SetRel X X} {hcol : IsCollusion R} {S : Set X} :
    S ∈ succPartition R hcol ↔ ∃ x : X, R.succ x = S :=
  Iff.rfl

/-- Membership characterization for `(succPartition R hcol).parts`. -/
theorem mem_succPartition_parts_iff {R : SetRel X X} {hcol : IsCollusion R} {S : Set X} :
    S ∈ (succPartition R hcol).parts ↔ ∃ x : X, R.succ x = S :=
  Iff.rfl

/-- Two elements lie in the same part of `succPartition R hcol` iff they belong to a common
`R`-successor set `R.succ z`. -/
theorem succPartition_rel_iff {R : SetRel X X} {hcol : IsCollusion R} {x y : X} :
    (succPartition R hcol).Rel x y ↔ ∃ z : X, x ∈ R.succ z ∧ y ∈ R.succ z := by
  constructor
  · intro hrel
    obtain ⟨t, ht, hx, hy⟩ := hrel.exists
    obtain ⟨z, rfl⟩ := mem_succPartition_iff.mp ht
    exact ⟨z, hx, hy⟩
  · rintro ⟨z, hx, hy⟩
    exact ⟨R.succ z, mem_succPartition_iff.mpr ⟨z, rfl⟩, hx, hy⟩

/-- Joinet's partition characterization of collusions: `R` is a collusion iff the successor sets
`R.succ x` are all nonempty, pairwise disjoint, and cover `Set.univ`. -/
theorem isCollusion_iff_isPartition_range_succ (R : SetRel X X) :
    IsCollusion R ↔
      (∀ x : X, (R.succ x).Nonempty) ∧
        (Set.range R.succ).PairwiseDisjoint id ∧
        ⋃₀ (Set.range R.succ) = Set.univ := by
  rw [isCollusion_iff]
  constructor
  · intro hcol
    let P := succPartition R hcol
    refine ⟨fun x ↦ ?_, P.pairwiseDisjoint, P.sUnion_eq⟩
    obtain ⟨y, hy⟩ := hcol.2.1 x
    exact ⟨y, SetRel.mem_succ_iff.mpr hy⟩
  · rintro ⟨hne, hdisj, hunion⟩
    refine ⟨?_, ?_, ?_⟩
    · refine isCollusive_iff_succ_eq_of_inter_nonempty.mpr fun x w ⟨y, hx, hw⟩ ↦ ?_
      by_contra hne_succ
      exact Set.disjoint_left.mp (hdisj ⟨x, rfl⟩ ⟨w, rfl⟩ hne_succ) hx hw
    · intro x
      obtain ⟨y, hy⟩ := hne x
      exact ⟨y, SetRel.mem_succ_iff.mp hy⟩
    · intro y
      have hy : y ∈ ⋃₀ (Set.range R.succ) := hunion ▸ Set.mem_univ y
      rcases Set.mem_sUnion.mp hy with ⟨S, ⟨x, rfl⟩, hyx⟩
      exact ⟨x, SetRel.mem_succ_iff.mp hyx⟩

/-- For any irreflexive collusive relation `R`, no two elements in the same successor set
`R.succ x` are related by `R`. -/
theorem notMem_of_mem_succ_of_isIrrefl_of_isCollusive {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusive R) {x y y' : X}
    (hy : y ∈ R.succ x) (hy' : y' ∈ R.succ x) : (y, y') ∉ R :=
  fun hyy' ↦ hirr.irrefl y
    (hcol (SetRel.mem_succ_iff.mp hy') (SetRel.mem_succ_iff.mp hy) hyy')

/-- Partitions induced by irreflexive collusions: for an irreflexive collusion `R`,
(1) `Set.range R.succ` is the partition `succPartition R hcol` of `Set.univ`, and
(2) elements in the same successor class `R.succ x` never attack one another under `R`. -/
theorem irrefl_collusion_partition (R : SetRel X X) (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    ((Set.range R.succ).PairwiseDisjoint id ∧
        ⋃₀ (Set.range R.succ) = Set.univ ∧
        ∀ S ∈ Set.range R.succ, S.Nonempty) ∧
      (∀ x y y' : X, y ∈ R.succ x → y' ∈ R.succ x → (y, y') ∉ R) := by
  let P := succPartition R hcol
  refine ⟨⟨P.pairwiseDisjoint, P.sUnion_eq, fun S hS ↦ P.nonempty_of_mem hS⟩,
    fun x y y' hy hy' ↦
      notMem_of_mem_succ_of_isIrrefl_of_isCollusive hirr hcol.isCollusive hy hy'⟩

/-- Directed 3-cycle relation on `Fin 3`: `(x, y) ∈ cycle3Rel` iff `y = x + 1`. -/
def cycle3Rel : SetRel (Fin 3) (Fin 3) :=
  {p | p.2 = p.1 + 1}

/-- Membership characterization for `cycle3Rel`. -/
@[simp, grind =]
theorem mem_cycle3Rel_iff {x y : Fin 3} : (x, y) ∈ cycle3Rel ↔ y = x + 1 :=
  Iff.rfl

/-- `cycle3Rel` is a collusion (`IsCollusion`). -/
theorem cycle3Rel_isCollusion : IsCollusion cycle3Rel := by
  rw [isCollusion_iff]
  refine ⟨fun x y z w hxy hxz hwy ↦ ?_, fun x ↦ ⟨x + 1, rfl⟩, fun y ↦ ⟨y - 1, ?_⟩⟩
  · simp only [mem_cycle3Rel_iff] at hxy hxz hwy ⊢
    omega
  · simp

/-- `cycle3Rel` is irreflexive (`SetRel.IsIrrefl`). -/
theorem cycle3Rel_isIrrefl : cycle3Rel.IsIrrefl :=
  ⟨fun x hxx ↦ by simp only [mem_cycle3Rel_iff] at hxx; omega⟩

/-- `cycle3Rel` is not symmetric. -/
theorem cycle3Rel_not_isSymm : ¬ cycle3Rel.IsSymm := by
  intro hsymm
  have h10 : ((1 : Fin 3), (0 : Fin 3)) ∈ cycle3Rel :=
    hsymm.symm _ _ (rfl : ((0 : Fin 3), (1 : Fin 3)) ∈ cycle3Rel)
  simp at h10

/-- Each successor set of `cycle3Rel` is a singleton `{x + 1}`. -/
theorem cycle3Rel_succ (x : Fin 3) : cycle3Rel.succ x = {x + 1} := by
  ext y
  simp [SetRel.mem_succ_iff]

/-- The induced partition classes of `cycle3Rel` are the three singletons `{0}`, `{1}`, `{2}`. -/
theorem cycle3Rel_succPartition_parts :
    (succPartition cycle3Rel cycle3Rel_isCollusion : Set (Set (Fin 3))) =
      {{(0 : Fin 3)}, {(1 : Fin 3)}, {(2 : Fin 3)}} := by
  ext S
  simp only [SetLike.mem_coe, mem_succPartition_iff, cycle3Rel_succ, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    fin_cases x
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Explicit evaluation of the three singleton successor classes of `cycle3Rel`. -/
theorem cycle3Rel_succ_012 :
    cycle3Rel.succ 0 = {1} ∧ cycle3Rel.succ 1 = {2} ∧ cycle3Rel.succ 2 = {0} :=
  ⟨cycle3Rel_succ 0, cycle3Rel_succ 1, cycle3Rel_succ 2⟩

end IrreflCollusionPartitions

section GeneralizedWeakBalance

variable {X : Type u}

/-- The signed frame $\langle X, \friendsL_R, R \rangle$ associated to an irreflexive relation `R`.
-/
def leftFriendsSignedFrame (R : SetRel X X) (hirr : R.IsIrrefl) : SignedFrame X where
  pos := friendsL R
  neg := R
  pos_refl x := (friendsL_isRefl R).refl x
  pos_symm _ _ h := (friendsL_isSymm R).symm _ _ h
  disjoint x y := by
    by_cases hpos : (x, y) ∈ friendsL R
    · exact Or.inr fun hxy ↦ hirr.irrefl x (((mem_friendsL_iff.mp hpos) x).mpr hxy)
    · exact Or.inl hpos

/-- Positive relation of `leftFriendsSignedFrame`. -/
@[simp]
theorem leftFriendsSignedFrame_pos (R : SetRel X X) (hirr : R.IsIrrefl) :
    (leftFriendsSignedFrame R hirr).pos = friendsL R :=
  rfl

/-- Negative relation of `leftFriendsSignedFrame`. -/
@[simp]
theorem leftFriendsSignedFrame_neg (R : SetRel X X) (hirr : R.IsIrrefl) :
    (leftFriendsSignedFrame R hirr).neg = R :=
  rfl

/-- The signed frame $\langle X, \friendsR_R, R \rangle$ associated to an irreflexive relation `R`.
-/
def rightFriendsSignedFrame (R : SetRel X X) (hirr : R.IsIrrefl) : SignedFrame X where
  pos := friendsR R
  neg := R
  pos_refl x := (friendsR_isRefl R).refl x
  pos_symm _ _ h := (friendsR_isSymm R).symm _ _ h
  disjoint x y := by
    by_cases hpos : (x, y) ∈ friendsR R
    · exact Or.inr fun hxy ↦ hirr.irrefl y (((mem_friendsR_iff.mp hpos) y).mp hxy)
    · exact Or.inl hpos

/-- Positive relation of `rightFriendsSignedFrame`. -/
@[simp]
theorem rightFriendsSignedFrame_pos (R : SetRel X X) (hirr : R.IsIrrefl) :
    (rightFriendsSignedFrame R hirr).pos = friendsR R :=
  rfl

/-- Negative relation of `rightFriendsSignedFrame`. -/
@[simp]
theorem rightFriendsSignedFrame_neg (R : SetRel X X) (hirr : R.IsIrrefl) :
    (rightFriendsSignedFrame R hirr).neg = R :=
  rfl

/-- For an irreflexive collusion `R`, `succPartition R hcol` is a cluster partition of
`leftFriendsSignedFrame R hirr`. -/
theorem leftFriendsSignedFrame_hasClusterPartition {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (leftFriendsSignedFrame R hirr).HasClusterPartition := by
  refine SignedFrame.hasClusterPartition_iff.mpr ⟨succPartition R hcol, fun x y hpos ↦ ?_, ?_⟩
  · obtain ⟨z, hzx⟩ := hcol.isSurjectiveRel x
    have hzy : (z, y) ∈ R := ((mem_friendsL_iff.mp hpos) z).mp hzx
    exact succPartition_rel_iff.mpr
      ⟨z, SetRel.mem_succ_iff.mpr hzx, SetRel.mem_succ_iff.mpr hzy⟩
  · intro x y hneg hrel
    obtain ⟨z, hx, hy⟩ := succPartition_rel_iff.mp hrel
    exact notMem_of_mem_succ_of_isIrrefl_of_isCollusive hirr hcol.isCollusive hx hy hneg

/-- For an irreflexive collusion `R`, `leftFriendsSignedFrame R hirr` is weakly balanced. -/
theorem leftFriendsSignedFrame_isWeaklyBalanced {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (leftFriendsSignedFrame R hirr).IsWeaklyBalanced :=
  (leftFriendsSignedFrame_hasClusterPartition hirr hcol).isWeaklyBalanced

/-- For an irreflexive collusion `R`, `succPartition R.inv hcol.inv` provides a cluster partition
of `rightFriendsSignedFrame R hirr`. -/
theorem rightFriendsSignedFrame_hasClusterPartition {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (rightFriendsSignedFrame R hirr).HasClusterPartition := by
  have hirr_inv : R.inv.IsIrrefl := ⟨fun x hx ↦ hirr.irrefl x (SetRel.mem_inv.mp hx)⟩
  obtain ⟨P, hpos, hneg⟩ := SignedFrame.hasClusterPartition_iff.mp
    (leftFriendsSignedFrame_hasClusterPartition hirr_inv hcol.inv)
  refine SignedFrame.hasClusterPartition_iff.mpr ⟨P, fun x y hxy ↦ ?_, fun x y hxy hrel ↦ ?_⟩
  · exact hpos (by simpa [friendsR_eq_friendsL_inv] using hxy)
  · exact hneg (SetRel.mem_inv.mpr hxy) hrel.symm

/-- For an irreflexive collusion `R`, `rightFriendsSignedFrame R hirr` is weakly balanced. -/
theorem rightFriendsSignedFrame_isWeaklyBalanced {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (rightFriendsSignedFrame R hirr).IsWeaklyBalanced :=
  (rightFriendsSignedFrame_hasClusterPartition hirr hcol).isWeaklyBalanced

/-- Generalized weak balance theorem: for any irreflexive collusion `R` on `X`, both
`(X, friendsL R, R)` and `(X, friendsR R, R)` admit cluster partitions and are weakly balanced. -/
theorem generalized_weak_balance {R : SetRel X X} (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    ((leftFriendsSignedFrame R hirr).HasClusterPartition ∧
      (leftFriendsSignedFrame R hirr).IsWeaklyBalanced) ∧
    ((rightFriendsSignedFrame R hirr).HasClusterPartition ∧
      (rightFriendsSignedFrame R hirr).IsWeaklyBalanced) :=
  ⟨⟨leftFriendsSignedFrame_hasClusterPartition hirr hcol,
    leftFriendsSignedFrame_isWeaklyBalanced hirr hcol⟩,
   ⟨rightFriendsSignedFrame_hasClusterPartition hirr hcol,
    rightFriendsSignedFrame_isWeaklyBalanced hirr hcol⟩⟩

/-- Symmetrized signed frame $\langle X, \friendsL_R, R \cup R^{-1} \rangle$ associated to an
irreflexive relation `R`. -/
def leftFriendsSymmSignedFrame (R : SetRel X X) (hirr : R.IsIrrefl) : SignedFrame X where
  pos := friendsL R
  neg := R ∪ R.inv
  pos_refl x := (friendsL_isRefl R).refl x
  pos_symm _ _ h := (friendsL_isSymm R).symm _ _ h
  disjoint x y := by
    by_cases hpos : (x, y) ∈ friendsL R
    · refine Or.inr ?_
      rintro (hxy | hyx)
      · exact hirr.irrefl x (((mem_friendsL_iff.mp hpos) x).mpr hxy)
      · exact hirr.irrefl y (((mem_friendsL_iff.mp hpos) y).mp (SetRel.mem_inv.mp hyx))
    · exact Or.inl hpos

/-- Positive relation of `leftFriendsSymmSignedFrame`. -/
@[simp]
theorem leftFriendsSymmSignedFrame_pos (R : SetRel X X) (hirr : R.IsIrrefl) :
    (leftFriendsSymmSignedFrame R hirr).pos = friendsL R :=
  rfl

/-- Negative relation of `leftFriendsSymmSignedFrame`. -/
@[simp]
theorem leftFriendsSymmSignedFrame_neg (R : SetRel X X) (hirr : R.IsIrrefl) :
    (leftFriendsSymmSignedFrame R hirr).neg = R ∪ R.inv :=
  rfl

/-- `leftFriendsSymmSignedFrame R hirr` is a symmetric signed frame (`SignedFrame.IsSymm`). -/
theorem leftFriendsSymmSignedFrame_isSymm (R : SetRel X X) (hirr : R.IsIrrefl) :
    (leftFriendsSymmSignedFrame R hirr).IsSymm :=
  SignedFrame.isSymm_iff.mpr fun _ _ h ↦
    h.elim (fun hxy ↦ Or.inr (SetRel.mem_inv.mpr hxy)) (fun hyx ↦ Or.inl (SetRel.mem_inv.mp hyx))

/-- Symmetrized signed frame $\langle X, \friendsR_R, R \cup R^{-1} \rangle$ associated to an
irreflexive relation `R`. -/
def rightFriendsSymmSignedFrame (R : SetRel X X) (hirr : R.IsIrrefl) : SignedFrame X where
  pos := friendsR R
  neg := R ∪ R.inv
  pos_refl x := (friendsR_isRefl R).refl x
  pos_symm _ _ h := (friendsR_isSymm R).symm _ _ h
  disjoint x y := by
    by_cases hpos : (x, y) ∈ friendsR R
    · refine Or.inr ?_
      rintro (hxy | hyx)
      · exact hirr.irrefl y (((mem_friendsR_iff.mp hpos) y).mp hxy)
      · exact hirr.irrefl x (((mem_friendsR_iff.mp hpos) x).mpr (SetRel.mem_inv.mp hyx))
    · exact Or.inl hpos

/-- Positive relation of `rightFriendsSymmSignedFrame`. -/
@[simp]
theorem rightFriendsSymmSignedFrame_pos (R : SetRel X X) (hirr : R.IsIrrefl) :
    (rightFriendsSymmSignedFrame R hirr).pos = friendsR R :=
  rfl

/-- Negative relation of `rightFriendsSymmSignedFrame`. -/
@[simp]
theorem rightFriendsSymmSignedFrame_neg (R : SetRel X X) (hirr : R.IsIrrefl) :
    (rightFriendsSymmSignedFrame R hirr).neg = R ∪ R.inv :=
  rfl

/-- `rightFriendsSymmSignedFrame R hirr` is a symmetric signed frame (`SignedFrame.IsSymm`). -/
theorem rightFriendsSymmSignedFrame_isSymm (R : SetRel X X) (hirr : R.IsIrrefl) :
    (rightFriendsSymmSignedFrame R hirr).IsSymm :=
  SignedFrame.isSymm_iff.mpr fun _ _ h ↦
    h.elim (fun hxy ↦ Or.inr (SetRel.mem_inv.mpr hxy)) (fun hyx ↦ Or.inl (SetRel.mem_inv.mp hyx))

/-- For an irreflexive collusion `R`, `leftFriendsSymmSignedFrame R hirr` admits the cluster
partition `succPartition R hcol`, because elements in the same `[z]_R` avoid `R ∪ R.inv`. -/
theorem leftFriendsSymmSignedFrame_hasClusterPartition {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (leftFriendsSymmSignedFrame R hirr).HasClusterPartition := by
  have hpart := irrefl_collusion_partition R hirr hcol
  refine SignedFrame.hasClusterPartition_iff.mpr ⟨succPartition R hcol, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨z, hzx⟩ := hcol.isSurjectiveRel x
    have hzy : (z, y) ∈ R := ((mem_friendsL_iff.mp hxy) z).mp hzx
    exact succPartition_rel_iff.mpr
      ⟨z, SetRel.mem_succ_iff.mpr hzx, SetRel.mem_succ_iff.mpr hzy⟩
  · intro x y hneg hrel
    obtain ⟨z, hx, hy⟩ := succPartition_rel_iff.mp hrel
    rcases hneg with hxy | hyx
    · exact hpart.2 z x y hx hy hxy
    · exact hpart.2 z y x hy hx (SetRel.mem_inv.mp hyx)

/-- For an irreflexive collusion `R`, `leftFriendsSymmSignedFrame R hirr` satisfies all three
equivalent weak-balance properties (`IsWeaklyBalanced`, `HasClusterPartition`, and
`HasNoSingleNegCycle`). -/
theorem leftFriendsSymmSignedFrame_weaklyBalanced {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (leftFriendsSymmSignedFrame R hirr).IsWeaklyBalanced ∧
      (leftFriendsSymmSignedFrame R hirr).HasClusterPartition ∧
      (leftFriendsSymmSignedFrame R hirr).HasNoSingleNegCycle
        (leftFriendsSymmSignedFrame_isSymm R hirr) := by
  have hcl := leftFriendsSymmSignedFrame_hasClusterPartition hirr hcol
  have htfae :=
    (leftFriendsSymmSignedFrame R hirr).weakBalance_tfae (leftFriendsSymmSignedFrame_isSymm R hirr)
  exact ⟨(htfae.out 2 1).mp hcl, hcl, (htfae.out 2 3).mp hcl⟩

/-- For an irreflexive collusion `R`, `rightFriendsSymmSignedFrame R hirr` admits the cluster
partition `succPartition R.inv hcol.inv`. -/
theorem rightFriendsSymmSignedFrame_hasClusterPartition {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (rightFriendsSymmSignedFrame R hirr).HasClusterPartition := by
  have hirr_inv : R.inv.IsIrrefl := ⟨fun x hx ↦ hirr.irrefl x (SetRel.mem_inv.mp hx)⟩
  obtain ⟨P, hpos, hneg⟩ := SignedFrame.hasClusterPartition_iff.mp
    (leftFriendsSymmSignedFrame_hasClusterPartition hirr_inv hcol.inv)
  refine SignedFrame.hasClusterPartition_iff.mpr ⟨P, fun x y hxy ↦ ?_, fun x y hxy hrel ↦ ?_⟩
  · exact hpos (by simpa [friendsR_eq_friendsL_inv] using hxy)
  · apply hneg _ hrel
    rcases hxy with h | h
    · exact Or.inr (SetRel.mem_inv.mpr h)
    · exact Or.inl h

/-- For an irreflexive collusion `R`, `rightFriendsSymmSignedFrame R hirr` satisfies all three
equivalent weak-balance properties (`IsWeaklyBalanced`, `HasClusterPartition`, and
`HasNoSingleNegCycle`). -/
theorem rightFriendsSymmSignedFrame_weaklyBalanced {R : SetRel X X}
    (hirr : R.IsIrrefl) (hcol : IsCollusion R) :
    (rightFriendsSymmSignedFrame R hirr).IsWeaklyBalanced ∧
      (rightFriendsSymmSignedFrame R hirr).HasClusterPartition ∧
      (rightFriendsSymmSignedFrame R hirr).HasNoSingleNegCycle
        (rightFriendsSymmSignedFrame_isSymm R hirr) := by
  have hcl := rightFriendsSymmSignedFrame_hasClusterPartition hirr hcol
  have htfae :=
    (rightFriendsSymmSignedFrame R hirr).weakBalance_tfae
      (rightFriendsSymmSignedFrame_isSymm R hirr)
  exact ⟨(htfae.out 2 1).mp hcl, hcl, (htfae.out 2 3).mp hcl⟩

/-- Asymmetric irreflexive collusion on `Fin 4`: `{(0, 2), (1, 3), (2, 0), (2, 1), (3, 2)}`, with
successor classes `{2}`, `{3}`, `{0, 1}`. -/
def fin4AsymCollusion : SetRel (Fin 4) (Fin 4) :=
  {((0 : Fin 4), 2), (1, 3), (2, 0), (2, 1), (3, 2)}

/-- Membership characterization for `fin4AsymCollusion`. -/
@[simp, grind =]
theorem mem_fin4AsymCollusion_iff {x y : Fin 4} :
    (x, y) ∈ fin4AsymCollusion ↔
      (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 0) ∨
        (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 2) := by
  simp [fin4AsymCollusion, Prod.ext_iff]

/-- `fin4AsymCollusion` is irreflexive (`SetRel.IsIrrefl`). -/
theorem fin4AsymCollusion_isIrrefl : fin4AsymCollusion.IsIrrefl :=
  ⟨fun x hx ↦ by fin_cases x <;> simp at hx⟩

/-- `fin4AsymCollusion` is a collusion (`IsCollusion`). -/
theorem fin4AsymCollusion_isCollusion : IsCollusion fin4AsymCollusion := by
  rw [isCollusion_iff]
  refine ⟨fun x y z w hxy hxz hwy ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all
  · fin_cases x <;> [exact ⟨2, by simp⟩; exact ⟨3, by simp⟩; exact ⟨0, by simp⟩; exact ⟨2, by simp⟩]
  · fin_cases y <;> [exact ⟨2, by simp⟩; exact ⟨2, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- `fin4AsymCollusion` is not symmetric (`(1, 3) ∈ R` while `(3, 1) ∉ R`). -/
theorem fin4AsymCollusion_not_isSymm : ¬ fin4AsymCollusion.IsSymm := by
  intro hsymm
  have h31 : ((3 : Fin 4), (1 : Fin 4)) ∈ fin4AsymCollusion :=
    hsymm.symm _ _ (by simp : ((1 : Fin 4), (3 : Fin 4)) ∈ fin4AsymCollusion)
  simp at h31

/-- Sharpness and non-vacuity witness on `Fin 4`: `leftFriendsSymmSignedFrame fin4AsymCollusion`
is a weakly balanced symmetric signed frame admitting a cluster partition and having no single
negative cycle, yet it is neither collectively connected nor locally weakly balanced (nor
strongly balanced). -/
theorem fin4AsymCollusion_leftFriendsSymmSignedFrame_sharpness :
    let F := leftFriendsSymmSignedFrame fin4AsymCollusion fin4AsymCollusion_isIrrefl
    F.IsSymm ∧ F.IsWeaklyBalanced ∧ F.HasClusterPartition ∧
      F.HasNoSingleNegCycle (leftFriendsSymmSignedFrame_isSymm _ _) ∧
      ¬ F.IsCollConnected ∧ ¬ F.IsLocalWeakBalanced ∧ ¬ F.IsStronglyBalanced := by
  let F := leftFriendsSymmSignedFrame fin4AsymCollusion fin4AsymCollusion_isIrrefl
  have hsymm := leftFriendsSymmSignedFrame_isSymm fin4AsymCollusion fin4AsymCollusion_isIrrefl
  obtain ⟨hw, hcl, hnos⟩ :=
    leftFriendsSymmSignedFrame_weaklyBalanced fin4AsymCollusion_isIrrefl
      fin4AsymCollusion_isCollusion
  have h01_pos : ((0 : Fin 4), (1 : Fin 4)) ∈ F.pos := by
    simp only [F, leftFriendsSymmSignedFrame_pos, mem_friendsL_iff, mem_fin4AsymCollusion_iff]
    intro z; fin_cases z <;> decide
  have h13_neg : ((1 : Fin 4), (3 : Fin 4)) ∈ F.neg := Or.inl (by simp)
  have h03_not_pos : ((0 : Fin 4), (3 : Fin 4)) ∉ F.pos := by
    intro h03
    have h10 : ((1 : Fin 4), (0 : Fin 4)) ∈ fin4AsymCollusion :=
      ((mem_friendsL_iff.mp h03) 1).mpr (by simp)
    simp at h10
  have h03_not_neg : ((0 : Fin 4), (3 : Fin 4)) ∉ F.neg := by
    rintro (h | h) <;> simp at h
  have hnot_cc : ¬ F.IsCollConnected := fun hcc ↦
    (hcc 0 3).elim h03_not_pos h03_not_neg
  have hnot_wloc : ¬ F.IsLocalWeakBalanced := fun hwloc ↦
    h03_not_neg (hwloc.neg_of_pos_neg h01_pos h13_neg)
  have hnot_str : ¬ F.IsStronglyBalanced := by
    intro hstr
    have hev := (F.isStronglyBalanced_iff_hasEvenNegCycles hsymm).mp hstr
    let G := F.toSimpleGraph hsymm
    have hn12 : ((1 : Fin 4), (2 : Fin 4)) ∈ F.neg := Or.inr (SetRel.mem_inv.mpr (by simp))
    have hn23 : ((2 : Fin 4), (3 : Fin 4)) ∈ F.neg := Or.inr (SetRel.mem_inv.mpr (by simp))
    have hn31 : ((3 : Fin 4), (1 : Fin 4)) ∈ F.neg := Or.inr (SetRel.mem_inv.mpr (by simp))
    have h12 : G.Adj (1 : Fin 4) 2 := ⟨by decide, Or.inr hn12⟩
    have h23 : G.Adj (2 : Fin 4) 3 := ⟨by decide, Or.inr hn23⟩
    have h31 : G.Adj (3 : Fin 4) 1 := ⟨by decide, Or.inr hn31⟩
    let c : G.Walk (1 : Fin 4) 1 := .cons h12 (.cons h23 (.cons h31 .nil))
    have hc : c.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def]
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        decide
    have hcnt : F.walkNegCount hsymm c = 3 := by
      rw [F.walkNegCount_cons_of_mem_neg hsymm h12 _ hn12,
        F.walkNegCount_cons_of_mem_neg hsymm h23 _ hn23,
        F.walkNegCount_cons_of_mem_neg hsymm h31 _ hn31,
        F.walkNegCount_nil]
    have heven3 : Even (3 : ℕ) := hcnt ▸ hev c hc
    rcases heven3 with ⟨k, hk⟩
    omega
  exact ⟨hsymm, hw, hcl, hnos, hnot_cc, hnot_wloc, hnot_str⟩

end GeneralizedWeakBalance

section OddCyclesAndStrongBalance

variable {X : Type u}

/-- The undirected simple graph induced by a symmetric irreflexive relation `R`. -/
def relSimpleGraph (R : SetRel X X) (hirr : R.IsIrrefl) (hsymm : R.IsSymm) : SimpleGraph X where
  Adj x y := (x, y) ∈ R
  symm := ⟨fun _ _ h ↦ hsymm.symm _ _ h⟩
  loopless := ⟨fun x h ↦ hirr.irrefl x h⟩

/-- Adjacency characterization for `relSimpleGraph`. -/
@[simp, grind =]
theorem relSimpleGraph_adj_iff (R : SetRel X X) (hirr : R.IsIrrefl) (hsymm : R.IsSymm)
    {x y : X} : (relSimpleGraph R hirr hsymm).Adj x y ↔ (x, y) ∈ R :=
  Iff.rfl

/-- Every closed walk in a symmetric irreflexive collusive relation has even length. -/
theorem even_length_closed_walk_of_isSymm_of_isIrrefl_of_isCollusive
    {R : SetRel X X} (hirr : R.IsIrrefl) (hsymm : R.IsSymm) (hcol : IsCollusive R)
    {x : X} (p : (relSimpleGraph R hirr hsymm).Walk x x) : Even p.length := by
  suffices hodd : ∀ n : ℕ, ∀ ⦃y : X⦄ (q : (relSimpleGraph R hirr hsymm).Walk y y),
      q.length ≠ 2 * n + 1 by
    rcases Nat.even_or_odd p.length with hev | ⟨n, hn⟩
    · exact hev
    · exact False.elim (hodd n p hn)
  intro n
  induction n with
  | zero =>
    intro y q hlen
    cases q with
    | nil => simp at hlen
    | cons hyz r =>
      cases r with
      | nil => exact hirr.irrefl y ((relSimpleGraph_adj_iff R hirr hsymm).mp hyz)
      | cons _ _ => simp at hlen
  | succ m ih =>
    intro x₀ q hlen
    match q with
    | .nil => simp at hlen
    | .cons hxy .nil => simp at hlen
    | .cons (v := y) hxy (.cons (v := z) hyz r) =>
      have hstep : ∀ (t : (relSimpleGraph R hirr hsymm).Walk x₀ z),
          t.length = 2 * m + 1 → False := by
        intro t ht
        cases t with
        | nil => simp at ht
        | @cons _ w _ hxw s =>
          have hzw : (relSimpleGraph R hirr hsymm).Adj z w := by
            rw [relSimpleGraph_adj_iff] at hxy hyz hxw ⊢
            exact hcol hxy hxw (hsymm.symm _ _ hyz)
          refine ih (.cons hzw s) ?_
          simp only [SimpleGraph.Walk.length_cons] at ht ⊢
          exact ht
      exact hstep r.reverse (by
        rw [SimpleGraph.Walk.length_reverse]
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega)

/-- Absence of odd cycles for any symmetric, irreflexive, collusive relation. -/
theorem no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusive
    {R : SetRel X X} (hirr : R.IsIrrefl) (hsymm : R.IsSymm) (hcol : IsCollusive R)
    {x : X} (c : (relSimpleGraph R hirr hsymm).Walk x x) :
    c.IsCycle → Even c.length ∧ ∀ n : ℕ, c.length ≠ 2 * n + 1 := by
  intro _
  have hev := even_length_closed_walk_of_isSymm_of_isIrrefl_of_isCollusive hirr hsymm hcol c
  refine ⟨hev, fun n hodd ↦ ?_⟩
  rcases hev with ⟨k, hk⟩
  omega

/-- Absence of odd cycles for any symmetric, irreflexive collusion. -/
theorem no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusion
    {R : SetRel X X} (hirr : R.IsIrrefl) (hsymm : R.IsSymm) (hcol : IsCollusion R)
    {x : X} (c : (relSimpleGraph R hirr hsymm).Walk x x) :
    c.IsCycle → Even c.length ∧ ∀ n : ℕ, c.length ≠ 2 * n + 1 :=
  no_odd_cycle_of_isSymm_of_isIrrefl_of_isCollusive hirr hsymm hcol.isCollusive c

/-- The signed frame $\langle X, \friends_R, R \rangle$ induced by an irreflexive relation `R`. -/
def friendsSignedFrame (R : SetRel X X) (hirr : R.IsIrrefl) : SignedFrame X where
  pos := friends R
  neg := R
  pos_refl x := (friends_isRefl R).refl x
  pos_symm _ _ h := (friends_isSymm R).symm _ _ h
  disjoint x y := by
    by_cases hpos : (x, y) ∈ friends R
    · exact Or.inr fun hxy ↦ hirr.irrefl x (((mem_friends_iff.mp hpos) x).mpr hxy)
    · exact Or.inl hpos

/-- Positive relation of `friendsSignedFrame`. -/
@[simp]
theorem friendsSignedFrame_pos (R : SetRel X X) (hirr : R.IsIrrefl) :
    (friendsSignedFrame R hirr).pos = friends R :=
  rfl

/-- Negative relation of `friendsSignedFrame`. -/
@[simp]
theorem friendsSignedFrame_neg (R : SetRel X X) (hirr : R.IsIrrefl) :
    (friendsSignedFrame R hirr).neg = R :=
  rfl

/-- When `R` is symmetric, `friendsSignedFrame R hirr` is a symmetric signed frame. -/
theorem friendsSignedFrame_isSymm {R : SetRel X X} (hirr : R.IsIrrefl) (hsymm : R.IsSymm) :
    (friendsSignedFrame R hirr).IsSymm :=
  hsymm

/-- Along any walk in a locally balanced symmetric signed frame, even `walkNegCount` forces the
endpoints into `F.pos` and odd `walkNegCount` forces them into `F.neg`. -/
private lemma SignedFrame.walk_parity_of_isLocalBalanced {F : SignedFrame X} {hF : F.IsSymm}
    (hloc : F.IsLocalBalanced) :
    ∀ {u v : X} (p : (F.toSimpleGraph hF).Walk u v),
      (Even (F.walkNegCount hF p) → (u, v) ∈ F.pos) ∧
        (Odd (F.walkNegCount hF p) → (u, v) ∈ F.neg)
  | u, _, .nil =>
    ⟨fun _ ↦ F.pos_refl u, fun hodd ↦ False.elim (by rcases hodd with ⟨k, hk⟩; simp at hk)⟩
  | u, _, .cons (v := w) hadj q => by
    have ih := walk_parity_of_isLocalBalanced hloc q
    by_cases hneg : (u, w) ∈ F.neg
    · rw [F.walkNegCount_cons_of_mem_neg hF hadj q hneg]
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hqodd : Odd (F.walkNegCount hF q) := by
          rcases Nat.even_or_odd (F.walkNegCount hF q) with h | h
          · rcases hev with ⟨a, ha⟩; rcases h with ⟨b, hb⟩; omega
          · exact h
        exact hloc.pos_of_neg_neg hneg (ih.2 hqodd)
      · have hqev : Even (F.walkNegCount hF q) := by
          rcases Nat.even_or_odd (F.walkNegCount hF q) with h | h
          · exact h
          · rcases hodd with ⟨a, ha⟩; rcases h with ⟨b, hb⟩; omega
        exact hloc.neg_of_neg_pos hneg (ih.1 hqev)
    · have hpos : (u, w) ∈ F.pos := F.mem_pos_of_adj_of_notMem_neg hadj hneg
      rw [F.walkNegCount_cons_of_notMem_neg hF hadj q hneg]
      exact ⟨fun hev ↦ hloc.pos_of_pos_pos hpos (ih.1 hev),
        fun hodd ↦ hloc.neg_of_pos_neg hpos (ih.2 hodd)⟩

/-- Every closed walk in a locally balanced symmetric signed frame traverses an even number of
negative edges. -/
theorem SignedFrame.IsLocalBalanced.even_walkNegCount_closed {F : SignedFrame X} {hF : F.IsSymm}
    (hloc : F.IsLocalBalanced) ⦃u : X⦄ (p : (F.toSimpleGraph hF).Walk u u) :
    Even (F.walkNegCount hF p) := by
  rcases Nat.even_or_odd (F.walkNegCount hF p) with hev | hodd
  · exact hev
  · exact False.elim
      (F.neg_isIrrefl.irrefl u ((SignedFrame.walk_parity_of_isLocalBalanced hloc p).2 hodd))

/-- Every locally balanced symmetric signed frame has only even-negative cycles. -/
theorem SignedFrame.IsLocalBalanced.hasEvenNegCycles {F : SignedFrame X} {hF : F.IsSymm}
    (hloc : F.IsLocalBalanced) : F.HasEvenNegCycles hF :=
  SignedFrame.hasEvenNegCycles_iff.mpr fun _ c _ ↦ hloc.even_walkNegCount_closed c

/-- Every locally balanced symmetric signed frame admits a bipartition. -/
theorem SignedFrame.IsLocalBalanced.hasBiPartition {F : SignedFrame X} {hF : F.IsSymm}
    (hloc : F.IsLocalBalanced) : F.HasBiPartition :=
  ((F.balance_tfae hF).out 3 2).mp hloc.hasEvenNegCycles

/-- Every locally balanced symmetric signed frame is strongly balanced. -/
theorem SignedFrame.IsLocalBalanced.isStronglyBalanced {F : SignedFrame X} {hF : F.IsSymm}
    (hloc : F.IsLocalBalanced) : F.IsStronglyBalanced :=
  ((F.balance_tfae hF).out 3 1).mp hloc.hasEvenNegCycles

/-- For any symmetric, irreflexive, collusive relation `R`, `friendsSignedFrame R hirr` satisfies
the local balance property (`SignedFrame.IsLocalBalanced`). -/
theorem friendsSignedFrame_isLocalBalanced {R : SetRel X X}
    (hirr : R.IsIrrefl) (hsymm : R.IsSymm) (hcol : IsCollusive R) :
    (friendsSignedFrame R hirr).IsLocalBalanced := by
  intro x y z
  simp only [friendsSignedFrame_pos, friendsSignedFrame_neg]
  refine ⟨?_, ?_⟩
  · rintro (⟨hxy, hyz⟩ | ⟨hxy, hyz⟩)
    · exact (friends_isTrans R).trans _ _ _ hxy hyz
    · rw [mem_friends_iff]
      intro w
      exact ⟨fun hwx ↦ hcol (hsymm.symm _ _ hxy) hyz hwx,
        fun hwz ↦ hcol hyz (hsymm.symm _ _ hxy) hwz⟩
  · rintro (⟨hxy, hyz⟩ | ⟨hxy, hyz⟩)
    · rw [mem_friends_iff_friendsR_of_isSymm, mem_friendsR_iff] at hxy
      exact (hxy z).mpr hyz
    · rw [mem_friends_iff] at hyz
      exact (hyz x).mp hxy

/-- Generalized strong balance theorem: for any symmetric, irreflexive, collusive relation `R`,
`friendsSignedFrame R hirr` is a symmetric signed frame satisfying local balance and all three
equivalent strong-balance properties (`IsStronglyBalanced`, `HasBiPartition`, `HasEvenNegCycles`).
-/
theorem friendsSignedFrame_stronglyBalanced {R : SetRel X X}
    (hirr : R.IsIrrefl) (hsymm : R.IsSymm) (hcol : IsCollusive R) :
    (friendsSignedFrame R hirr).IsSymm ∧
      (friendsSignedFrame R hirr).IsLocalBalanced ∧
      (friendsSignedFrame R hirr).IsStronglyBalanced ∧
      (friendsSignedFrame R hirr).HasBiPartition ∧
      (friendsSignedFrame R hirr).HasEvenNegCycles (friendsSignedFrame_isSymm hirr hsymm) := by
  have hF := friendsSignedFrame_isSymm hirr hsymm
  have hloc := friendsSignedFrame_isLocalBalanced hirr hsymm hcol
  have hev := hloc.hasEvenNegCycles (hF := hF)
  have htfae := (friendsSignedFrame R hirr).balance_tfae hF
  exact ⟨hF, hloc, (htfae.out 3 1).mp hev, (htfae.out 3 2).mp hev, hev⟩

/-- Generalized strong balance theorem for symmetric irreflexive collusions. -/
theorem friendsSignedFrame_stronglyBalanced_of_isCollusion {R : SetRel X X}
    (hirr : R.IsIrrefl) (hsymm : R.IsSymm) (hcol : IsCollusion R) :
    (friendsSignedFrame R hirr).IsSymm ∧
      (friendsSignedFrame R hirr).IsLocalBalanced ∧
      (friendsSignedFrame R hirr).IsStronglyBalanced ∧
      (friendsSignedFrame R hirr).HasBiPartition ∧
      (friendsSignedFrame R hirr).HasEvenNegCycles (friendsSignedFrame_isSymm hirr hsymm) :=
  friendsSignedFrame_stronglyBalanced hirr hsymm hcol.isCollusive

/-- Disjoint union $K_{2,2} \sqcup K_{2,2}$ on `Fin 8` (blocks `{0, 1, 2, 3}` and `{4, 5, 6, 7}`):
a symmetric, irreflexive collusion whose induced `friendsSignedFrame` is not collectively
connected. -/
def k22DisjUnionRel : SetRel (Fin 8) (Fin 8) :=
  {p | p.1.val / 4 = p.2.val / 4 ∧ p.1.val % 2 ≠ p.2.val % 2}

/-- Membership characterization for `k22DisjUnionRel`. -/
@[simp, grind =]
theorem mem_k22DisjUnionRel_iff {x y : Fin 8} :
    (x, y) ∈ k22DisjUnionRel ↔ x.val / 4 = y.val / 4 ∧ x.val % 2 ≠ y.val % 2 :=
  Iff.rfl

/-- `k22DisjUnionRel` is irreflexive (`SetRel.IsIrrefl`). -/
theorem k22DisjUnionRel_isIrrefl : k22DisjUnionRel.IsIrrefl :=
  ⟨fun _ h ↦ h.2 rfl⟩

/-- `k22DisjUnionRel` is symmetric (`SetRel.IsSymm`). -/
theorem k22DisjUnionRel_isSymm : k22DisjUnionRel.IsSymm :=
  ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

/-- `k22DisjUnionRel` is a collusion (`IsCollusion`). -/
theorem k22DisjUnionRel_isCollusion : IsCollusion k22DisjUnionRel := by
  rw [isCollusion_iff]
  refine ⟨fun x y z w hxy hxz hwy ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [mem_k22DisjUnionRel_iff] at hxy hxz hwy ⊢
    omega
  · refine ⟨⟨(x.val / 4) * 4 + (1 - x.val % 2), by omega⟩, ?_⟩
    simp only [mem_k22DisjUnionRel_iff]
    omega
  · refine ⟨⟨(y.val / 4) * 4 + (1 - y.val % 2), by omega⟩, ?_⟩
    simp only [mem_k22DisjUnionRel_iff]
    omega

/-- Non-vacuity witness on `Fin 8` for generalized strong balance without collective
connectedness: `friendsSignedFrame k22DisjUnionRel` is not collectively connected (vertices `0`
and `4` lie in neither `pos` nor `neg`), yet it is symmetric, locally balanced, strongly balanced,
bipartitioned, and has only even-negative cycles. -/
theorem k22DisjUnionRel_friendsSignedFrame_witness :
    let F := friendsSignedFrame k22DisjUnionRel k22DisjUnionRel_isIrrefl
    ¬ F.IsCollConnected ∧
      F.IsSymm ∧ F.IsLocalBalanced ∧ F.IsStronglyBalanced ∧ F.HasBiPartition ∧
      F.HasEvenNegCycles (friendsSignedFrame_isSymm k22DisjUnionRel_isIrrefl
        k22DisjUnionRel_isSymm) := by
  let F := friendsSignedFrame k22DisjUnionRel k22DisjUnionRel_isIrrefl
  have hnot_cc : ¬ F.IsCollConnected := by
    intro hcc
    rcases hcc 0 4 with hpos | hneg
    · have h14 : ((1 : Fin 8), (4 : Fin 8)) ∈ k22DisjUnionRel :=
        ((mem_friends_iff.mp hpos) 1).mp (by simp)
      simp at h14
    · simp [F] at hneg
  exact ⟨hnot_cc, friendsSignedFrame_stronglyBalanced_of_isCollusion
    k22DisjUnionRel_isIrrefl k22DisjUnionRel_isSymm k22DisjUnionRel_isCollusion⟩

end OddCyclesAndStrongBalance

end Papers.arxiv_2605_01843
