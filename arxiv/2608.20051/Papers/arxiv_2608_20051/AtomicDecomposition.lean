module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20051.DMAndSymmetry

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic

/-!
# Canonical Atomic Decomposition, Matching Factorization, Minimality, and DM Relation

This module formalizes the canonical atomic decomposition, block-wise matching factorization,
uniqueness, minimal excessive unit characterizations and the `Fin 6` $C_6$ BTF boundary
counterexample, non-unification of the partition relations, and exact DM coincidence conditions in
Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.AtomicDecomp`, `Papers.arxiv_2608_20051.atomicDecompWith`,
  `Papers.arxiv_2608_20051.atomicDecomp`: canonical refinement of `ExcessiveDecomp` splitting `D`
  and `E` into their connected component bricks.
- `Papers.arxiv_2608_20051.AtomicDecomp.blocks_atomic_and_arithmetic`,
  `Papers.arxiv_2608_20051.AtomicDecomp.no_intra_region_edges`,
  `Papers.arxiv_2608_20051.AtomicDecomp.inter_block_isForbiddenDot`,
  `Papers.arxiv_2608_20051.AtomicDecomp.maxMatchingSize_eq_sum`,
  `Papers.arxiv_2608_20051.AtomicDecomp.isMaxGridMatching_iff`,
  `Papers.arxiv_2608_20051.AtomicDecomp.hasDot_not_isForbiddenDot_iff`,
  `Papers.arxiv_2608_20051.AtomicDecomp.canonical_unique`,
  `Papers.arxiv_2608_20051.atomicDecompWith_canonical_unique`: the five properties of the
  canonical atomic decomposition, matching factorization, and uniqueness.
- `Papers.arxiv_2608_20051.isAtomic_iff_no_edgeFree_excessive_partition`,
  `Papers.arxiv_2608_20051.isAtomic_iff_no_forbiddenInterBlock_btf`,
  `Papers.arxiv_2608_20051.isAtomic_iff_atomicDecompWith_eq_singleton`,
  `Papers.arxiv_2608_20051.c6Brick_propAtomicMinimal_counterexample`: sound minimality theorems
  and the $C_6$ (`Fin 6`) counterexample to literal BTF minimality.
- `Papers.arxiv_2608_20051.AtomicDecomp.partition_principles`,
  `Papers.arxiv_2608_20051.p4Brick_no_single_equiv`,
  `Papers.arxiv_2608_20051.AtomicDecomp.coincides_with_dm_regions_iff`,
  `Papers.arxiv_2608_20051.k33MinusEdge_coincides_without_DE`: partition-principle separation and
  DM coincidence characterization.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 3 (`Definition 3.7`, lines 329--331): atomic decomposition.
- Section 8 (`Corollary 8.2`, lines 1532--1544): matching structure and forbidden
  vs. extendable dot dichotomy.
- Section 9 (`Lemma 9.1`--`Proposition 9.4`, `Remark 9.6`, `Remark 9.7`, lines 1837--1945): atomic
  decomposition theorem, uniqueness, minimality, and comparison to the DM decomposition.

## Formalization Notes

- Section 9 (`Proposition 9.4`, `arXiv:2608.20051` lines 1889--1897): the proof of
  `($\Rightarrow$)` claims `Corollary 5.30` forbids every inter-block edge in an
  arbitrary BTF partition of an atomic brick into `r ≥ 2` excessive sub-bricks. In the $6$-cycle
  `c6Brick` (`Fin 6`, $1$-atomic), `[c6W1, c6W2]` with `c6W1 = {3, 4} × {0}` ($2$-atomic) and
  `c6W2 = {5} × {1, 2}` ($2$-atomic) forms a $2$-block BTF (`IsBTF c6Graph c6Brick [c6W1, c6W2]`)
  with non-forbidden forward dot `(3, 1)` (`c6Brick_propAtomicMinimal_counterexample`). The sound
  equivalences hold for inter-block-edge-free partitions, BTFs whose inter-block dots are all
  forbidden, `ExcessiveDecomp`, and `atomicDecompWith`.
- Section 9 (`arXiv:2608.20051` lines 1928--1931): states atomic and DM decompositions coincide
  iff $p = q = 1$ and $k = 1$; generally coincidence holds iff each nonempty region has one block
  (`dBlocks.length ≤ 1 ∧ cBlocks.length ≤ 1 ∧ eBlocks.length ≤ 1`), e.g. `k33MinusEdgeBrick` has
  $p = 0, k = 1, q = 0$ (`k33MinusEdge_coincides_without_DE`).
-/

public section

namespace Papers.arxiv_2608_20051

section AtomicDecompStructure

variable {V : Type*}

/-- Canonical *atomic decomposition* of `(G, T₀)` refining an excessive decomposition `exc` by
splitting `D` and `E` into their connected component bricks `dBlocks` and `eBlocks` while
retaining `cBlocks := exc.cBlocks`. -/
structure AtomicDecomp (G : SimpleGraph V) (T₀ : Brick V) where
  /-- Underlying excessive decomposition `(D, C₁..Cₖ, E)`. -/
  exc : ExcessiveDecomp G T₀
  /-- Connected components `D₁, …, Dₚ` of `D` (empty iff `exc.dBlock = none`). -/
  dBlocks : List (Brick V)
  /-- Connected components `E₁, …, E_q` of `E` (empty iff `exc.eBlock = none`). -/
  eBlocks : List (Brick V)
  /-- When `D` is present, `dBlocks` is a component brick partition of `D`. -/
  dBlocks_part : ∀ D, exc.dBlock = some D → IsComponentBrickPartition G D dBlocks
  /-- When `D` is absent, `dBlocks` is empty. -/
  dBlocks_none : exc.dBlock = none → dBlocks = []
  /-- When `E` is present, `eBlocks` is a component brick partition of `E`. -/
  eBlocks_part : ∀ E, exc.eBlock = some E → IsComponentBrickPartition G E eBlocks
  /-- When `E` is absent, `eBlocks` is empty. -/
  eBlocks_none : exc.eBlock = none → eBlocks = []

/-- The list of balanced atomic core blocks `C₁, …, Cₖ` of `ad`. -/
@[expose] def AtomicDecomp.cBlocks {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀) :
    List (Brick V) :=
  ad.exc.cBlocks

theorem AtomicDecomp.cBlocks_def {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀) :
    ad.cBlocks = ad.exc.cBlocks := by rfl

/-- Ordered concatenation `dBlocks ++ cBlocks ++ eBlocks` of all atomic blocks of `ad`. -/
def AtomicDecomp.toList {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀) :
    List (Brick V) :=
  ad.dBlocks ++ ad.cBlocks ++ ad.eBlocks

theorem AtomicDecomp.toList_def {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀) :
    ad.toList = ad.dBlocks ++ ad.cBlocks ++ ad.eBlocks := by rfl

theorem AtomicDecomp.dBlocks_ne_nil_iff {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) : ad.dBlocks ≠ [] ↔ ad.exc.dBlock.isSome := by
  cases hD : ad.exc.dBlock with
  | none => simp [ad.dBlocks_none hD]
  | some D => simp [(ad.dBlocks_part D hD).ne_nil]

theorem AtomicDecomp.eBlocks_ne_nil_iff {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) : ad.eBlocks ≠ [] ↔ ad.exc.eBlock.isSome := by
  cases hE : ad.exc.eBlock with
  | none => simp [ad.eBlocks_none hE]
  | some E => simp [(ad.eBlocks_part E hE).ne_nil]

theorem AtomicDecomp.mem_toList_iff {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (B : Brick V) :
    B ∈ ad.toList ↔ B ∈ ad.dBlocks ∨ B ∈ ad.cBlocks ∨ B ∈ ad.eBlocks := by
  rw [ad.toList_def]
  exact show B ∈ ad.dBlocks ++ ad.cBlocks ++ ad.eBlocks ↔ _ by
    simp only [List.mem_append, or_assoc]

/-- Constructs an `AtomicDecomp G T₀` from any `dec : ExcessiveDecomp G T₀` whose blocks satisfy
`NoIsolated`. -/
noncomputable def AtomicDecomp.ofExcessiveDecomp {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    AtomicDecomp G T₀ where
  exc := dec
  dBlocks := match hD : dec.dBlock with
    | none => []
    | some D => Classical.choose
        (exists_isComponentBrickPartition (hno_blocks D (dec.dBlock_mem_toList hD)))
  eBlocks := match hE : dec.eBlock with
    | none => []
    | some E => Classical.choose
        (exists_isComponentBrickPartition (hno_blocks E (dec.eBlock_mem_toList hE)))
  dBlocks_part D hD := by
    split
    · rename_i hN; rw [hN] at hD; exact absurd hD (by simp)
    · rename_i D' hS
      obtain rfl : D' = D := Option.some.inj (hS.symm.trans hD)
      exact Classical.choose_spec
        (exists_isComponentBrickPartition (hno_blocks D' (dec.dBlock_mem_toList hS)))
  dBlocks_none hD := by
    split
    · rfl
    · rename_i D' hS; rw [hD] at hS; exact absurd hS (by simp)
  eBlocks_part E hE := by
    split
    · rename_i hN; rw [hN] at hE; exact absurd hE (by simp)
    · rename_i E' hS
      obtain rfl : E' = E := Option.some.inj (hS.symm.trans hE)
      exact Classical.choose_spec
        (exists_isComponentBrickPartition (hno_blocks E' (dec.eBlock_mem_toList hS)))
  eBlocks_none hE := by
    split
    · rfl
    · rename_i E' hS; rw [hE] at hS; exact absurd hS (by simp)

@[simp] theorem AtomicDecomp.ofExcessiveDecomp_exc {G : SimpleGraph V} {T₀ : Brick V}
    (dec : ExcessiveDecomp G T₀) (hno_blocks : ∀ B ∈ dec.toList, NoIsolated G B) :
    (AtomicDecomp.ofExcessiveDecomp dec hno_blocks).exc = dec := by rfl

/-- Atomic decomposition obtained from `excessiveDecompWith 𝒜 hle` for an oracle `𝒜`. -/
noncomputable def atomicDecompWith {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) : AtomicDecomp G T₀ :=
  AtomicDecomp.ofExcessiveDecomp (excessiveDecompWith 𝒜 hle).1
    (forall_noIsolated_excessiveDecompWith 𝒜 hle hno)

/-- Canonical atomic decomposition obtained from `excessiveDecomp hle`. -/
noncomputable def atomicDecomp {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) : AtomicDecomp G T₀ :=
  atomicDecompWith (classicalMaxHoleAlg G) hle hno

theorem atomicDecomp_def {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    atomicDecomp hle hno = atomicDecompWith (classicalMaxHoleAlg G) hle hno := by rfl

@[simp] theorem atomicDecompWith_exc {G : SimpleGraph V} (𝒜 : MaxHoleAlg G) {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    (atomicDecompWith 𝒜 hle hno).exc = (excessiveDecompWith 𝒜 hle).1 := by rfl

theorem atomicDecompWith_forall_noIsolated_cBlocks {G : SimpleGraph V} (𝒜 : MaxHoleAlg G)
    {T₀ : Brick V} (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    ∀ C ∈ (atomicDecompWith 𝒜 hle hno).cBlocks, NoIsolated G C := fun C hC ↦ by
  rw [AtomicDecomp.cBlocks_def, atomicDecompWith_exc] at hC
  exact forall_noIsolated_excessiveDecompWith 𝒜 hle hno C (by
    rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hC))

end AtomicDecompStructure

section AtomicDecompProperties

variable {V : Type*}

private lemma isBTF_of_isComponentBrickPartition {G : SimpleGraph V} {B : Brick V}
    {W : List (Brick V)} (hpart : IsComponentBrickPartition G B W) : IsBTF G B W := by
  obtain ⟨hmem, hcov, hpw⟩ := (isComponentBrickPartition_def G B W).mp hpart
  refine ⟨⟨fun C hC ↦ (hmem C hC).1, hpw.imp fun hd ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩,
    fun i j hlt x hx y hy ↦ (List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt).2.1
      x hx y hy⟩
  · exact ⟨hd.1.mono (Brick.row_subset_verts _) (Brick.row_subset_verts _),
      hd.1.mono (Brick.col_subset_verts _) (Brick.col_subset_verts _)⟩
  · refine ⟨fun hy ↦ ?_, fun ⟨C, hC, hyC⟩ ↦ (hmem C hC).1.1 hyC⟩
    obtain ⟨C, hC, hyV⟩ := hcov y (B.row_subset_verts hy)
    exact ⟨C, hC, (Brick.mem_verts.mp hyV).elim
      (fun hyC ↦ (B.notMem_col_of_mem_row hy ((hmem C hC).1.2 hyC)).elim) id⟩
  · refine ⟨fun hx ↦ ?_, fun ⟨C, hC, hxC⟩ ↦ (hmem C hC).1.2 hxC⟩
    obtain ⟨C, hC, hxV⟩ := hcov x (B.col_subset_verts hx)
    exact ⟨C, hC, (Brick.mem_verts.mp hxV).elim id
      fun hxR ↦ (B.notMem_row_of_mem_col hx ((hmem C hC).1.1 hxR)).elim⟩

/-- The ordered block list `ad.toList = dBlocks ++ cBlocks ++ eBlocks` forms a BTF of `T₀`. -/
theorem AtomicDecomp.isBTF {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀) :
    IsBTF G T₀ ad.toList := by
  have h1 : IsBTF G T₀ (ad.dBlocks ++ ad.cBlocks ++ ad.exc.eBlock.toList) := by
    cases hD : ad.exc.dBlock with
    | none => simpa [hD, ad.dBlocks_none hD, ExcessiveDecomp.toList_def,
        AtomicDecomp.cBlocks_def] using ad.exc.isBTF
    | some D =>
      have hrep := (show IsBTF G T₀ ([] ++ D :: (ad.cBlocks ++ ad.exc.eBlock.toList)) by
        simpa [hD, ExcessiveDecomp.toList_def, AtomicDecomp.cBlocks_def] using ad.exc.isBTF).replace
          (isBTF_of_isComponentBrickPartition (ad.dBlocks_part D hD))
      simpa [List.nil_append, List.append_assoc] using hrep
  cases hE : ad.exc.eBlock with
  | none =>
    simpa [AtomicDecomp.toList_def, hE, ad.eBlocks_none hE] using h1
  | some E =>
    have hrep := (show IsBTF G T₀ ((ad.dBlocks ++ ad.cBlocks) ++ E :: []) by
      simpa [hE] using h1).replace (isBTF_of_isComponentBrickPartition (ad.eBlocks_part E hE))
    simpa [AtomicDecomp.toList_def] using hrep

/-- Every `ad.toList` has no duplicate blocks. -/
theorem AtomicDecomp.toList_nodup {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀) :
    ad.toList.Nodup := ad.isBTF.1.nodup

/-- Every block of `ad.toList` is isolated-free once every `C ∈ ad.cBlocks` is isolated-free. -/
theorem AtomicDecomp.forall_noIsolated {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) : ∀ B ∈ ad.toList, NoIsolated G B := by
  intro B hB
  rcases (ad.mem_toList_iff B).mp hB with hD | hC | hE
  · cases hd : ad.exc.dBlock with
    | none => simp [ad.dBlocks_none hd] at hD
    | some D => exact (ad.dBlocks_part D hd).forall_noIsolated B hD
  · exact hno_c B hC
  · cases he : ad.exc.eBlock with
    | none => simp [ad.eBlocks_none he] at hE
    | some E => exact (ad.eBlocks_part E he).forall_noIsolated B hE

/-- Transfer of `NoIsolated` from `ad.exc.toList` to `ad.toList` and `T₀`. -/
theorem AtomicDecomp.forall_noIsolated_exc {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) :
    ∀ B ∈ ad.exc.toList, NoIsolated G B := by
  intro B hB
  rcases (ad.exc.mem_toList_iff B).mp hB with hD | ⟨i, rfl⟩ | hE
  · exact (ad.dBlocks_part B hD).noIsolated
  · exact hno_c _ (List.getElem_mem i.2)
  · exact (ad.eBlocks_part B hE).noIsolated

theorem AtomicDecomp.noIsolated {G : SimpleGraph V} {T₀ : Brick V} (ad : AtomicDecomp G T₀)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) : NoIsolated G T₀ :=
  ad.exc.noIsolated (ad.forall_noIsolated_exc hno_c)

private lemma atomic_component_specs {G : SimpleGraph V} {B : Brick V} {W : List (Brick V)}
    (hpart : IsComponentBrickPartition G B W) (hexc : IsExcessive G B) :
    (B.IsHorizontal → ∀ X ∈ W, (∃ m > 0, IsMAtomic G X m) ∧ IsAtomic G X ∧
        X.IsHorizontal ∧ ¬ X.IsBalanced) ∧
      (B.IsVertical → ∀ X ∈ W, (∃ m > 0, IsMAtomic G X m) ∧ IsAtomic G X ∧
        X.IsVertical ∧ ¬ X.IsBalanced) := by
  have mk_m : ∀ X, IsAtomic G X → ∃ m > 0, IsMAtomic G X m := fun X hX ↦
    let ⟨m, hm⟩ := (isExcessive_iff_exists_isMExcessive G X).mp hX.2
    ⟨m, hm.1, hX.1, hm⟩
  by_cases hconn : (B.induceGraph (brickGraph G B)).Connected
  · obtain ⟨X₀, rfl⟩ := List.length_eq_one_iff.mp (hpart.connected_iff_length_eq_one.mp hconn)
    obtain ⟨hmem, hcov, _⟩ := (isComponentBrickPartition_def G B [X₀]).mp hpart
    have hEq : X₀ = B := IsSubBrick.antisymm (hpart.subBrick List.mem_cons_self)
      ⟨fun y hy ↦ let ⟨_, hB', hyV⟩ := hcov y (B.row_subset_verts hy)
        (Brick.mem_verts.mp (List.mem_singleton.mp hB' ▸ hyV)).elim
          (fun h ↦ (B.notMem_col_of_mem_row hy ((hpart.subBrick List.mem_cons_self).2 h)).elim) id,
       fun x hx ↦ let ⟨_, hB', hxV⟩ := hcov x (B.col_subset_verts hx)
        (Brick.mem_verts.mp (List.mem_singleton.mp hB' ▸ hxV)).elim id
          fun h ↦ (B.notMem_row_of_mem_col hx ((hpart.subBrick List.mem_cons_self).1 h)).elim⟩
    subst hEq
    exact ⟨fun hh X hX ↦ by
        obtain rfl := List.mem_singleton.mp hX
        exact ⟨mk_m X ⟨hconn, hexc⟩, ⟨hconn, hexc⟩, hh,
          fun hb ↦ by rw [Brick.isHorizontal_iff] at hh; rw [Brick.isBalanced_iff] at hb; omega⟩,
      fun hv X hX ↦ by
        obtain rfl := List.mem_singleton.mp hX
        exact ⟨mk_m X ⟨hconn, hexc⟩, ⟨hconn, hexc⟩, hv,
          fun hb ↦ by rw [Brick.isVertical_iff] at hv; rw [Brick.isBalanced_iff] at hb; omega⟩⟩
  · obtain ⟨_, _, hatom, hv, hh⟩ := hpart.unbalanced_and_atomic_of_disconnected hexc hconn
    exact ⟨fun hhor X hX ↦ ⟨mk_m X (hatom X hX).1, (hatom X hX).1, hh hhor X hX, (hatom X hX).2.1⟩,
      fun hver X hX ↦ ⟨mk_m X (hatom X hX).1, (hatom X hX).1, hv hver X hX, (hatom X hX).2.1⟩⟩

/-- `Theorem 9.2 (1)` & `Remark 9.7`: every block
of `ad.toList` is $m$-atomic for some `m > 0`, `D`-blocks are horizontal unbalanced, `C`-blocks are
balanced, `E`-blocks are vertical unbalanced, and component imbalances/characteristics satisfy
`Proposition 5.45`. -/
theorem AtomicDecomp.blocks_atomic_and_arithmetic {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) :
    (∀ Dᵢ ∈ ad.dBlocks, (∃ m > 0, IsMAtomic G Dᵢ m) ∧ IsAtomic G Dᵢ ∧
        Dᵢ.IsHorizontal ∧ ¬ Dᵢ.IsBalanced) ∧
      (∀ Cₗ ∈ ad.cBlocks, (∃ m > 0, IsMAtomic G Cₗ m) ∧ IsAtomic G Cₗ ∧ Cₗ.IsBalanced) ∧
      (∀ Eⱼ ∈ ad.eBlocks, (∃ m > 0, IsMAtomic G Eⱼ m) ∧ IsAtomic G Eⱼ ∧
        Eⱼ.IsVertical ∧ ¬ Eⱼ.IsBalanced) ∧
      (∀ D, ad.exc.dBlock = some D → (ad.dBlocks.map Brick.imb).sum = (deficit G T₀).toNat ∧
        (¬ (D.induceGraph (brickGraph G D)).Connected →
          characteristic G D = Int.ofNat
            ((ad.dBlocks.map fun B ↦ min (characteristic G B).toNat B.imb).foldr min D.long))) ∧
      (∀ E, ad.exc.eBlock = some E →
        (ad.eBlocks.map Brick.imb).sum = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat ∧
        (¬ (E.induceGraph (brickGraph G E)).Connected →
          characteristic G E = Int.ofNat
            ((ad.eBlocks.map fun B ↦ min (characteristic G B).toNat B.imb).foldr min E.long))) := by
  refine ⟨fun Dᵢ hDᵢ ↦ ?_, fun Cₗ hCₗ ↦ ?_, fun Eⱼ hEⱼ ↦ ?_, fun D hD ↦ ?_, fun E hE ↦ ?_⟩
  · cases hd : ad.exc.dBlock with
    | none => simp [ad.dBlocks_none hd] at hDᵢ
    | some D =>
      have hsp := ad.exc.dBlock_spec D hd
      exact (atomic_component_specs (ad.dBlocks_part D hd) hsp.2.1).1 hsp.1 Dᵢ hDᵢ
  · obtain ⟨hb, he⟩ := ad.exc.cBlocks_spec Cₗ hCₗ
    have hatom := (he.isAtomic_of_isBalanced hb (hno_c Cₗ hCₗ)).2
    obtain ⟨m, hm⟩ := (isExcessive_iff_exists_isMExcessive G Cₗ).mp he
    exact ⟨⟨m, hm.1, hatom.1, hm⟩, hatom, hb⟩
  · cases he : ad.exc.eBlock with
    | none => simp [ad.eBlocks_none he] at hEⱼ
    | some E =>
      have hsp := ad.exc.eBlock_spec E he
      exact (atomic_component_specs (ad.eBlocks_part E he) hsp.2.1).2 hsp.1 Eⱼ hEⱼ
  · have hsp := ad.exc.dBlock_spec D hD; have hp := ad.dBlocks_part D hD
    exact ⟨(hp.sum_imb_eq_imb_of_isExcessive hsp.2.1).trans hsp.2.2.1,
      fun hdisc ↦ (hp.characteristic_and_imb_of_disconnected hsp.2.1 hdisc).1⟩
  · have hsp := ad.exc.eBlock_spec E hE; have hp := ad.eBlocks_part E hE
    exact ⟨(hp.sum_imb_eq_imb_of_isExcessive hsp.2.1).trans hsp.2.2.1,
      fun hdisc ↦ (hp.characteristic_and_imb_of_disconnected hsp.2.1 hdisc).1⟩

/-- `Theorem 9.2 (2)`: no intra-region edges join distinct `D`-blocks or
distinct `E`-blocks (grey cells in the grid model). -/
theorem AtomicDecomp.no_intra_region_edges {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) :
    (∀ {D₁ D₂ : Brick V}, D₁ ∈ ad.dBlocks → D₂ ∈ ad.dBlocks → D₁ ≠ D₂ →
      Disjoint D₁.verts D₂.verts ∧
        (∀ x ∈ D₁.col, ∀ y ∈ D₂.row, ¬ G.Adj x y) ∧
        (∀ x ∈ D₂.col, ∀ y ∈ D₁.row, ¬ G.Adj x y)) ∧
      (∀ {E₁ E₂ : Brick V}, E₁ ∈ ad.eBlocks → E₂ ∈ ad.eBlocks → E₁ ≠ E₂ →
        Disjoint E₁.verts E₂.verts ∧
          (∀ x ∈ E₁.col, ∀ y ∈ E₂.row, ¬ G.Adj x y) ∧
          (∀ x ∈ E₂.col, ∀ y ∈ E₁.row, ¬ G.Adj x y)) := by
  refine ⟨fun {D₁ D₂} h₁ h₂ hne ↦ ?_, fun {E₁ E₂} h₁ h₂ hne ↦ ?_⟩
  · cases hd : ad.exc.dBlock with
    | none => simp [ad.dBlocks_none hd] at h₁
    | some D => exact (ad.dBlocks_part D hd).disjoint_and_no_cross_adj h₁ h₂ hne
  · cases he : ad.exc.eBlock with
    | none => simp [ad.eBlocks_none he] at h₁
    | some E => exact (ad.eBlocks_part E he).disjoint_and_no_cross_adj h₁ h₂ hne

/-- `Theorem 9.2 (3)`: every dot joining distinct blocks `B₁ ≠ B₂` in
`ad.toList` belongs to distinct regions / distinct `C`-blocks and is forbidden (`IsForbiddenDot`).
-/
theorem AtomicDecomp.inter_block_isForbiddenDot {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) {B₁ B₂ : Brick V}
    (hB₁ : B₁ ∈ ad.toList) (hB₂ : B₂ ∈ ad.toList) (hne : B₁ ≠ B₂)
    {cell : V × V} (hr : cell.1 ∈ B₁.row) (hc : cell.2 ∈ B₂.col) (hd : HasDot G cell) :
    IsForbiddenDot G T₀ cell := by
  have hno_exc := ad.forall_noIsolated_exc hno_c
  have mem_C_exc : ∀ {C}, C ∈ ad.cBlocks → C ∈ ad.exc.toList := fun {C} hC ↦ by
    rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hC)
  have d_sub : ∀ {B}, B ∈ ad.dBlocks → ∃ D, ad.exc.dBlock = some D ∧ IsSubBrick B D :=
    fun {B} hB ↦ by
      cases hD : ad.exc.dBlock with
      | none => simp [ad.dBlocks_none hD] at hB
      | some D => exact ⟨D, rfl, (ad.dBlocks_part D hD).subBrick hB⟩
  have e_sub : ∀ {B}, B ∈ ad.eBlocks → ∃ E, ad.exc.eBlock = some E ∧ IsSubBrick B E :=
    fun {B} hB ↦ by
      cases hE : ad.exc.eBlock with
      | none => simp [ad.eBlocks_none hE] at hB
      | some E => exact ⟨E, rfl, (ad.eBlocks_part E hE).subBrick hB⟩
  rcases (ad.mem_toList_iff B₁).mp hB₁ with h₁ | h₁ | h₁ <;>
    rcases (ad.mem_toList_iff B₂).mp hB₂ with h₂ | h₂ | h₂
  · exact ((ad.no_intra_region_edges.1 h₁ h₂ hne).2.2 cell.2 hc cell.1 hr
      ((hasDot_iff G cell).mp hd)).elim
  · obtain ⟨D, hD, hs₁⟩ := d_sub h₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
    exact ad.exc.isForbiddenDot_of_ne hle hno_exc (ad.exc.dBlock_mem_toList hD)
      (ad.exc.cBlock_mem_toList ⟨j, hj⟩) (ad.exc.dBlock_ne_cBlock hD ⟨j, hj⟩)
      (hs₁.1 hr) hc hd
  · obtain ⟨D, hD, hs₁⟩ := d_sub h₁; obtain ⟨E, hE, hs₂⟩ := e_sub h₂
    exact ad.exc.isForbiddenDot_of_ne hle hno_exc (ad.exc.dBlock_mem_toList hD)
      (ad.exc.eBlock_mem_toList hE) (ad.exc.dBlock_ne_eBlock hD hE)
      (hs₁.1 hr) (hs₂.2 hc) hd
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁; obtain ⟨D, hD, hs₂⟩ := d_sub h₂
    exact ad.exc.isForbiddenDot_of_ne hle hno_exc (ad.exc.cBlock_mem_toList ⟨i, hi⟩)
      (ad.exc.dBlock_mem_toList hD) (ad.exc.dBlock_ne_cBlock hD ⟨i, hi⟩).symm
      hr (hs₂.2 hc) hd
  · exact ad.exc.isForbiddenDot_of_ne hle hno_exc (mem_C_exc h₁) (mem_C_exc h₂) hne hr hc hd
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁; obtain ⟨E, hE, hs₂⟩ := e_sub h₂
    exact ad.exc.isForbiddenDot_of_ne hle hno_exc (ad.exc.cBlock_mem_toList ⟨i, hi⟩)
      (ad.exc.eBlock_mem_toList hE) (ad.exc.cBlock_ne_eBlock ⟨i, hi⟩ hE)
      hr (hs₂.2 hc) hd
  · obtain ⟨E, hE, hs₁⟩ := e_sub h₁; obtain ⟨D, hD, hs₂⟩ := d_sub h₂
    exact ad.exc.isForbiddenDot_of_ne hle hno_exc (ad.exc.eBlock_mem_toList hE)
      (ad.exc.dBlock_mem_toList hD) (ad.exc.dBlock_ne_eBlock hD hE).symm
      (hs₁.1 hr) (hs₂.2 hc) hd
  · obtain ⟨E, hE, hs₁⟩ := e_sub h₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
    exact ad.exc.isForbiddenDot_of_ne hle hno_exc (ad.exc.eBlock_mem_toList hE)
      (ad.exc.cBlock_mem_toList ⟨j, hj⟩) (ad.exc.cBlock_ne_eBlock ⟨j, hj⟩ hE).symm
      (hs₁.1 hr) hc hd
  · exact ((ad.no_intra_region_edges.2 h₁ h₂ hne).2.2 cell.2 hc cell.1 hr
      ((hasDot_iff G cell).mp hd)).elim

private lemma sum_small_componentPartition {G : SimpleGraph V} {B : Brick V} {W : List (Brick V)}
    (hpart : IsComponentBrickPartition G B W) (hexc : IsExcessive G B)
    (hbal : B.IsHorizontal ∨ B.IsVertical) :
    (W.map Brick.small).sum = B.small ∧ (W.map (maxMatchingSize G)).sum = B.small := by
  obtain ⟨hcol_s, hrow_s⟩ := hpart.sum_col_and_row_card
  have hmap_nu : W.map (maxMatchingSize G) = W.map Brick.small := by
    refine List.map_congr_left fun X hX ↦ ?_
    have hXex : IsExcessive G X := by
      rcases hbal with hh | hv
      · exact ((atomic_component_specs hpart hexc).1 hh X hX).2.1.2
      · exact ((atomic_component_specs hpart hexc).2 hv X hX).2.1.2
    have hnd : ¬ IsDeficient G X := fun hd ↦ by
      rw [isExcessive_iff] at hXex; rw [isDeficient_iff] at hd; omega
    exact (maxMatchingSize_eq_small_iff_satisfiesHoleCondition (hpart.forall_noIsolated X hX)).mpr
      ((satisfiesHoleCondition_iff_not_isDeficient G X).mpr hnd)
  suffices hs : (W.map Brick.small).sum = B.small from ⟨hs, by rw [hmap_nu, hs]⟩
  rcases hbal with hh | hv
  · rw [B.small_of_ge hh.le, ← hrow_s]; congr 1
    exact List.map_congr_left fun X hX ↦
      X.small_of_ge ((atomic_component_specs hpart hexc).1 hh X hX).2.2.1.le
  · rw [B.small_of_le hv.le, ← hcol_s]; congr 1
    exact List.map_congr_left fun X hX ↦
      X.small_of_le ((atomic_component_specs hpart hexc).2 hv X hX).2.2.1.le

/-- `Lemma 9.1` and `Theorem 9.2 (4)`:
`maxMatchingSize G T₀` equals the sum of `Brick.small` (and `maxMatchingSize G`) over all atomic
blocks in `ad.toList`. -/
theorem AtomicDecomp.maxMatchingSize_eq_sum {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) :
    maxMatchingSize G T₀ = (ad.toList.map Brick.small).sum ∧
      maxMatchingSize G T₀ = (ad.toList.map (maxMatchingSize G)).sum := by
  have hno_exc := ad.forall_noIsolated_exc hno_c
  obtain ⟨hs_exc, _⟩ := ad.exc.maxMatchingSize_eq_sum hle hno_exc
  have hno_at := ad.forall_noIsolated hno_c
  have hmap_nu : ad.toList.map (maxMatchingSize G) = ad.toList.map Brick.small := by
    refine List.map_congr_left fun B hB ↦ ?_
    have hBex : IsExcessive G B := by
      rcases (ad.mem_toList_iff B).mp hB with hD | hC | hE
      · exact (ad.blocks_atomic_and_arithmetic hno_c).1 B hD |>.2.1.2
      · exact (ad.blocks_atomic_and_arithmetic hno_c).2.1 B hC |>.2.1.2
      · exact (ad.blocks_atomic_and_arithmetic hno_c).2.2.1 B hE |>.2.1.2
    have hnd : ¬ IsDeficient G B := fun hd ↦ by
      rw [isExcessive_iff] at hBex; rw [isDeficient_iff] at hd; omega
    exact (maxMatchingSize_eq_small_iff_satisfiesHoleCondition (hno_at B hB)).mpr
      ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hnd)
  suffices h : maxMatchingSize G T₀ = (ad.toList.map Brick.small).sum from
    ⟨h, by rw [hmap_nu, h]⟩
  rw [hs_exc, ExcessiveDecomp.toList_def, AtomicDecomp.toList_def, List.map_append,
    List.map_append, List.sum_append, List.sum_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  have hDsum : (ad.dBlocks.map Brick.small).sum = (ad.exc.dBlock.toList.map Brick.small).sum := by
    cases hD : ad.exc.dBlock with
    | none => simp [ad.dBlocks_none hD]
    | some D =>
      have hsp := ad.exc.dBlock_spec D hD
      simpa using (sum_small_componentPartition (ad.dBlocks_part D hD) hsp.2.1 (Or.inl hsp.1)).1
  have hEsum : (ad.eBlocks.map Brick.small).sum = (ad.exc.eBlock.toList.map Brick.small).sum := by
    cases hE : ad.exc.eBlock with
    | none => simp [ad.eBlocks_none hE]
    | some E =>
      have hsp := ad.exc.eBlock_spec E hE
      simpa using (sum_small_componentPartition (ad.eBlocks_part E hE) hsp.2.1 (Or.inr hsp.1)).1
  rw [hDsum, hEsum, AtomicDecomp.cBlocks_def]

/-- `Corollary 8.2` (existence per block): every atomic block `B`
admits a maximum grid matching of size `B.small` (hence a perfect matching for `C`-blocks). -/
theorem AtomicDecomp.exists_block_maxGridMatching {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C)
    {B : Brick V} (hB : B ∈ ad.toList) :
    ∃ M : Finset (V × V), IsMaxGridMatching G B M ∧ M.card = B.small := by
  have hno := ad.forall_noIsolated hno_c B hB
  have hBex : IsExcessive G B := by
    rcases (ad.mem_toList_iff B).mp hB with hD | hC | hE
    · exact (ad.blocks_atomic_and_arithmetic hno_c).1 B hD |>.2.1.2
    · exact (ad.blocks_atomic_and_arithmetic hno_c).2.1 B hC |>.2.1.2
    · exact (ad.blocks_atomic_and_arithmetic hno_c).2.2.1 B hE |>.2.1.2
  have hnd : ¬ IsDeficient G B := fun hd ↦ by
    rw [isExcessive_iff] at hBex; rw [isDeficient_iff] at hd; omega
  obtain ⟨M, hM, hMc⟩ := (exists_isGridMatching_card_small_iff_satisfiesHoleCondition hno).mpr
    ((satisfiesHoleCondition_iff_not_isDeficient G B).mpr hnd)
  exact ⟨M, ⟨hM, fun M' hM' ↦ hM'.card_le_small.trans hMc.symm.le⟩, hMc⟩

private lemma card_inter_eq_sum_ad [DecidableEq V] {blocks : List (Brick V)}
    (hpw : blocks.Pairwise fun B₁ B₂ ↦ Disjoint B₁.row B₂.row ∧ Disjoint B₁.col B₂.col)
    {M : Finset (V × V)} (hcov : ∀ cell ∈ M, ∃ B ∈ blocks, cell.1 ∈ B.row ∧ cell.2 ∈ B.col) :
    M.card = (blocks.map fun B ↦ (M ∩ (B.row ×ˢ B.col)).card).sum := by
  induction blocks generalizing M with
  | nil =>
    obtain rfl : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
      let ⟨_, hB, _⟩ := hcov c hc; List.not_mem_nil hB
    simp
  | cons B tl ih =>
    obtain ⟨hd, htl⟩ := List.pairwise_cons.mp hpw
    let Mtl := M.filter fun c ↦ ¬ (c.1 ∈ B.row ∧ c.2 ∈ B.col)
    have hMB_eq : M ∩ (B.row ×ˢ B.col) = M.filter fun c ↦ c.1 ∈ B.row ∧ c.2 ∈ B.col := by
      ext c; simp [Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    have hsplit : M.card = (M ∩ (B.row ×ˢ B.col)).card + Mtl.card := by
      rw [hMB_eq]; exact (Finset.card_filter_add_card_filter_not _).symm
    have hMtl_cov : ∀ c ∈ Mtl, ∃ B' ∈ tl, c.1 ∈ B'.row ∧ c.2 ∈ B'.col := fun c hc ↦
      let ⟨hcm, hn⟩ := Finset.mem_filter.mp hc
      let ⟨B', hB', hr, hcB⟩ := hcov c hcm
      (List.mem_cons.mp hB').elim (fun h ↦ (hn ⟨h ▸ hr, h ▸ hcB⟩).elim) fun h ↦ ⟨B', h, hr, hcB⟩
    have hfilt_eq : ∀ B' ∈ tl, M ∩ (B'.row ×ˢ B'.col) = Mtl ∩ (B'.row ×ˢ B'.col) :=
      fun B' hB' ↦ by
        ext c; simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_filter, Mtl]
        exact ⟨fun ⟨hc, hr, hcB⟩ ↦ ⟨⟨hc, fun ⟨hrB, _⟩ ↦
            Finset.disjoint_left.mp (hd B' hB').1 hrB hr⟩, hr, hcB⟩,
          fun ⟨⟨hc, _⟩, hr, hcB⟩ ↦ ⟨hc, hr, hcB⟩⟩
    rw [hsplit, List.map_cons, List.sum_cons, ih htl hMtl_cov]
    congr 2; exact List.map_congr_left fun B' hB' ↦ by rw [hfilt_eq B' hB']

private lemma sum_map_le_ad {α : Type*} (f g : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | a :: tl, hle => by
    have := hle a List.mem_cons_self
    have := sum_map_le_ad f g tl fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]; omega

private lemma forall_eq_of_sum_map_eq_ad {α : Type*} (f g : α → ℕ) :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum = (l.map g).sum → ∀ a ∈ l, f a = g a
  | [], _, _, _, h => (List.not_mem_nil h).elim
  | a :: tl, hle, hsum, x, hx => by
    have h1 := hle a List.mem_cons_self
    have htl : ∀ b ∈ tl, f b ≤ g b := fun b hb ↦ hle b (List.mem_cons_of_mem a hb)
    have hle_tl := sum_map_le_ad f g tl htl
    simp only [List.map_cons, List.sum_cons] at hsum
    exact (List.mem_cons.mp hx).elim (· ▸ by omega)
      (forall_eq_of_sum_map_eq_ad f g htl (by omega) x)

/-- `Theorem 9.2 (4)`, `Lemma 9.1`, and
`Corollary 8.2`: `M` is a maximum grid matching of `T₀` iff `M` uses
no inter-block dots and restricts on every atomic block `B ∈ ad.toList` to a maximum grid matching
of `B`. -/
theorem AtomicDecomp.isMaxGridMatching_iff [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) (M : Finset (V × V)) :
    IsMaxGridMatching G T₀ M ↔
      (∀ B ∈ ad.toList, IsMaxGridMatching G B (M ∩ (B.row ×ˢ B.col))) ∧
        ∀ cell ∈ M, ∃ B ∈ ad.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col := by
  have hpart := ad.isBTF.1
  have hsum_nu := (ad.maxMatchingSize_eq_sum hle hno_c).2
  constructor
  · intro hM
    have hcov : ∀ cell ∈ M, ∃ B ∈ ad.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col := fun cell hc ↦ by
      have hcT := hM.1.1 cell hc
      obtain ⟨B₁, hB₁, hr⟩ := (hpart.2.2.1 cell.1).mp hcT.1
      obtain ⟨B₂, hB₂, hcB⟩ := (hpart.2.2.2 cell.2).mp hcT.2.1
      by_cases hEq : B₁ = B₂
      · exact ⟨B₁, hB₁, hr, hEq ▸ hcB⟩
      · exact ((ad.inter_block_isForbiddenDot hle hno_c hB₁ hB₂ hEq hr hcB hcT.2.2).2.2.2
          M hM hc).elim
    have hgm : ∀ B ∈ ad.toList, IsGridMatching G B (M ∩ (B.row ×ˢ B.col)) := fun B _ ↦
      ⟨fun c hc ↦ let ⟨hcM, hrc⟩ := Finset.mem_inter.mp hc
          ⟨(Finset.mem_product.mp hrc).1, (Finset.mem_product.mp hrc).2, (hM.1.1 c hcM).2.2⟩,
        fun c₁ hc₁ c₂ hc₂ hne ↦ hM.1.2 c₁ (Finset.mem_inter.mp hc₁).1
          c₂ (Finset.mem_inter.mp hc₂).1 hne⟩
    have hcard_eq := card_inter_eq_sum_ad hpart.2.1 hcov
    rw [hM.card_eq_maxMatchingSize, hsum_nu] at hcard_eq
    have heq := forall_eq_of_sum_map_eq_ad _ _
      (fun B hB ↦ (hgm B hB).card_le_maxMatchingSize) hcard_eq.symm
    exact ⟨fun B hB ↦ (isMaxGridMatching_iff_card_eq (hgm B hB)).mpr (heq B hB), hcov⟩
  · rintro ⟨hblocks, hcov⟩
    have hgm : IsGridMatching G T₀ M := ⟨fun c hc ↦
      let ⟨B, hB, hr, hcB⟩ := hcov c hc
      ⟨(hpart.isSubBrick hB).1 hr, (hpart.isSubBrick hB).2 hcB,
        ((hblocks B hB).1.1 c (Finset.mem_inter.mpr ⟨hc, Finset.mem_product.mpr ⟨hr, hcB⟩⟩)).2.2⟩,
      fun c₁ hc₁ c₂ hc₂ hne ↦ by
        obtain ⟨B₁, hB₁, hr₁, hc₁B⟩ := hcov c₁ hc₁
        obtain ⟨B₂, hB₂, hr₂, hc₂B⟩ := hcov c₂ hc₂
        by_cases hEq : B₁ = B₂
        · subst hEq; exact (hblocks B₁ hB₁).1.2
            c₁ (Finset.mem_inter.mpr ⟨hc₁, Finset.mem_product.mpr ⟨hr₁, hc₁B⟩⟩)
            c₂ (Finset.mem_inter.mpr ⟨hc₂, Finset.mem_product.mpr ⟨hr₂, hc₂B⟩⟩) hne
        · have hdisj := hpart.disjoint_of_mem_ne hB₁ hB₂ hEq
          exact ⟨fun heqr ↦ Finset.disjoint_left.mp hdisj.1 hr₁ (heqr ▸ hr₂),
            fun heqc ↦ Finset.disjoint_left.mp hdisj.2 hc₁B (heqc ▸ hc₂B)⟩⟩
    refine (isMaxGridMatching_iff_card_eq hgm).mpr ?_
    rw [card_inter_eq_sum_ad hpart.2.1 hcov, hsum_nu]
    congr 1; exact List.map_congr_left fun B hB ↦ (hblocks B hB).card_eq_maxMatchingSize

/-- Every dot inside an atomic block `B ∈ ad.toList` belongs to some maximum grid matching of `T₀`
(so is NOT forbidden). -/
theorem AtomicDecomp.mem_block_not_isForbiddenDot {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) {B₀ : Brick V} (hB₀ : B₀ ∈ ad.toList)
    {cell : V × V} (hr : cell.1 ∈ B₀.row) (hc : cell.2 ∈ B₀.col) (hd : HasDot G cell) :
    ¬ IsForbiddenDot G T₀ cell := by
  classical
  have hB₀_atom : IsAtomic G B₀ := by
    rcases (ad.mem_toList_iff B₀).mp hB₀ with hD | hC | hE
    · exact (ad.blocks_atomic_and_arithmetic hno_c).1 B₀ hD |>.2.1
    · exact (ad.blocks_atomic_and_arithmetic hno_c).2.1 B₀ hC |>.2.1
    · exact (ad.blocks_atomic_and_arithmetic hno_c).2.2.1 B₀ hE |>.2.1
  have hnf := hB₀_atom.not_isForbiddenDot cell
  have hex₀ : ∃ M₀ : Finset (V × V), IsMaxGridMatching G B₀ M₀ ∧ cell ∈ M₀ := by
    by_contra hnone; apply hnf; refine ⟨hr, hc, hd, fun M₀ hM₀ hmem ↦ hnone ⟨M₀, hM₀, hmem⟩⟩
  obtain ⟨M₀, hM₀, hcell₀⟩ := hex₀
  have hch : ∀ B ∈ ad.toList, ∃ M : Finset (V × V), IsMaxGridMatching G B M ∧
      (B = B₀ → cell ∈ M) := fun B hB ↦ by
    by_cases hEq : B = B₀
    · subst hEq; exact ⟨M₀, hM₀, fun _ ↦ hcell₀⟩
    · obtain ⟨MB, hMB, _⟩ := ad.exists_block_maxGridMatching hno_c hB
      exact ⟨MB, hMB, fun h ↦ (hEq h).elim⟩
  let pick (B : Brick V) : Finset (V × V) :=
    if hB : B ∈ ad.toList then Classical.choose (hch B hB) else ∅
  let M : Finset (V × V) := ad.toList.foldr (fun B acc ↦ pick B ∪ acc) ∅
  have hpart := ad.isBTF.1
  have hpick_spec : ∀ B (hB : B ∈ ad.toList), IsMaxGridMatching G B (pick B) ∧
      (B = B₀ → cell ∈ pick B) := fun B hB ↦ by
    simpa [pick, hB] using Classical.choose_spec (hch B hB)
  have hmem_M : ∀ c, c ∈ M ↔ ∃ B ∈ ad.toList, c ∈ pick B := by
    intro c; change c ∈ ad.toList.foldr (fun B acc ↦ pick B ∪ acc) ∅ ↔ _
    induction ad.toList with
    | nil => simp
    | cons _ _ ih => simp [ih]
  have hinter : ∀ B ∈ ad.toList, M ∩ (B.row ×ˢ B.col) = pick B := fun B hB ↦ by
    ext c; simp only [Finset.mem_inter, hmem_M, Finset.mem_product]
    refine ⟨fun ⟨⟨B', hB', hc'⟩, hrB, hcB⟩ ↦ ?_, fun hcB ↦ ⟨⟨B, hB, hcB⟩,
      ((hpick_spec B hB).1.1.1 c hcB).1, ((hpick_spec B hB).1.1.1 c hcB).2.1⟩⟩
    have hc'rc := (hpick_spec B' hB').1.1.1 c hc'
    obtain rfl := hpart.eq_of_mem_row hB hB' hrB hc'rc.1
    exact hc'
  have hMmax : IsMaxGridMatching G T₀ M := (ad.isMaxGridMatching_iff hle hno_c M).mpr
    ⟨fun B hB ↦ by rw [hinter B hB]; exact (hpick_spec B hB).1, fun c hc ↦ by
      obtain ⟨B, hB, hcB⟩ := (hmem_M c).mp hc
      have hrc := (hpick_spec B hB).1.1.1 c hcB
      exact ⟨B, hB, hrc.1, hrc.2.1⟩⟩
  intro hforb
  exact hforb.2.2.2 M hMmax ((hmem_M cell).mpr ⟨B₀, hB₀, (hpick_spec B₀ hB₀).2 rfl⟩)

/-- Dot dichotomy (`Corollary 8.2` & `Remark 9.7` lines 1918--1920): removing all
forbidden dots leaves precisely the union of dots inside the atomic blocks. -/
theorem AtomicDecomp.hasDot_not_isForbiddenDot_iff {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) {cell : V × V}
    (hr : cell.1 ∈ T₀.row) (hc : cell.2 ∈ T₀.col) (hd : HasDot G cell) :
    ¬ IsForbiddenDot G T₀ cell ↔ ∃ B ∈ ad.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col := by
  refine ⟨fun hnf ↦ ?_, fun ⟨B, hB, hrB, hcB⟩ ↦
    ad.mem_block_not_isForbiddenDot hle hno_c hB hrB hcB hd⟩
  obtain ⟨B₁, hB₁, hr₁⟩ := (ad.isBTF.1.2.2.1 cell.1).mp hr
  obtain ⟨B₂, hB₂, hc₂⟩ := (ad.isBTF.1.2.2.2 cell.2).mp hc
  by_cases hEq : B₁ = B₂
  · exact ⟨B₁, hB₁, hr₁, hEq ▸ hc₂⟩
  · exact (hnf (ad.inter_block_isForbiddenDot hle hno_c hB₁ hB₂ hEq hr₁ hc₂ hd)).elim

/-- `Theorem 9.2 (5)` & `Corollary 9.3`: canonical
uniqueness of the atomic decomposition up to block permutation within `D`, `C`, and `E` (and
BTF-compatible permutation of `C`-blocks). -/
theorem AtomicDecomp.canonical_unique {G : SimpleGraph V} {T₀ : Brick V}
    (ad₁ ad₂ : AtomicDecomp G T₀) (hle : T₀.col.card ≤ T₀.row.card)
    (hno₁ : ∀ C ∈ ad₁.cBlocks, NoIsolated G C) (hno₂ : ∀ C ∈ ad₂.cBlocks, NoIsolated G C) :
    ad₁.exc.dBlock = ad₂.exc.dBlock ∧ ad₁.exc.eBlock = ad₂.exc.eBlock ∧
      ad₁.dBlocks.Perm ad₂.dBlocks ∧ ad₁.cBlocks.Perm ad₂.cBlocks ∧
      ad₁.eBlocks.Perm ad₂.eBlocks ∧ ad₁.toList.Perm ad₂.toList := by
  obtain ⟨hD, hE, hC⟩ := ad₁.exc.canonical_unique ad₂.exc hle
    (ad₁.forall_noIsolated_exc hno₁) (ad₂.forall_noIsolated_exc hno₂)
  have hDp : ad₁.dBlocks.Perm ad₂.dBlocks := by
    cases hD₁ : ad₁.exc.dBlock with
    | none =>
      have hD₂ : ad₂.exc.dBlock = none := hD.symm.trans hD₁
      rw [ad₁.dBlocks_none hD₁, ad₂.dBlocks_none hD₂]
    | some D =>
      have hD₂ : ad₂.exc.dBlock = some D := hD.symm.trans hD₁
      exact (ad₁.dBlocks_part D hD₁).perm_of_isComponentBrickPartition (ad₂.dBlocks_part D hD₂)
  have hEp : ad₁.eBlocks.Perm ad₂.eBlocks := by
    cases hE₁ : ad₁.exc.eBlock with
    | none =>
      have hE₂ : ad₂.exc.eBlock = none := hE.symm.trans hE₁
      rw [ad₁.eBlocks_none hE₁, ad₂.eBlocks_none hE₂]
    | some E =>
      have hE₂ : ad₂.exc.eBlock = some E := hE.symm.trans hE₁
      exact (ad₁.eBlocks_part E hE₁).perm_of_isComponentBrickPartition (ad₂.eBlocks_part E hE₂)
  exact ⟨hD, hE, hDp, hC, hEp, (hDp.append hC).append hEp⟩

/-- Oracle-independence of `atomicDecompWith` across any two `MaxHoleAlg G` choices `𝒜₁, 𝒜₂`. -/
theorem atomicDecompWith_canonical_unique {G : SimpleGraph V} (𝒜₁ 𝒜₂ : MaxHoleAlg G)
    {T₀ : Brick V} (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    let ad₁ := atomicDecompWith 𝒜₁ hle hno
    let ad₂ := atomicDecompWith 𝒜₂ hle hno
    ad₁.exc.dBlock = ad₂.exc.dBlock ∧ ad₁.exc.eBlock = ad₂.exc.eBlock ∧
      ad₁.dBlocks.Perm ad₂.dBlocks ∧ ad₁.cBlocks.Perm ad₂.cBlocks ∧
      ad₁.eBlocks.Perm ad₂.eBlocks ∧ ad₁.toList.Perm ad₂.toList :=
  AtomicDecomp.canonical_unique _ _ hle
    (fun _ hC ↦ forall_noIsolated_excessiveDecompWith 𝒜₁ hle hno _ (by
      rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hC)))
    (fun _ hC ↦ forall_noIsolated_excessiveDecompWith 𝒜₂ hle hno _ (by
      rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hC)))

end AtomicDecompProperties

section AtomicMinimalityAndCounterexample

variable {V : Type*}

/-- Sound characterization (1) for `Proposition 9.4`: an isolated-free brick `T₀` is atomic iff
`T₀` is excessive and admits no inter-block-edge-free partition into `≥ 2` excessive sub-bricks.
-/
theorem isAtomic_iff_no_edgeFree_excessive_partition {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) :
    IsAtomic G T₀ ↔ IsExcessive G T₀ ∧ ¬ ∃ W : List (Brick V),
      IsBrickSeqPartition T₀ W ∧ 2 ≤ W.length ∧ (∀ B ∈ W, IsExcessive G B) ∧
        W.Pairwise fun B₁ B₂ ↦
          (∀ x ∈ B₁.col, ∀ y ∈ B₂.row, ¬ G.Adj x y) ∧
          (∀ x ∈ B₂.col, ∀ y ∈ B₁.row, ¬ G.Adj x y) := by
  classical
  refine ⟨fun ⟨hconn, hexc⟩ ↦ ⟨hexc, ?_⟩, fun ⟨hexc, hnone⟩ ↦ ⟨?_, hexc⟩⟩
  · rintro ⟨W, hpart, hlen, -, hpw⟩
    cases W with
    | nil => simp at hlen
    | cons B tl =>
      have htl_ne : tl ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hsubB : IsSubBrick B T₀ := hpart.isSubBrick List.mem_cons_self
      obtain ⟨y₁, hy₁⟩ := (tl.head htl_ne).row_nonempty
      obtain ⟨x₁, hx₁⟩ := (tl.head htl_ne).col_nonempty
      have hdisj := (List.pairwise_cons.mp hpart.2.1).1 (tl.head htl_ne) (List.head_mem htl_ne)
      have hprop : IsProperBrick B T₀ :=
        ⟨(Finset.ssubset_iff_of_subset hsubB.1).mpr ⟨y₁, (hpart.isSubBrick
            (List.mem_cons_of_mem B (List.head_mem htl_ne))).1 hy₁,
            fun h ↦ Finset.disjoint_left.mp hdisj.1 h hy₁⟩,
          (Finset.ssubset_iff_of_subset hsubB.2).mpr ⟨x₁, (hpart.isSubBrick
            (List.mem_cons_of_mem B (List.head_mem htl_ne))).2 hx₁,
            fun h ↦ Finset.disjoint_left.mp hdisj.2 h hx₁⟩⟩
      have hno_cross := (List.pairwise_cons.mp hpw).1
      refine (isGridConnected_iff_connected hno).mpr hconn ⟨B, hprop,
        ⟨isProperBrick_vertAux T₀ B hprop, fun x hx y hy hadj ↦ ?_⟩,
        ⟨isProperBrick_horizAux T₀ B hprop, fun x hx y hy hadj ↦ ?_⟩⟩
      · obtain ⟨hyT, hnyB⟩ := Finset.mem_sdiff.mp (vertAux_row T₀ B hprop ▸ hy)
        obtain ⟨B', hB', hyB'⟩ := (hpart.2.2.1 y).mp hyT
        rcases List.mem_cons.mp hB' with rfl | hB'tl
        · exact hnyB hyB'
        · exact (hno_cross B' hB'tl).1 x (vertAux_col T₀ B hprop ▸ hx) y hyB' hadj
      · obtain ⟨hxT, hnxB⟩ := Finset.mem_sdiff.mp (horizAux_col T₀ B hprop ▸ hx)
        obtain ⟨B', hB', hxB'⟩ := (hpart.2.2.2 x).mp hxT
        rcases List.mem_cons.mp hB' with rfl | hB'tl
        · exact hnxB hxB'
        · exact (hno_cross B' hB'tl).2 x hxB' y (horizAux_row T₀ B hprop ▸ hy) hadj
  · by_contra hdisc
    obtain ⟨W, hpart⟩ := exists_isComponentBrickPartition hno
    obtain ⟨hlen, _, hatom, _, _⟩ := hpart.unbalanced_and_atomic_of_disconnected hexc hdisc
    obtain ⟨_, _, hpw⟩ := (isComponentBrickPartition_def G T₀ W).mp hpart
    exact hnone ⟨W, (isBTF_of_isComponentBrickPartition hpart).1, hlen,
      fun B hB ↦ (hatom B hB).1.2, hpw.imp fun hd ↦ hd.2⟩

/-- Sound characterization (2) for `Proposition 9.4`: `T₀` is atomic iff `T₀` is excessive and
admits no BTF partition into `≥ 2` excessive sub-bricks whose inter-block dots are all forbidden. -/
theorem isAtomic_iff_no_forbiddenInterBlock_btf {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) :
    IsAtomic G T₀ ↔ IsExcessive G T₀ ∧ ¬ ∃ W : List (Brick V),
      IsBTF G T₀ W ∧ 2 ≤ W.length ∧ (∀ B ∈ W, IsExcessive G B) ∧
        ∀ B₁ ∈ W, ∀ B₂ ∈ W, B₁ ≠ B₂ →
          ∀ cell : V × V, cell.1 ∈ B₁.row → cell.2 ∈ B₂.col → HasDot G cell →
            IsForbiddenDot G T₀ cell := by
  refine ⟨fun hatom ↦ ⟨hatom.2, ?_⟩, fun ⟨hexc, hnone⟩ ↦ ?_⟩
  · rintro ⟨W, hbtf, hlen, hexcW, hforb⟩
    refine ((isAtomic_iff_no_edgeFree_excessive_partition hno).mp hatom).2 ⟨W, hbtf.1, hlen, hexcW,
      List.pairwise_iff_getElem.mpr fun i j hi hj hlt ↦ ⟨fun x hx y hy hadj ↦ ?_,
        fun x hx y hy hadj ↦ ?_⟩⟩
    · exact ((isBTF_iff_pairwise G T₀ W).mp hbtf |> And.right |> List.pairwise_iff_getElem.mp)
        i j hi hj hlt x hx y hy hadj
    · have hne : W[i] ≠ W[j] := fun hEq ↦ by
        have hij : (⟨i, hi⟩ : Fin W.length) = ⟨j, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp hbtf.1.nodup) hEq
        have := Fin.mk.inj hij
        omega
      have := hforb W[i] (List.getElem_mem hi) W[j] (List.getElem_mem hj) hne
        (y, x) hy hx ((hasDot_iff G (y, x)).mpr hadj)
      exact hatom.not_isForbiddenDot (y, x) this
  · refine (isAtomic_iff_no_edgeFree_excessive_partition hno).mpr ⟨hexc, ?_⟩
    rintro ⟨W, hpart, hlen, hexcW, hpw⟩
    refine hnone ⟨W, (isBTF_iff_pairwise G T₀ W).mpr ⟨hpart, hpw.imp fun hd ↦ hd.1⟩, hlen,
      hexcW, fun B₁ h₁ B₂ h₂ hne cell hr hc hd ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 cell.2 hc cell.1 hr
        ((hasDot_iff G cell).mp hd)).elim
    · exact (hne rfl).elim
    · exact ((List.pairwise_iff_getElem.mp hpw j i hj hi hgt).1 cell.2 hc cell.1 hr
        ((hasDot_iff G cell).mp hd)).elim

/-- Sound characterization (3) for `Proposition 9.4`: on any vertically oriented brick `T₀` with
`NoIsolated G T₀`, `T₀` is atomic iff `atomicDecompWith 𝒜 hle hno` (or `atomicDecomp hle hno`)
consists of the single block `[T₀]`. -/
theorem isAtomic_iff_atomicDecompWith_eq_singleton {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    IsAtomic G T₀ ↔ ∀ 𝒜 : MaxHoleAlg G, (atomicDecompWith 𝒜 hle hno).toList = [T₀] := by
  refine ⟨fun hatom 𝒜 ↦ ?_, fun hall ↦ ?_⟩
  · let ad := atomicDecompWith 𝒜 hle hno
    obtain ⟨hD, _, hc⟩ := ad.exc.eq_singleton_of_isExcessive hle hatom.2
    rw [AtomicDecomp.toList_def, ad.dBlocks_none hD, AtomicDecomp.cBlocks_def]
    rcases hc with ⟨_, hcEq, hE⟩ | ⟨_, hcEq, hE⟩
    · rw [hcEq, ad.eBlocks_none hE]; simp
    · rw [hcEq, List.nil_append, List.nil_append]
      have hlen1 := (ad.eBlocks_part T₀ hE).connected_iff_length_eq_one.mp hatom.1
      obtain ⟨E₀, hE₀⟩ := List.length_eq_one_iff.mp hlen1
      have hpart : IsBrickSeqPartition T₀ [E₀] := hE₀ ▸ (isBTF_of_isComponentBrickPartition
        (ad.eBlocks_part T₀ hE)).1
      have hEq : E₀ = T₀ := IsSubBrick.antisymm (hpart.isSubBrick List.mem_cons_self)
        ⟨fun y hy ↦ let ⟨_, hB', hyB'⟩ := (hpart.2.2.1 y).mp hy
          List.mem_singleton.mp hB' ▸ hyB',
         fun x hx ↦ let ⟨_, hB', hxB'⟩ := (hpart.2.2.2 x).mp hx
          List.mem_singleton.mp hB' ▸ hxB'⟩
      rw [hE₀, hEq]
  · let ad := atomicDecompWith (classicalMaxHoleAlg G) hle hno
    have hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C := fun C hC ↦
      forall_noIsolated_excessiveDecompWith (classicalMaxHoleAlg G) hle hno C (by
        rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hC))
    have hT : T₀ ∈ ad.toList := by rw [hall (classicalMaxHoleAlg G)]; exact List.mem_cons_self
    rcases (ad.mem_toList_iff T₀).mp hT with hD | hC | hE
    · exact (ad.blocks_atomic_and_arithmetic hno_c).1 T₀ hD |>.2.1
    · exact (ad.blocks_atomic_and_arithmetic hno_c).2.1 T₀ hC |>.2.1
    · exact (ad.blocks_atomic_and_arithmetic hno_c).2.2.1 T₀ hE |>.2.1

theorem isAtomic_iff_atomicDecomp_eq_singleton {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    IsAtomic G T₀ ↔ (atomicDecomp hle hno).toList = [T₀] := by
  refine ⟨fun h ↦ (isAtomic_iff_atomicDecompWith_eq_singleton hle hno).mp h _, fun h ↦ ?_⟩
  let ad := atomicDecomp hle hno
  have hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C := fun C hC ↦
    forall_noIsolated_excessiveDecompWith (classicalMaxHoleAlg G) hle hno C (by
      rw [ExcessiveDecomp.toList_def]; exact List.mem_append_left _ (List.mem_append_right _ hC))
  have hT : T₀ ∈ ad.toList := by rw [h]; exact List.mem_cons_self
  rcases (ad.mem_toList_iff T₀).mp hT with hD | hC | hE
  · exact (ad.blocks_atomic_and_arithmetic hno_c).1 T₀ hD |>.2.1
  · exact (ad.blocks_atomic_and_arithmetic hno_c).2.1 T₀ hC |>.2.1
  · exact (ad.blocks_atomic_and_arithmetic hno_c).2.2.1 T₀ hE |>.2.1

/-- Every `ExcessiveDecomp` of a vertically oriented atomic brick collapses to `[T₀]`. -/
theorem IsAtomic.excessiveDecomp_eq_singleton {G : SimpleGraph V} {T₀ : Brick V}
    (hatom : IsAtomic G T₀) (hle : T₀.col.card ≤ T₀.row.card) (dec : ExcessiveDecomp G T₀) :
    dec.toList = [T₀] :=
  (dec.eq_singleton_of_isExcessive hle hatom.2).2.1

/-- The $6$-cycle $C_6$ on `Fin 6` (`col = {0, 1, 2}`, `row = {3, 4, 5}`, edges `0—3, 0—4, 1—3,
1—5, 2—4, 2—5`). -/
def c6Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 3 ∨ v = 5)) ∨ (u = 2 ∧ (v = 4 ∨ v = 5))) ∨
    ((v = 0 ∧ (u = 3 ∨ u = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 5)) ∨ (v = 2 ∧ (u = 4 ∨ u = 5)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel c6Graph.Adj := fun u v ↦ inferInstanceAs (Decidable (
  ((u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 3 ∨ v = 5)) ∨ (u = 2 ∧ (v = 4 ∨ v = 5))) ∨
  ((v = 0 ∧ (u = 3 ∨ u = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 5)) ∨ (v = 2 ∧ (u = 4 ∨ u = 5)))))

/-- Balanced $3 \times 3$ brick on `Fin 6` for $C_6$. -/
def c6Brick : Brick (Fin 6) := ⟨{3, 4, 5}, {0, 1, 2}, by decide, by decide, by decide⟩

/-- First $2 \times 1$ atomic block `{3, 4} × {0}` inside `c6Brick`. -/
def c6W1 : Brick (Fin 6) := ⟨{3, 4}, {0}, by decide, by decide, by decide⟩

/-- Second $1 \times 2$ atomic block `{5} × {1, 2}` inside `c6Brick`. -/
def c6W2 : Brick (Fin 6) := ⟨{5}, {1, 2}, by decide, by decide, by decide⟩

/-- Counterexample to literal BTF minimality (`Proposition 9.4`): `c6Brick` ($C_6$ on
`Fin 6`) is ambient, balanced, isolated-free, connected, non-complete-bipartite, and $1$-atomic, yet
`[c6W1, c6W2]` is a $2$-block BTF into $2$-atomic sub-bricks with non-forbidden dot `(3, 1)`. -/
theorem c6Brick_propAtomicMinimal_counterexample :
    IsAmbientGraph c6Graph c6Brick ∧
      c6Brick.IsBalanced ∧
      NoIsolated c6Graph c6Brick ∧
      c6Graph.Connected ∧
      ¬ IsCompleteBipartiteBrick c6Graph c6Brick ∧
      IsMAtomic c6Graph c6Brick 1 ∧
      IsAtomic c6Graph c6Brick ∧
      IsBTF c6Graph c6Brick [c6W1, c6W2] ∧
      IsMAtomic c6Graph c6W1 2 ∧
      IsMAtomic c6Graph c6W2 2 ∧
      ¬ IsForbiddenDot c6Graph c6Brick (3, 1) := by
  have hamb : IsAmbientGraph c6Graph c6Brick :=
    ⟨⟨Finset.disjoint_coe.mpr (by decide), by simp only [Finset.mem_coe]; decide⟩,
      by ext v; simp [c6Brick]; omega⟩
  have hbip := IsBipartiteBrick.of_isBipartiteWith hamb.1
  have hno : NoIsolated c6Graph c6Brick := by rw [noIsolated_def]; decide
  have hconnG : c6Graph.Connected := ⟨fun u v ↦ by
    have hto0 : ∀ x : Fin 6, c6Graph.Reachable x 0 := fun x ↦ by
      fin_cases x <;> first
        | exact .refl 0
        | exact SimpleGraph.Adj.reachable (by decide)
        | exact (SimpleGraph.Adj.reachable (by decide : c6Graph.Adj _ 3)).trans
            (SimpleGraph.Adj.reachable (by decide))
        | exact (SimpleGraph.Adj.reachable (by decide : c6Graph.Adj _ 4)).trans
            (SimpleGraph.Adj.reachable (by decide))
        | exact (SimpleGraph.Adj.reachable (by decide : c6Graph.Adj 5 1)).trans
            ((SimpleGraph.Adj.reachable (by decide : c6Graph.Adj 1 3)).trans
              (SimpleGraph.Adj.reachable (by decide)))
    exact (hto0 u).trans (hto0 v).symm⟩
  have hiso : c6Brick.induceGraph c6Graph ≃g c6Graph :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Brick.mem_verts.mpr (by fin_cases v <;> decide)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hconn : (c6Brick.induceGraph (brickGraph c6Graph c6Brick)).Connected :=
    hbip.connected_induceGraph_brickGraph_iff.mpr (hiso.connected_iff.mpr hconnG)
  have hnc : ¬ IsCompleteBipartiteBrick c6Graph c6Brick := by
    rw [isCompleteBipartiteBrick_def]; decide
  have halpha_le : alphaP c6Graph c6Brick ≤ 2 := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    obtain ⟨x₀, hx₀⟩ := V₀.col_nonempty; obtain ⟨y₀, hy₀⟩ := V₀.row_nonempty
    have hx₀_mem := hV₀.1.2.subset hx₀; have hy₀_mem := hV₀.1.1.subset hy₀
    have hC_sub : V₀.col ⊆ c6Brick.col.filter (fun x ↦ ¬ c6Graph.Adj x y₀) := fun x hx ↦
      Finset.mem_filter.mpr ⟨hV₀.1.2.subset hx, hV₀.2 x hx y₀ hy₀⟩
    have hR_sub : V₀.row ⊆ c6Brick.row.filter (fun y ↦ ¬ c6Graph.Adj x₀ y) := fun y hy ↦
      Finset.mem_filter.mpr ⟨hV₀.1.1.subset hy, hV₀.2 x₀ hx₀ y hy⟩
    have hC1 : (c6Brick.col.filter (fun x ↦ ¬ c6Graph.Adj x y₀)).card ≤ 1 := by
      revert hy₀_mem; fin_cases y₀ <;> decide
    have hR1 : (c6Brick.row.filter (fun y ↦ ¬ c6Graph.Adj x₀ y)).card ≤ 1 := by
      revert hx₀_mem; fin_cases x₀ <;> decide
    have := Finset.card_le_card hC_sub; have := Finset.card_le_card hR_sub
    rw [Brick.vcount_def]; omega
  have halpha_ge : 2 ≤ alphaP c6Graph c6Brick :=
    two_le_alphaP_of_exists_hole ((exists_hole_iff_not_isCompleteBipartiteBrick hno).mpr hnc)
  have hlong : c6Brick.long = 3 := by rw [Brick.long_def]; decide
  have hmexc : IsMExcessive c6Graph c6Brick 1 := by
    rw [isMExcessive_iff, characteristic_def, hlong, Nat.le_antisymm halpha_le halpha_ge]; decide
  have hbtf : IsBTF c6Graph c6Brick [c6W1, c6W2] := by
    rw [isBTF_iff_pairwise]
    exact ⟨⟨fun B hB ↦ by rcases List.mem_cons.mp hB with rfl | hB' <;>
        [exact (isSubBrick_iff).mpr (by decide);
          exact (List.mem_singleton.mp hB') ▸ (isSubBrick_iff).mpr (by decide)],
      by decide, fun y ↦ by fin_cases y <;> decide, fun x ↦ by fin_cases x <;> decide⟩,
      by decide⟩
  have hW1_comp : IsCompleteBipartiteBrick c6Graph c6W1 := by
    rw [isCompleteBipartiteBrick_def]; decide
  have hW2_comp : IsCompleteBipartiteBrick c6Graph c6W2 := by
    rw [isCompleteBipartiteBrick_def]; decide
  have hW1_conn : (c6W1.induceGraph (brickGraph c6Graph c6W1)).Connected := by
    refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_)
      ⟨⟨0, Brick.mem_verts.mpr (by decide)⟩⟩
    have hto0 : ∀ w : c6W1.verts,
        (c6W1.induceGraph (brickGraph c6Graph c6W1)).Reachable w
          ⟨0, Brick.mem_verts.mpr (by decide)⟩ := fun ⟨w, hw⟩ ↦ by
      rw [Brick.mem_verts] at hw
      fin_cases w <;> first
        | exact .refl _
        | exact SimpleGraph.Adj.reachable
            (by simp only [Brick.induceGraph_adj, brickGraph_adj]; decide)
        | exact absurd hw (by decide)
    exact (hto0 u).trans (hto0 v).symm
  have hW2_conn : (c6W2.induceGraph (brickGraph c6Graph c6W2)).Connected := by
    refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_)
      ⟨⟨5, Brick.mem_verts.mpr (by decide)⟩⟩
    have hto5 : ∀ w : c6W2.verts,
        (c6W2.induceGraph (brickGraph c6Graph c6W2)).Reachable w
          ⟨5, Brick.mem_verts.mpr (by decide)⟩ := fun ⟨w, hw⟩ ↦ by
      rw [Brick.mem_verts] at hw
      fin_cases w <;> first
        | exact .refl _
        | exact SimpleGraph.Adj.reachable
            (by simp only [Brick.induceGraph_adj, brickGraph_adj]; decide)
        | exact absurd hw (by decide)
    exact (hto5 u).trans (hto5 v).symm
  let M₀ : Finset (Fin 6 × Fin 6) := {(4, 0), (3, 1), (5, 2)}
  have hM₀ : IsGridMatching c6Graph c6Brick M₀ := ⟨by simp [M₀, c6Brick, c6Graph], by
    simp only [M₀, Finset.mem_insert, Finset.mem_singleton]
    rintro c₁ (rfl | rfl | rfl) c₂ (rfl | rfl | rfl) h <;> simp_all [doNotSee_iff]⟩
  have hM₀_max : IsMaxGridMatching c6Graph c6Brick M₀ :=
    ⟨hM₀, fun _ hM' ↦ hM'.card_le_small.trans (by rw [Brick.small_def]; decide)⟩
  refine ⟨hamb, by rw [Brick.isBalanced_iff]; decide, hno, hconnG, hnc, ⟨hconn, hmexc⟩,
    ⟨hconn, (isExcessive_iff_exists_isMExcessive _ _).mpr ⟨1, hmexc⟩⟩, hbtf, ⟨hW1_conn, by
      rw [isMExcessive_iff, characteristic_eq_long_of_isCompleteBipartiteBrick hW1_comp,
        Brick.long_def]; decide⟩,
    ⟨hW2_conn, by
      rw [isMExcessive_iff, characteristic_eq_long_of_isCompleteBipartiteBrick hW2_comp,
        Brick.long_def]; decide⟩,
    fun hforb ↦ hforb.2.2.2 M₀ hM₀_max (by simp [M₀])⟩

end AtomicMinimalityAndCounterexample

section EquivalenceRelationsAndDMComparison

variable {V : Type*}

/-- `Remark 9.6`: `ad.dBlocks` and `ad.eBlocks` partition `D.verts` and
`E.verts` by undirected graph reachability in `G₀[D]` and `G₀[E]`, whereas `ad.cBlocks` partitions
`C₀` by strong connectivity in the embedded digraph `embeddedDigraph G C₀ M_C`. -/
theorem AtomicDecomp.partition_principles {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) (hno_c : ∀ C ∈ ad.cBlocks, NoIsolated G C) :
    (∀ D, ad.exc.dBlock = some D → ∀ {B₁ B₂}, B₁ ∈ ad.dBlocks → B₂ ∈ ad.dBlocks →
        (B₁ = B₂ ↔ ∃ u ∈ B₁.verts, ∃ v ∈ B₂.verts, ∃ (hu : u ∈ D.verts) (hv : v ∈ D.verts),
          (D.induceGraph (brickGraph G D)).Reachable ⟨u, hu⟩ ⟨v, hv⟩)) ∧
      (∀ E, ad.exc.eBlock = some E → ∀ {B₁ B₂}, B₁ ∈ ad.eBlocks → B₂ ∈ ad.eBlocks →
        (B₁ = B₂ ↔ ∃ u ∈ B₁.verts, ∃ v ∈ B₂.verts, ∃ (hu : u ∈ E.verts) (hv : v ∈ E.verts),
          (E.induceGraph (brickGraph G E)).Reachable ⟨u, hu⟩ ⟨v, hv⟩)) ∧
      (∀ (hneC : ad.cBlocks ≠ []) {M_C : Finset (V × V)}
        (hMC : IsGridMatching G (ad.exc.coreBrick hneC) M_C)
        (hc : M_C.card = (ad.exc.coreBrick hneC).col.card),
        ∀ B : Brick V, B ∈ ad.cBlocks ↔
          ∃ C : @Quiver.StronglyConnectedComponent (ad.exc.coreBrick hneC).col
              ⟨(embeddedDigraph G (ad.exc.coreBrick hneC) M_C).AdjHom⟩,
            sccBrick (ad.exc.coreBrick_properties hneC).2.1 hMC hc C = B) := by
  have reach_part : ∀ (R : Brick V) (W : List (Brick V)), IsComponentBrickPartition G R W →
      ∀ (B₁ B₂ : Brick V), B₁ ∈ W → B₂ ∈ W → (B₁ = B₂ ↔ ∃ u ∈ B₁.verts, ∃ v ∈ B₂.verts,
        ∃ (hu : u ∈ R.verts) (hv : v ∈ R.verts),
          (R.induceGraph (brickGraph G R)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) := by
    intro R W hpart B₁ B₂ h₁ h₂
    obtain ⟨hmem, _, _⟩ := (isComponentBrickPartition_def G R W).mp hpart
    refine ⟨fun hEq ↦ ?_, fun ⟨u, hu₁, v, hv₂, huR, hvR, hr⟩ ↦ ?_⟩
    · subst hEq; obtain ⟨x, hx⟩ := B₁.col_nonempty
      have hxV := B₁.col_subset_verts hx
      exact ⟨x, hxV, x, hxV, (hmem B₁ h₁).1.verts_subset hxV, (hmem B₁ h₁).1.verts_subset hxV,
        .refl _⟩
    · by_contra hne
      have hclosed : ∀ {a b : R.verts},
          (R.induceGraph (brickGraph G R)).Adj a b → a.1 ∈ B₁.verts → b.1 ∈ B₁.verts := by
        intro a b hadj haB
        obtain ⟨hadjG, hparts⟩ := brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)
        rcases hparts with ⟨haC, hbR⟩ | ⟨haR, hbC⟩
        · have haC₁ : a.1 ∈ B₁.col := (Brick.mem_verts.mp haB).elim id
            fun h ↦ (R.notMem_row_of_mem_col haC ((hmem B₁ h₁).1.1 h)).elim
          exact B₁.row_subset_verts (hpart.mem_row_of_adj h₁ haC₁ hbR hadjG)
        · have haR₁ : a.1 ∈ B₁.row := (Brick.mem_verts.mp haB).elim
            (fun h ↦ (R.notMem_col_of_mem_row haR ((hmem B₁ h₁).1.2 h)).elim) id
          exact B₁.col_subset_verts (hpart.mem_col_of_adj h₁ hbC haR₁ hadjG.symm)
      have hwalk : ∀ {a b : R.verts},
          (R.induceGraph (brickGraph G R)).Walk a b → a.1 ∈ B₁.verts → b.1 ∈ B₁.verts := by
        intro a b q
        induction q with
        | nil => exact id
        | cons hadj _ ih => exact fun ha ↦ ih (hclosed hadj ha)
      have hvB₁ : v ∈ B₁.verts := by
        obtain ⟨p⟩ := hr
        exact hwalk p hu₁
      exact Finset.disjoint_left.mp (hpart.disjoint_and_no_cross_adj h₁ h₂ hne).1 hvB₁ hv₂
  refine ⟨fun D hD {B₁ B₂} ↦ reach_part D ad.dBlocks (ad.dBlocks_part D hD) B₁ B₂,
    fun E hE {B₁ B₂} ↦ reach_part E ad.eBlocks (ad.eBlocks_part E hE) B₁ B₂,
    fun hneC M_C hMC hc ↦ ad.exc.core_scc_eq_cBlocks hneC (ad.forall_noIsolated_exc hno_c) hMC hc⟩

private lemma length_le_sum_col_card {V : Type*} :
    ∀ l : List (Brick V), l.length ≤ (l.map (·.col.card)).sum
  | [] => by simp
  | B :: tl => by
    have hB : 1 ≤ B.col.card := B.col_card_pos
    have htl := length_le_sum_col_card tl
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Separation witness for `Remark 9.6` on `p4Brick`: the ambient graph
`p4Graph` (equal to the core `C₀`) is connected (one connected component), whereas
`(atomicDecomp hle hno).cBlocks` has `2` distinct SCC blocks (`dBlocks = []`, `eBlocks = []`). -/
theorem p4Brick_no_single_equiv :
    ∃ (hle : p4Brick.col.card ≤ p4Brick.row.card) (hno : NoIsolated p4Graph p4Brick),
      (p4Brick.induceGraph (brickGraph p4Graph p4Brick)).Connected ∧
        (atomicDecomp hle hno).dBlocks = [] ∧
        (atomicDecomp hle hno).eBlocks = [] ∧
        (atomicDecomp hle hno).cBlocks.length = 2 := by
  obtain ⟨_, hbal, hconn, hno, _, _, _, hlim, _, _⟩ := p4Brick_counterexample
  have hle : p4Brick.col.card ≤ p4Brick.row.card := hbal.le
  let ad := atomicDecomp hle hno
  have hnd : ¬ IsDeficient p4Graph p4Brick := fun h ↦ by
    rw [isLiminal_iff] at hlim; rw [isDeficient_iff] at h; omega
  have hD : ad.exc.dBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun D h ↦
    hnd (ad.exc.dBlock_isSome_iff.mp (by simp [h]))
  have hE : ad.exc.eBlock = none := Option.eq_none_iff_forall_ne_some.mpr fun E h ↦
    (ad.exc.eBlock_isSome_iff.mp (by simp [h])).elim (· hbal) hnd
  have hcl : 2 ≤ ad.cBlocks.length := by
    by_contra hlt
    have hge1 : 1 ≤ ad.cBlocks.length := by
      by_contra hz
      have hnil := ad.exc.isBTF.1.ne_nil
      have hc_nil : ad.exc.cBlocks = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← AtomicDecomp.cBlocks_def]; omega)
      rw [hD, hE, hc_nil] at hnil
      simp at hnil
    obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp (by omega : ad.cBlocks.length = 1)
    rw [AtomicDecomp.cBlocks_def] at hC
    have hsp : IsBrickSeqPartition p4Brick [C] := by
      simpa [hD, hE, hC] using ad.exc.isBTF.1
    have hEq : C = p4Brick := IsSubBrick.antisymm (hsp.isSubBrick List.mem_cons_self)
      ⟨fun y hy ↦ let ⟨_, hB', hyB'⟩ := (hsp.2.2.1 y).mp hy
        List.mem_singleton.mp hB' ▸ hyB',
       fun x hx ↦ let ⟨_, hB', hxB'⟩ := (hsp.2.2.2 x).mp hx
        List.mem_singleton.mp hB' ▸ hxB'⟩
    have hexc : IsExcessive p4Graph p4Brick :=
      hEq ▸ (ad.exc.cBlocks_spec C (by simp [hC])).2
    rw [isLiminal_iff] at hlim; rw [isExcessive_iff] at hexc; omega
  have hsum : (ad.cBlocks.map (·.col.card)).sum = 2 := by
    have hs := ad.exc.isBTF.1.sum_col_card
    simp only [hD, hE, Option.toList_none, List.nil_append, List.append_nil] at hs
    exact hs.trans (by decide)
  have hlen_le : ad.cBlocks.length ≤ (ad.cBlocks.map (·.col.card)).sum :=
    length_le_sum_col_card ad.cBlocks
  refine ⟨hle, hno, hconn, ad.dBlocks_none hD, ad.eBlocks_none hE, ?_⟩
  change ad.cBlocks.length = 2
  omega

/-- Exact DM-coincidence characterization (`Remark 9.7`, lines 1922--1932): each nonempty region of
`ad.exc` consists of a single atomic block iff `ad.dBlocks.length ≤ 1 ∧ ad.cBlocks.length ≤ 1 ∧
ad.eBlocks.length ≤ 1` (reducing to `1 ∧ 1 ∧ 1` when all three regions are present). -/
theorem AtomicDecomp.coincides_with_dm_regions_iff {G : SimpleGraph V} {T₀ : Brick V}
    (ad : AtomicDecomp G T₀) :
    ((∀ D, ad.exc.dBlock = some D → ad.dBlocks = [D]) ∧
      (∀ hneC : ad.cBlocks ≠ [], ∃ C, ad.cBlocks = [C] ∧ C = ad.exc.coreBrick hneC) ∧
      (∀ E, ad.exc.eBlock = some E → ad.eBlocks = [E])) ↔
      ad.dBlocks.length ≤ 1 ∧ ad.cBlocks.length ≤ 1 ∧ ad.eBlocks.length ≤ 1 := by
  have single_comp_eq : ∀ {R : Brick V} {W : List (Brick V)},
      IsComponentBrickPartition G R W → W.length = 1 → W = [R] := by
    intro R W hpart hlen
    obtain ⟨B, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨_, hcov, _⟩ := (isComponentBrickPartition_def G R [B]).mp hpart
    have hEq : B = R := IsSubBrick.antisymm (hpart.subBrick List.mem_cons_self)
      ⟨fun y hy ↦ let ⟨_, hB', hyV⟩ := hcov y (R.row_subset_verts hy)
        (Brick.mem_verts.mp (List.mem_singleton.mp hB' ▸ hyV)).elim
          (fun h ↦ (R.notMem_col_of_mem_row hy ((hpart.subBrick List.mem_cons_self).2 h)).elim) id,
       fun x hx ↦ let ⟨_, hB', hxV⟩ := hcov x (R.col_subset_verts hx)
        (Brick.mem_verts.mp (List.mem_singleton.mp hB' ▸ hxV)).elim id
          fun h ↦ (R.notMem_row_of_mem_col hx ((hpart.subBrick List.mem_cons_self).1 h)).elim⟩
    rw [hEq]
  refine ⟨fun ⟨hD, hC, hE⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hD, hC, hE⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · cases hd : ad.exc.dBlock with
    | none => simp [ad.dBlocks_none hd]
    | some D => simp [hD D hd]
  · by_cases hne : ad.cBlocks = []
    · simp only [hne, List.length_nil, Nat.zero_le]
    · obtain ⟨C, hCeq, _⟩ := hC hne; simp only [hCeq, List.length_singleton, le_refl]
  · cases he : ad.exc.eBlock with
    | none => simp [ad.eBlocks_none he]
    | some E => simp [hE E he]
  · intro D hd
    have hpos := List.length_pos_of_ne_nil (ad.dBlocks_part D hd).ne_nil
    exact single_comp_eq (ad.dBlocks_part D hd) (by omega)
  · intro hne
    have hpos := List.length_pos_of_ne_nil hne
    obtain ⟨C, hCeq⟩ := List.length_eq_one_iff.mp (by omega : ad.cBlocks.length = 1)
    have hpart := (ad.exc.coreBrick_properties hne).2.2.1
    rw [← AtomicDecomp.cBlocks_def, hCeq] at hpart
    have hEq : C = ad.exc.coreBrick hne := IsSubBrick.antisymm
      (hpart.isSubBrick List.mem_cons_self)
      ⟨fun y hy ↦ let ⟨_, hB', hyB'⟩ := (hpart.2.2.1 y).mp hy
        List.mem_singleton.mp hB' ▸ hyB',
       fun x hx ↦ let ⟨_, hB', hxB'⟩ := (hpart.2.2.2 x).mp hx
        List.mem_singleton.mp hB' ▸ hxB'⟩
    exact ⟨C, hCeq, hEq⟩
  · intro E he
    have hpos := List.length_pos_of_ne_nil (ad.eBlocks_part E he).ne_nil
    exact single_comp_eq (ad.eBlocks_part E he) (by omega)

/-- DM coincidence witness without `D` or `E` (`Remark 9.7`, lines 1928--1931): on
`k33MinusEdgeBrick`, atomic and DM decompositions coincide (`dBlocks = []`,
`cBlocks = [k33MinusEdgeBrick]`, `eBlocks = []`) even though `dBlocks.length = 0 ≠ 1` and
`eBlocks.length = 0 ≠ 1`. -/
theorem k33MinusEdge_coincides_without_DE :
    ∃ (hle : k33MinusEdgeBrick.col.card ≤ k33MinusEdgeBrick.row.card)
      (hno : NoIsolated k33MinusEdgeGraph k33MinusEdgeBrick),
      let ad := atomicDecomp hle hno
      ad.dBlocks = [] ∧ ad.cBlocks = [k33MinusEdgeBrick] ∧ ad.eBlocks = [] ∧
        (∀ D, ad.exc.dBlock = some D → ad.dBlocks = [D]) ∧
        (∀ hneC : ad.cBlocks ≠ [], ∃ C, ad.cBlocks = [C] ∧ C = ad.exc.coreBrick hneC) ∧
        (∀ E, ad.exc.eBlock = some E → ad.eBlocks = [E]) := by
  obtain ⟨_, hno, _, _, hbal, hmexc, _⟩ := k33MinusEdge_embeddedDigraph_noninjective
  have hle : k33MinusEdgeBrick.col.card ≤ k33MinusEdgeBrick.row.card := hbal.le
  let ad := atomicDecomp hle hno
  have hexc : IsExcessive k33MinusEdgeGraph k33MinusEdgeBrick :=
    (isExcessive_iff_exists_isMExcessive _ _).mpr ⟨1, hmexc⟩
  obtain ⟨hD, _, hcase⟩ := ad.exc.eq_singleton_of_isExcessive hle hexc
  rcases hcase with ⟨_, hC, hE⟩ | ⟨hv, _, _⟩
  · have hd0 : ad.dBlocks = [] := ad.dBlocks_none hD
    have he0 : ad.eBlocks = [] := ad.eBlocks_none hE
    rw [← AtomicDecomp.cBlocks_def] at hC
    have hcoin := (ad.coincides_with_dm_regions_iff).mpr (by simp [hd0, hC, he0])
    exact ⟨hle, hno, hd0, hC, he0, hcoin⟩
  · rw [Brick.isBalanced_iff] at hbal; rw [Brick.isVertical_iff] at hv; omega

end EquivalenceRelationsAndDMComparison

end Papers.arxiv_2608_20051
