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

public import Papers.arxiv_2608_20051.AtomicDecomposition
public import Papers.arxiv_2608_20051.ClassificationAndExamples

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic

/-!
# Main Results of the Paper (Section 4) and Boundary Witnesses

This module packages the five headline theorems and corollaries stated in Section 4
(`Theorem 4.1`--`Corollary 4.5`, lines 405--486) of `arXiv:2608.20051` in Lean with standard axioms,
connecting them directly to the full grid-model development across Sections 5--9, together with
the two remaining boundary counterexamples documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2608_20051.fundamental_excessiveness_properties`: `Theorem 4.1` unifying
  $k$-expansion generalization, Strong Marriage Condition equivalence on balanced bricks,
  quantitative $m$-extendability, and the two non-definitional characterizations of atomicity
  (extendability and minimal indecomposability).
- `Papers.arxiv_2608_20051.thm_excess_fundamental_literal_boundary`: boundary witness for the
  literal wording of `Theorem 4.1(i)` when `X.Nonempty` or `0 < k` is omitted.
- `Papers.arxiv_2608_20051.NoIsolated.of_isAmbientGraph_connected`,
  `Papers.arxiv_2608_20051.canonical_atomic_decomposition`,
  `Papers.arxiv_2608_20051.canonical_atomic_decomposition_connected`: `Theorem 4.2` establishing
  existence, five structural properties (atomicity, DM refinement, forbidden inter-region edges,
  additive matching factorization, and canonical uniqueness invariant under choice of maximum hole
  and maximum matching) for vertically oriented bipartite bricks and connected ambient bipartite
  graphs.
- `Papers.arxiv_2608_20051.de_structural_symmetry`: `Corollary 4.3` on the transpose structural
  symmetry, canonical components, and exact imbalance parameters of `D` and `E`.
- `Papers.arxiv_2608_20051.mpis_distribLattice_of_isDeficient`,
  `Papers.arxiv_2608_20051.maxIndepSet_distribLattice_of_not_isExcessive`: `Theorem 4.4`
  establishing distributive lattice order isomorphisms with `LowerSet (CBlockPoset dec)` for MPISs
  when $\delta > 0$ and for all maximum independent sets across all non-excessive bricks.
- `Papers.arxiv_2608_20051.structural_classification`: `Corollary 4.5` packaging the eleven-class
  structural partition, the seven excluded-class obstructions, and realizability across all eleven
  classes.
- `Papers.arxiv_2608_20051.cBlock_swap_in_place_counterexample`: concrete `Fin 8` witness for the
  Section 8 BTF swapping remark (`Remark 8.13`, lines 1796--1797) showing why arbitrary in-place
  swaps fail while valid BTF permutations exist iff `¬ p ≤ q`.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 4 (`Theorem 4.1`--`Corollary 4.5`, lines 405--486): `Theorem 4.1`, `Theorem 4.2`,
  `Corollary 4.3`, `Theorem 4.4`, and `Corollary 4.5`.

## Formalization Notes

- Section 4 (`Theorem 4.1(i)`, `arXiv:2608.20051` line 418): states
  "$|N(X)| \ge |X| + k$ for all $X \subseteq A$", omitting "nonempty" (present in
  `Definition 5.22`, line 850), and writes "then $G$ is at least $m$-excessive with $m \ge k$". At
  $X = \emptyset$, $|N(\emptyset)| = 0 \ge k$ forces $k = 0$, and at $k = 0$ Hall bricks such as
  `p4Brick` are $0$-expanding yet liminal ($m = 0$, not excessive)
  (`thm_excess_fundamental_literal_boundary`). Under `X.Nonempty` (`IsMExpanding`) and `0 < k`,
  the claim holds verbatim (`fundamental_excessiveness_properties`).
- Section 8 (`Remark 8.13`, `arXiv:2608.20051` lines 1796--1797): states two blocks $C_i$ and $C_j$
  can be swapped to a valid BTF iff there is no directed path of green edges from $C_i$ to $C_j$.
  Swapping non-adjacent incomparable blocks in place can break BTF (and the directed-path
  condition is asymmetric), witnessed on `swapChainBrick` (`Fin 8`) in
  `cBlock_swap_in_place_counterexample`.
-/

public section

namespace Papers.arxiv_2608_20051

section MainResultsSection4

variable {V : Type*}

/-- `Theorem 4.1` (Fundamental Properties of Excessiveness):
unifies $k$-expansion generalization (with `0 < k`), Strong Marriage Condition equivalence on
balanced bricks, quantitative $m$-extendability, and the extendability and indecomposability
characterizations of atomicity. -/
theorem fundamental_excessiveness_properties {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    ((∀ k : ℕ, IsMExpanding G T₀ k →
        (k : ℤ) ≤ characteristic G T₀ ∧
          (0 < k → ∃ m : ℕ, k ≤ m ∧ IsMExcessive G T₀ m)) ∧
      (∀ m : ℕ, IsMExcessive G T₀ m → IsMExpanding G T₀ (min m T₀.imb))) ∧
      (T₀.IsBalanced → (IsExcessive G T₀ ↔ SatisfiesSMC G T₀) ∧
        (IsAtomic G T₀ ↔ SatisfiesSMC G T₀)) ∧
      ((∀ m : ℕ, IsMExcessive G T₀ m → IsMExtendable G T₀ m) ∧
        (IsAtomic G T₀ ↔ (T₀.induceGraph (brickGraph G T₀)).Connected ∧
          ∃ m > 0, IsMExtendable G T₀ m) ∧
        (IsAtomic G T₀ ↔ IsExcessive G T₀ ∧ ¬ ∃ W : List (Brick V),
          IsBrickSeqPartition T₀ W ∧ 2 ≤ W.length ∧ (∀ B ∈ W, IsExcessive G B) ∧
            W.Pairwise fun B₁ B₂ ↦
              (∀ x ∈ B₁.col, ∀ y ∈ B₂.row, ¬ G.Adj x y) ∧
              (∀ x ∈ B₂.col, ∀ y ∈ B₁.row, ¬ G.Adj x y))) := by
  refine ⟨⟨fun k hk ↦ ⟨hk.le_characteristic hle, fun hkpos ↦ hk.exists_isMExcessive hle hkpos⟩,
      fun m hm ↦ hm.isMExpanding_min_of_le hle hno⟩,
    fun hbal ↦ ?_,
    fun m hm ↦ hm.isMExtendable hno,
    isAtomic_iff_connected_and_exists_isMExtendable hno,
    isAtomic_iff_no_edgeFree_excessive_partition hno⟩
  have hsmc := satisfiesSMC_iff_isExcessive hbal hno
  exact ⟨hsmc.symm, ⟨fun hatom ↦ hsmc.mpr hatom.2,
    fun h ↦ ((hsmc.mp h).isAtomic_of_isBalanced hbal hno).2⟩⟩

/-- Boundary witness for the literal wording of `Theorem 4.1(i)`:
without `X.Nonempty`, testing `X = ∅` forces `k = 0`; and at `k = 0`, `p4Brick` satisfies all
standing assumptions and is $0$-expanding yet liminal (`¬ IsExcessive p4Graph p4Brick`). -/
theorem thm_excess_fundamental_literal_boundary :
    (∀ {W : Type*} {G : SimpleGraph W} {T : Brick W} {k : ℕ},
      (∀ X ⊆ T.col, X.card + k ≤ (neighborsInRow G T X).card) → k = 0) ∧
      (IsAmbientGraph p4Graph p4Brick ∧ p4Brick.IsBalanced ∧ p4Graph.Connected ∧
        NoIsolated p4Graph p4Brick ∧ IsMExpanding p4Graph p4Brick 0 ∧
        ¬ IsExcessive p4Graph p4Brick ∧ IsLiminal p4Graph p4Brick) := by
  refine ⟨fun {W G T k} hall ↦ ?_, ?_⟩
  · have h0 := hall ∅ (Finset.empty_subset _)
    have hN : neighborsInRow G T ∅ = ∅ := by
      ext y; rw [mem_neighborsInRow]; simp
    rw [hN, Finset.card_empty] at h0
    simp only [zero_add, Nat.le_zero] at h0
    exact h0
  · obtain ⟨hamb, hbal, _, hno, _, _, _, hlim, _, _⟩ := p4Brick_counterexample
    have hconnG : p4Graph.Connected := ⟨fun u v ↦ by
      have hto0 : ∀ x : Fin 4, p4Graph.Reachable x 0 := fun x ↦ by
        fin_cases x
        · exact SimpleGraph.Reachable.refl 0
        · exact (SimpleGraph.Adj.reachable (by decide : p4Graph.Adj 1 3)).trans
            (SimpleGraph.Adj.reachable (by decide))
        · exact SimpleGraph.Adj.reachable (by decide)
        · exact SimpleGraph.Adj.reachable (by decide)
      exact (hto0 u).trans (hto0 v).symm⟩
    have hexp0 : IsMExpanding p4Graph p4Brick 0 := fun X hX _ ↦ by
      have hhall := (satisfiesHall_iff_satisfiesHoleCondition hno).mpr
        ((satisfiesHoleCondition_iff_not_isDeficient p4Graph p4Brick).mpr fun hd ↦ by
          rw [isLiminal_iff] at hlim; rw [isDeficient_iff] at hd; omega)
      simpa using hhall.1 hbal.le X hX
    exact ⟨hamb, hbal, hconnG, hno, hexp0,
      fun he ↦ by rw [isLiminal_iff] at hlim; rw [isExcessive_iff] at he; omega, hlim⟩

/-- Any connected ambient bipartite graph `IsAmbientGraph G T₀` has no isolated vertices
(`NoIsolated G T₀`). -/
theorem NoIsolated.of_isAmbientGraph_connected {G : SimpleGraph V} {T₀ : Brick V}
    (hamb : IsAmbientGraph G T₀) (hconn : G.Connected) : NoIsolated G T₀ := by
  refine ⟨fun x hxC ↦ ?_, fun y hyR ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := T₀.row_nonempty
    have hne : x ≠ y₀ := fun h ↦ T₀.notMem_row_of_mem_col hxC (h ▸ hy₀)
    obtain ⟨w⟩ := hconn x y₀
    cases w with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      rename_i u _
      rcases hamb.1.mem_of_adj hadj with ⟨_, huR⟩ | ⟨hxR, _⟩
      · exact ⟨u, huR, hadj⟩
      · exact (T₀.notMem_row_of_mem_col hxC hxR).elim
  · obtain ⟨x₀, hx₀⟩ := T₀.col_nonempty
    have hne : y ≠ x₀ := fun h ↦ T₀.notMem_col_of_mem_row hyR (h ▸ hx₀)
    obtain ⟨w⟩ := hconn y x₀
    cases w with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      rename_i u _
      rcases hamb.1.mem_of_adj hadj with ⟨hyC, _⟩ | ⟨_, huC⟩
      · exact (T₀.notMem_col_of_mem_row hyR hyC).elim
      · exact ⟨u, huC, hadj.symm⟩

private lemma atomicDecomp_forall_noIsolated_cBlocks {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    ∀ C ∈ (atomicDecomp hle hno).cBlocks, NoIsolated G C := by
  rw [atomicDecomp_def]
  exact atomicDecompWith_forall_noIsolated_cBlocks (classicalMaxHoleAlg G) hle hno

/-- `Theorem 4.2` (Main theorem: Canonical Atomic Decomposition) for any
vertically oriented isolated-free bipartite brick `T₀`: constructs `ad := atomicDecomp hle hno`
satisfying BTF, properties (1)--(5), matching factorization, and invariance across both `MaxHoleAlg`
oracles and maximum grid matchings via Dulmage--Mendelsohn equivalence. -/
theorem canonical_atomic_decomposition [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) :
    let ad := atomicDecomp hle hno
    IsBTF G T₀ ad.toList ∧
      (∀ B ∈ ad.toList, (∃ m > 0, IsMAtomic G B m) ∧ IsAtomic G B) ∧
      ((∀ Dᵢ ∈ ad.dBlocks, Dᵢ.IsHorizontal ∧ ¬ Dᵢ.IsBalanced) ∧
        (∀ Cₗ ∈ ad.cBlocks, Cₗ.IsBalanced) ∧
        (∀ Eⱼ ∈ ad.eBlocks, Eⱼ.IsVertical ∧ ¬ Eⱼ.IsBalanced)) ∧
      ((∀ B ∈ ad.exc.toList, IsExcessive G B) ∧
        (∀ D, ad.exc.dBlock = some D → IsComponentBrickPartition G D ad.dBlocks) ∧
        (∀ E, ad.exc.eBlock = some E → IsComponentBrickPartition G E ad.eBlocks) ∧
        (∀ {D₁ D₂ : Brick V}, D₁ ∈ ad.dBlocks → D₂ ∈ ad.dBlocks → D₁ ≠ D₂ →
          Disjoint D₁.verts D₂.verts ∧
            (∀ x ∈ D₁.col, ∀ y ∈ D₂.row, ¬ G.Adj x y) ∧
            (∀ x ∈ D₂.col, ∀ y ∈ D₁.row, ¬ G.Adj x y)) ∧
        (∀ {E₁ E₂ : Brick V}, E₁ ∈ ad.eBlocks → E₂ ∈ ad.eBlocks → E₁ ≠ E₂ →
          Disjoint E₁.verts E₂.verts ∧
            (∀ x ∈ E₁.col, ∀ y ∈ E₂.row, ¬ G.Adj x y) ∧
            (∀ x ∈ E₂.col, ∀ y ∈ E₁.row, ¬ G.Adj x y))) ∧
      (∀ {B₁ B₂ : Brick V}, B₁ ∈ ad.toList → B₂ ∈ ad.toList → B₁ ≠ B₂ →
        ∀ {cell : V × V}, cell.1 ∈ B₁.row → cell.2 ∈ B₂.col → HasDot G cell →
          IsForbiddenDot G T₀ cell) ∧
      (maxMatchingSize G T₀ = (ad.toList.map Brick.small).sum ∧
        (∀ M : Finset (V × V), IsMaxGridMatching G T₀ M ↔
          (∀ B ∈ ad.toList, IsMaxGridMatching G B (M ∩ (B.row ×ˢ B.col))) ∧
            ∀ cell ∈ M, ∃ B ∈ ad.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col)) ∧
      ((∀ 𝒜 : MaxHoleAlg G,
          let ad' := atomicDecompWith 𝒜 hle hno
          ad.exc.dBlock = ad'.exc.dBlock ∧ ad.exc.eBlock = ad'.exc.eBlock ∧
            ad.dBlocks.Perm ad'.dBlocks ∧ ad.cBlocks.Perm ad'.cBlocks ∧
            ad.eBlocks.Perm ad'.eBlocks ∧ ad.toList.Perm ad'.toList) ∧
        (∀ {M₀ : Finset (V × V)}, IsMaxGridMatching G T₀ M₀ →
          (∀ B, ad.exc.dBlock = some B → B.col = dmDCol G T₀ M₀ ∧ B.row = dmDRow G T₀ M₀) ∧
            (∀ B, ad.exc.eBlock = some B → B.row = dmERow G T₀ M₀ ∧ B.col = dmECol G T₀ M₀) ∧
            (∀ hneC : ad.cBlocks ≠ [],
              (ad.exc.coreBrick hneC).col = dmCoreCols G T₀ M₀ ∧
                (ad.exc.coreBrick hneC).row = dmCoreRows G T₀ M₀)) ∧
        (∀ {cs' : List (Brick V)}, ad.cBlocks.Perm cs' →
          (IsBTF G T₀ (ad.exc.dBlock.toList ++ cs' ++ ad.exc.eBlock.toList) ↔
            cs'.Pairwise fun C₁ C₂ ↦ ∀ x ∈ C₁.col, ∀ y ∈ C₂.row, ¬ G.Adj x y))) := by
  intro ad
  have hno_c := atomicDecomp_forall_noIsolated_cBlocks hle hno
  have hbaa := ad.blocks_atomic_and_arithmetic hno_c
  refine ⟨ad.isBTF, fun B hB ↦ ?_,
    ⟨fun Dᵢ hDᵢ ↦ (hbaa.1 Dᵢ hDᵢ).2.2, fun Cₗ hCₗ ↦ (hbaa.2.1 Cₗ hCₗ).2.2,
      fun Eⱼ hEⱼ ↦ (hbaa.2.2.1 Eⱼ hEⱼ).2.2⟩,
    ⟨ad.exc.forall_isExcessive, fun D hD ↦ ad.dBlocks_part D hD, fun E hE ↦ ad.eBlocks_part E hE,
      ad.no_intra_region_edges.1, ad.no_intra_region_edges.2⟩,
    fun hB₁ hB₂ hne cell hr hc hd ↦ ad.inter_block_isForbiddenDot hle hno_c hB₁ hB₂ hne hr hc hd,
    ⟨(ad.maxMatchingSize_eq_sum hle hno_c).1, ad.isMaxGridMatching_iff hle hno_c⟩,
    ⟨fun 𝒜 ↦ by
        have hcu := atomicDecompWith_canonical_unique (classicalMaxHoleAlg G) 𝒜 hle hno
        dsimp only at hcu
        rw [← atomicDecomp_def hle hno] at hcu
        exact hcu,
      fun {M₀} hM₀ ↦ ?_, fun hp ↦ ad.exc.isBTF_perm_cBlocks_iff hp⟩⟩
  · rcases (ad.mem_toList_iff B).mp hB with hD | hC | hE
    · exact ⟨(hbaa.1 B hD).1, (hbaa.1 B hD).2.1⟩
    · exact ⟨(hbaa.2.1 B hC).1, (hbaa.2.1 B hC).2.1⟩
    · exact ⟨(hbaa.2.2.1 B hE).1, (hbaa.2.2.1 B hE).2.1⟩
  · have hdm := dm_eq_excessiveDecomp ad.exc hle (ad.forall_noIsolated_exc hno_c) hM₀
    exact ⟨fun B hB ↦ ⟨(hdm.1.1 B hB).1.symm, (hdm.1.1 B hB).2.symm⟩,
      fun B hB ↦ ⟨(hdm.2.1.1 B hB).1.symm, (hdm.2.1.1 B hB).2.symm⟩,
      fun hneC ↦ ⟨(hdm.2.2.2.2.2 hneC).1, (hdm.2.2.2.2.2 hneC).2.1⟩⟩

/-- Connected ambient-graph specialization of `Theorem 4.2`: requires only
`IsAmbientGraph G T₀`, `G.Connected`, and `T₀.col.card ≤ T₀.row.card`. -/
theorem canonical_atomic_decomposition_connected [DecidableEq V] {G : SimpleGraph V}
    {T₀ : Brick V} (hamb : IsAmbientGraph G T₀) (hconn : G.Connected)
    (hle : T₀.col.card ≤ T₀.row.card) :
    let hno := NoIsolated.of_isAmbientGraph_connected hamb hconn
    let ad := atomicDecomp hle hno
    IsBTF G T₀ ad.toList ∧
      (∀ B ∈ ad.toList, (∃ m > 0, IsMAtomic G B m) ∧ IsAtomic G B) ∧
      ((∀ Dᵢ ∈ ad.dBlocks, Dᵢ.IsHorizontal ∧ ¬ Dᵢ.IsBalanced) ∧
        (∀ Cₗ ∈ ad.cBlocks, Cₗ.IsBalanced) ∧
        (∀ Eⱼ ∈ ad.eBlocks, Eⱼ.IsVertical ∧ ¬ Eⱼ.IsBalanced)) ∧
      ((∀ B ∈ ad.exc.toList, IsExcessive G B) ∧
        (∀ D, ad.exc.dBlock = some D → IsComponentBrickPartition G D ad.dBlocks) ∧
        (∀ E, ad.exc.eBlock = some E → IsComponentBrickPartition G E ad.eBlocks) ∧
        (∀ {D₁ D₂ : Brick V}, D₁ ∈ ad.dBlocks → D₂ ∈ ad.dBlocks → D₁ ≠ D₂ →
          Disjoint D₁.verts D₂.verts ∧
            (∀ x ∈ D₁.col, ∀ y ∈ D₂.row, ¬ G.Adj x y) ∧
            (∀ x ∈ D₂.col, ∀ y ∈ D₁.row, ¬ G.Adj x y)) ∧
        (∀ {E₁ E₂ : Brick V}, E₁ ∈ ad.eBlocks → E₂ ∈ ad.eBlocks → E₁ ≠ E₂ →
          Disjoint E₁.verts E₂.verts ∧
            (∀ x ∈ E₁.col, ∀ y ∈ E₂.row, ¬ G.Adj x y) ∧
            (∀ x ∈ E₂.col, ∀ y ∈ E₁.row, ¬ G.Adj x y))) ∧
      (∀ {B₁ B₂ : Brick V}, B₁ ∈ ad.toList → B₂ ∈ ad.toList → B₁ ≠ B₂ →
        ∀ {cell : V × V}, cell.1 ∈ B₁.row → cell.2 ∈ B₂.col → HasDot G cell →
          IsForbiddenDot G T₀ cell) ∧
      (maxMatchingSize G T₀ = (ad.toList.map Brick.small).sum ∧
        (∀ M : Finset (V × V), IsMaxGridMatching G T₀ M ↔
          (∀ B ∈ ad.toList, IsMaxGridMatching G B (M ∩ (B.row ×ˢ B.col))) ∧
            ∀ cell ∈ M, ∃ B ∈ ad.toList, cell.1 ∈ B.row ∧ cell.2 ∈ B.col)) ∧
      ((∀ 𝒜 : MaxHoleAlg G,
          let ad' := atomicDecompWith 𝒜 hle hno
          ad.exc.dBlock = ad'.exc.dBlock ∧ ad.exc.eBlock = ad'.exc.eBlock ∧
            ad.dBlocks.Perm ad'.dBlocks ∧ ad.cBlocks.Perm ad'.cBlocks ∧
            ad.eBlocks.Perm ad'.eBlocks ∧ ad.toList.Perm ad'.toList) ∧
        (∀ {M₀ : Finset (V × V)}, IsMaxGridMatching G T₀ M₀ →
          (∀ B, ad.exc.dBlock = some B → B.col = dmDCol G T₀ M₀ ∧ B.row = dmDRow G T₀ M₀) ∧
            (∀ B, ad.exc.eBlock = some B → B.row = dmERow G T₀ M₀ ∧ B.col = dmECol G T₀ M₀) ∧
            (∀ hneC : ad.cBlocks ≠ [],
              (ad.exc.coreBrick hneC).col = dmCoreCols G T₀ M₀ ∧
                (ad.exc.coreBrick hneC).row = dmCoreRows G T₀ M₀)) ∧
        (∀ {cs' : List (Brick V)}, ad.cBlocks.Perm cs' →
          (IsBTF G T₀ (ad.exc.dBlock.toList ++ cs' ++ ad.exc.eBlock.toList) ↔
            cs'.Pairwise fun C₁ C₂ ↦ ∀ x ∈ C₁.col, ∀ y ∈ C₂.row, ¬ G.Adj x y))) :=
  canonical_atomic_decomposition hle (NoIsolated.of_isAmbientGraph_connected hamb hconn)

/-- `Corollary 4.3` (Structural Symmetry of `D` and `E`): for any vertically
oriented isolated-free brick `T₀` with both `D` and `E` present (`ad := atomicDecomp hle hno`),
`D.transpose` and `E` are both vertical excessive bricks of the same structural type,
`ad.dBlocks.map Brick.transpose` partitions `D.transpose` into unbalanced atomic blocks just as
`ad.eBlocks` partitions `E`, both regions are uniquely determined by the DM structure (independent
of maximum matching), and the block imbalances sum to `(deficit G T₀).toNat` and
`(T₀.row.card - T₀.col.card) + (deficit G T₀).toNat`. -/
theorem de_structural_symmetry {G : SimpleGraph V} {T₀ D E : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀)
    (hD : (atomicDecomp hle hno).exc.dBlock = some D)
    (hE : (atomicDecomp hle hno).exc.eBlock = some E) :
    let ad := atomicDecomp hle hno
    D.transpose.IsVertical ∧ IsExcessive G D.transpose ∧
      D.transpose.imb = (deficit G T₀).toNat ∧
      E.IsVertical ∧ IsExcessive G E ∧
      E.imb = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat ∧
      IsComponentBrickPartition G D ad.dBlocks ∧
      IsComponentBrickPartition G D.transpose (ad.dBlocks.map Brick.transpose) ∧
      IsComponentBrickPartition G E ad.eBlocks ∧
      (∀ Dᵢ ∈ ad.dBlocks, IsAtomic G Dᵢ ∧ Dᵢ.IsHorizontal ∧ ¬ Dᵢ.IsBalanced) ∧
      (∀ Eⱼ ∈ ad.eBlocks, IsAtomic G Eⱼ ∧ Eⱼ.IsVertical ∧ ¬ Eⱼ.IsBalanced) ∧
      (ad.dBlocks.map Brick.imb).sum = (deficit G T₀).toNat ∧
      (ad.eBlocks.map Brick.imb).sum = (T₀.row.card - T₀.col.card) + (deficit G T₀).toNat ∧
      (∀ {M₀ : Finset (V × V)}, IsMaxGridMatching G T₀ M₀ →
        D.col = dmDCol G T₀ M₀ ∧ D.row = dmDRow G T₀ M₀ ∧
          E.row = dmERow G T₀ M₀ ∧ E.col = dmECol G T₀ M₀) := by
  classical
  intro ad
  have hno_c := atomicDecomp_forall_noIsolated_cBlocks hle hno
  have hno_exc := ad.forall_noIsolated_exc hno_c
  have hsym := dBlock_eBlock_structural_symmetry ad.exc hD hE hno_exc
  have hbaa := ad.blocks_atomic_and_arithmetic hno_c
  have hDp := ad.dBlocks_part D hD
  have hEp := ad.eBlocks_part E hE
  refine ⟨hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2.1, hsym.2.2.2.2.1, hsym.2.2.2.2.2.1,
    hDp, isComponentBrickPartition_transpose hDp, hEp,
    fun Dᵢ hDᵢ ↦ (hbaa.1 Dᵢ hDᵢ).2, fun Eⱼ hEⱼ ↦ (hbaa.2.2.1 Eⱼ hEⱼ).2,
    (hbaa.2.2.2.1 D hD).1, (hbaa.2.2.2.2 E hE).1, fun {M₀} hM₀ ↦ ?_⟩
  have hdm := dm_eq_excessiveDecomp ad.exc hle hno_exc hM₀
  exact ⟨(hdm.1.1 D hD).1.symm, (hdm.1.1 D hD).2.symm,
    (hdm.2.1.1 E hE).1.symm, (hdm.2.1.1 E hE).2.symm⟩

/-- `Theorem 4.4` (MPIS distributive lattice, `δ > 0`): on any vertically
oriented isolated-free deficient brick `T₀`, `MaxProperIndepSetPoset` (ordered by $A$-side
projection inclusion `F₁.val ∩ T₀.col ⊆ F₂.val ∩ T₀.col`) is order-isomorphic to the ideal
lattice `LowerSet (CBlockPoset dec)` and therefore forms a distributive lattice. -/
theorem mpis_distribLattice_of_isDeficient {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) (hdef : IsDeficient G T₀) :
    let dec := (excessiveDecomp (G := G) hle).1
    Nonempty (LowerSet (CBlockPoset dec) ≃o MaxProperIndepSetPoset G T₀ hle hno hdef) ∧
      Nonempty (DistribLattice (MaxProperIndepSetPoset G T₀ hle hno hdef)) := by
  intro dec
  have hnb := forall_noIsolated_excessiveDecomp (G := G) hle hno
  exact ⟨⟨idealProperMPISOrderIso dec hle hnb
    ⟨dec.dBlock_isSome_iff.mpr hdef, dec.eBlock_isSome_iff.mpr (Or.inr hdef)⟩⟩,
    ⟨inferInstance⟩⟩

/-- `Theorem 4.4` (general non-excessive form, including liminal bricks): on
every vertically oriented isolated-free non-excessive brick `T₀`, `MaxIndepSetPoset` is order-
isomorphic to `LowerSet (CBlockPoset dec)` and forms a distributive lattice (coinciding with
`MaxProperIndepSetPoset` when `IsDeficient G T₀`), while `IsAdmissibleIdeal` selects the proper
MPISs. -/
theorem maxIndepSet_distribLattice_of_not_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hne : ¬ IsExcessive G T₀) (hno : NoIsolated G T₀) :
    let dec := (excessiveDecomp (G := G) hle).1
    Nonempty (LowerSet (CBlockPoset dec) ≃o MaxIndepSetPoset G T₀ hle hne hno) ∧
      Nonempty (DistribLattice (MaxIndepSetPoset G T₀ hle hne hno)) ∧
      Nonempty ({J : LowerSet (CBlockPoset dec) // IsAdmissibleIdeal dec J} ≃
        {F : Finset V // IsMaxProperIndepSet G T₀ F}) := by
  intro dec
  have hnb := forall_noIsolated_excessiveDecomp (G := G) hle hno
  exact ⟨⟨idealIndepSetOrderIso dec hle hne hnb⟩, ⟨inferInstance⟩,
    ⟨idealMPISEquiv dec hle hne hnb⟩⟩

/-- `Corollary 4.5` (Structural Classification): the $18$-element
structural invariant space splits into `11` realizable valid classes and `7` impossible excluded
classes with explicit obstructions. -/
theorem structural_classification :
    Fintype.card {t : ImbalanceClass × CharClass × CCountClass // IsValidClass t} = 11 ∧
      Fintype.card {t : ImbalanceClass × CharClass × CCountClass // ¬ IsValidClass t} = 7 ∧
      (∀ {W : Type*} {G : SimpleGraph W} {T₀ : Brick W}
        (hle : T₀.col.card ≤ T₀.row.card) (𝒜 : MaxHoleAlg G),
        IsValidClass (structTriple (excessiveDecompWith 𝒜 hle).1)) ∧
      (∀ t : ImbalanceClass × CharClass × CCountClass, IsValidClass t ↔
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (T₀ : Brick (Fin n))
          (hle : T₀.col.card ≤ T₀.row.card),
          IsAmbientGraph G T₀ ∧ G.Connected ∧ NoIsolated G T₀ ∧
            ¬ IsCompleteBipartiteBrick G T₀ ∧
            structTriple (excessiveDecomp (G := G) hle).1 = t) :=
  ⟨card_validClass, card_invalidClass,
    fun {_ _ _} hle 𝒜 ↦ main_classification_valid hle 𝒜,
    isValidClass_iff_realizable⟩

end MainResultsSection4

section CBlockSwapCounterexample

/-- Four-$C$-block bipartite graph on `Fin 8` (`0..3` columns, `4..7` rows) with matching edges
`i — (i + 4)` and green edges `C₀ → C₁`, `C₁ → C₃`, `C₂ → C₃`. -/
def swapChainGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u = 0 ∧ v = 4) ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ v = 6) ∨
      (u = 3 ∧ (v = 5 ∨ v = 6 ∨ v = 7))) ∨
    ((v = 0 ∧ u = 4) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨ (v = 2 ∧ u = 6) ∨
      (v = 3 ∧ (u = 5 ∨ u = 6 ∨ u = 7)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel swapChainGraph.Adj := fun u v ↦ inferInstanceAs (Decidable (
  ((u = 0 ∧ v = 4) ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ v = 6) ∨
    (u = 3 ∧ (v = 5 ∨ v = 6 ∨ v = 7))) ∨
  ((v = 0 ∧ u = 4) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨ (v = 2 ∧ u = 6) ∨
    (v = 3 ∧ (u = 5 ∨ u = 6 ∨ u = 7)))))

/-- Ambient $4 \times 4$ brick on `Fin 8` with four $1 \times 1$ $C$-blocks and green edges
$C_0 \to C_1 \to C_3 \leftarrow C_2$. -/
def swapChainBrick : Brick (Fin 8) := ⟨{4, 5, 6, 7}, {0, 1, 2, 3}, by decide, by decide, by decide⟩

/-- First $1 \times 1$ core block `{4} × {0}` in `swapChainBrick`. -/
def swapC0 : Brick (Fin 8) := ⟨{4}, {0}, by decide, by decide, by decide⟩

/-- Second $1 \times 1$ core block `{5} × {1}` in `swapChainBrick`. -/
def swapC1 : Brick (Fin 8) := ⟨{5}, {1}, by decide, by decide, by decide⟩

/-- Third $1 \times 1$ core block `{6} × {2}` in `swapChainBrick`. -/
def swapC2 : Brick (Fin 8) := ⟨{6}, {2}, by decide, by decide, by decide⟩

/-- Fourth $1 \times 1$ core block `{7} × {3}` in `swapChainBrick`. -/
def swapC3 : Brick (Fin 8) := ⟨{7}, {3}, by decide, by decide, by decide⟩

private lemma swapChain_alphaP_eq : alphaP swapChainGraph swapChainBrick = 4 := by
  have hhole : IsHole swapChainGraph swapChainBrick
      ⟨{5, 6, 7}, {0}, by decide, by decide, by decide⟩ := by
    rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide
  have hge : 4 ≤ alphaP swapChainGraph swapChainBrick :=
    (by rw [Brick.vcount_def]; decide :
      (⟨{5, 6, 7}, {0}, by decide, by decide, by decide⟩ : Brick (Fin 8)).vcount = 4) ▸
      hhole.vcount_le_alphaP
  let M : Finset (Fin 8 × Fin 8) := {(4, 0), (5, 1), (6, 2), (7, 3)}
  have hM : IsGridMatching swapChainGraph swapChainBrick M := ⟨by simp [M, swapChainBrick,
      swapChainGraph], by
    simp only [M, Finset.mem_insert, Finset.mem_singleton]
    rintro c₁ (rfl | rfl | rfl | rfl) c₂ (rfl | rfl | rfl | rfl) h <;> simp_all [doNotSee_iff]⟩
  have hno : NoIsolated swapChainGraph swapChainBrick := by rw [noIsolated_def]; decide
  have hsh := (exists_isGridMatching_card_small_iff_satisfiesHoleCondition hno).mp
    ⟨M, hM, by rw [Brick.small_def]; decide⟩
  have hle : alphaP swapChainGraph swapChainBrick ≤ 4 := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    have hv := hsh V₀ hV₀; rw [Brick.long_def] at hv; exact hv.trans (by decide)
  omega

/-- Excessive decomposition `(none, [swapC0, swapC1, swapC2, swapC3], none)` of
`swapChainBrick`. -/
def swapChainDecomp : ExcessiveDecomp swapChainGraph swapChainBrick where
  dBlock := none
  cBlocks := [swapC0, swapC1, swapC2, swapC3]
  eBlock := none
  dBlock_isSome_iff := by
    rw [Option.isSome_none, Bool.false_eq_true, isDeficient_iff, characteristic_def,
      Brick.long_def, swapChain_alphaP_eq]
    decide
  dBlock_spec _ h := by simp at h
  cBlocks_spec C hC := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> exact ⟨by rw [Brick.isBalanced_iff]; decide,
      (by rw [isCompleteBipartiteBrick_def]; decide : IsCompleteBipartiteBrick _ _).isExcessive⟩
  eBlock_isSome_iff := by
    rw [Option.isSome_none, Bool.false_eq_true, isDeficient_iff, characteristic_def,
      Brick.long_def, swapChain_alphaP_eq, Brick.isBalanced_iff]
    decide
  eBlock_spec _ h := by simp at h
  isBTF := (isBTF_iff_pairwise _ _ _).mpr ⟨⟨fun B hB ↦ by
      simp only [Option.toList_none, List.nil_append, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> rw [isSubBrick_iff] <;> decide,
    by decide, fun y ↦ by fin_cases y <;> decide, fun x ↦ by fin_cases x <;> decide⟩, by decide⟩

private def swapReachSet : Fin 4 → Prop
  | ⟨2, _⟩ => False
  | _ => True

private lemma greenEdge_swapReachSet {p q : CBlockPoset swapChainDecomp}
    (hge : GreenEdge swapChainDecomp p q) (hp : swapReachSet p.val) : swapReachSet q.val := by
  rw [greenEdge_iff] at hge
  rcases hge with ⟨hlt, y, hy, x, hx, hadj⟩
  cases p with
  | mk pv =>
    cases q with
    | mk qv =>
      fin_cases pv <;> fin_cases qv <;>
        simp_all [swapReachSet, swapChainDecomp, swapC0, swapC1, swapC2, swapC3, swapChainGraph]

/-- Concrete `Fin 8` counterexample to the literal Section 8 swapping remark
(`Remark 8.13`, `arXiv:2608.20051` lines 1796--1797): `swapChainBrick` is ambient, balanced,
connected, isolated-free, non-complete-bipartite, and liminal with `C`-blocks `[C₀, C₁, C₂, C₃]`
and green edges `C₀ → C₁ → C₃ ← C₂`; `C₀` and `C₂` are incomparable (`¬ (⟨0⟩ ≤ ⟨2⟩)` and
`¬ (⟨2⟩ ≤ ⟨0⟩)`), yet literally swapping `C₀` and `C₂` in place to `[C₂, C₁, C₀, C₃]` fails
`IsBTF`, as does swapping `C₁` and `C₀` (despite `¬ (⟨1⟩ ≤ ⟨0⟩)`), whereas moving `C₂` before
`C₀` via `[C₂, C₀, C₁, C₃]` does yield a valid BTF (`btf_swap_cBlocks_iff`). -/
theorem cBlock_swap_in_place_counterexample :
    IsAmbientGraph swapChainGraph swapChainBrick ∧
      swapChainBrick.IsBalanced ∧
      swapChainGraph.Connected ∧
      NoIsolated swapChainGraph swapChainBrick ∧
      ¬ IsCompleteBipartiteBrick swapChainGraph swapChainBrick ∧
      IsLiminal swapChainGraph swapChainBrick ∧
      ¬ ((⟨⟨0, by decide⟩⟩ : CBlockPoset swapChainDecomp) ≤ ⟨⟨2, by decide⟩⟩) ∧
      ¬ ((⟨⟨2, by decide⟩⟩ : CBlockPoset swapChainDecomp) ≤ ⟨⟨0, by decide⟩⟩) ∧
      ¬ IsBTF swapChainGraph swapChainBrick [swapC2, swapC1, swapC0, swapC3] ∧
      ¬ ((⟨⟨1, by decide⟩⟩ : CBlockPoset swapChainDecomp) ≤ ⟨⟨0, by decide⟩⟩) ∧
      ¬ IsBTF swapChainGraph swapChainBrick [swapC1, swapC0, swapC2, swapC3] ∧
      IsBTF swapChainGraph swapChainBrick [swapC2, swapC0, swapC1, swapC3] := by
  have hamb : IsAmbientGraph swapChainGraph swapChainBrick :=
    ⟨⟨Finset.disjoint_coe.mpr swapChainBrick.disjoint, fun u v hadj ↦ by revert u v hadj; decide⟩,
      Set.eq_univ_iff_forall.mpr fun v ↦ by
        rw [Finset.mem_coe, Brick.mem_verts]; fin_cases v <;> decide⟩
  have hconn : swapChainGraph.Connected := ⟨fun u v ↦ by
    have hto5 : ∀ w : Fin 8, swapChainGraph.Reachable w 5 := fun w ↦ by
      fin_cases w
      · exact (SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 0 4)).trans
          ((SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 4 1)).trans
            (SimpleGraph.Adj.reachable (by decide)))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 2 6)).trans
          ((SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 6 3)).trans
            (SimpleGraph.Adj.reachable (by decide)))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 4 1)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Reachable.refl 5
      · exact (SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 6 3)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact (SimpleGraph.Adj.reachable (by decide : swapChainGraph.Adj 7 3)).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact (hto5 u).trans (hto5 v).symm⟩
  have hn02 : ¬ ((⟨⟨0, by decide⟩⟩ : CBlockPoset swapChainDecomp) ≤ ⟨⟨2, by decide⟩⟩) := by
    intro hle
    have hreach : ∀ {p q : CBlockPoset swapChainDecomp},
        Relation.ReflTransGen (GreenEdge swapChainDecomp) p q →
          swapReachSet p.val → swapReachSet q.val := by
      intro p q hr
      induction hr with
      | refl => exact id
      | tail _ hge ih => exact fun hp ↦ greenEdge_swapReachSet hge (ih hp)
    exact hreach (CBlockPoset.le_def.mp hle) trivial
  have hn20 : ¬ ((⟨⟨2, by decide⟩⟩ : CBlockPoset swapChainDecomp) ≤ ⟨⟨0, by decide⟩⟩) := fun h ↦ by
    have := CBlockPoset.le_implies_val_le h; exact absurd this (by decide)
  have hn10 : ¬ ((⟨⟨1, by decide⟩⟩ : CBlockPoset swapChainDecomp) ≤ ⟨⟨0, by decide⟩⟩) := fun h ↦ by
    have := CBlockPoset.le_implies_val_le h; exact absurd this (by decide)
  have hnot_swap02 : ¬ IsBTF swapChainGraph swapChainBrick [swapC2, swapC1, swapC0, swapC3] := by
    intro hbtf
    have hpw := (isBTF_iff_pairwise _ _ _).mp hbtf |>.2
    exact (List.pairwise_iff_getElem.mp hpw 1 2 (by decide) (by decide) (by decide))
      1 (by decide) 4 (by decide) (by decide)
  have hnot_swap01 : ¬ IsBTF swapChainGraph swapChainBrick [swapC1, swapC0, swapC2, swapC3] := by
    intro hbtf
    have hpw := (isBTF_iff_pairwise _ _ _).mp hbtf |>.2
    exact (List.pairwise_iff_getElem.mp hpw 0 1 (by decide) (by decide) (by decide))
      1 (by decide) 4 (by decide) (by decide)
  have hbtf_valid : IsBTF swapChainGraph swapChainBrick [swapC2, swapC0, swapC1, swapC3] := by
    rw [isBTF_iff_pairwise]
    exact ⟨⟨fun B hB ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl <;> rw [isSubBrick_iff] <;> decide,
      by decide, fun y ↦ by fin_cases y <;> decide, fun x ↦ by fin_cases x <;> decide⟩, by decide⟩
  exact ⟨hamb, by rw [Brick.isBalanced_iff]; decide, hconn, by rw [noIsolated_def]; decide,
    by rw [isCompleteBipartiteBrick_def]; decide,
    by rw [isLiminal_iff, characteristic_def, Brick.long_def, swapChain_alphaP_eq]; decide,
    hn02, hn20, hnot_swap02, hn10, hnot_swap01, hbtf_valid⟩

end CBlockSwapCounterexample

end Papers.arxiv_2608_20051
