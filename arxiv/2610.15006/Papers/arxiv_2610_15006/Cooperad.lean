module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuexing Lu, "DisCo Algebra: Why
   Disintegration and Combination Are Not Inverses", arXiv:2610.15006v1,
   https://arxiv.org/abs/2610.15006v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15006.Disintegration

/-!
# Probability Cooperad, Symmetric Group Action, Counit, and Coassociativity

Formalizes Section 6 (Definition 6.1, counit, and coassociativity) of Xuexing Lu, *DisCo Algebra:
Why Disintegration and Combination Are Not Inverses* (`arXiv:2610.15006v1`, `Disco___1.tex`), under
standard Lean axioms:

* Symmetric group action `permAct` on `ProbCube n`, coordinate permutation on partitions
  `CoordPartition.permPartition`, block relabeling `CoordPartition.relabelBlocks`, cooperad
  cocomposition `CoordPartition.disintegrate`, and equivariance (`disintegrate_permAct`,
  `skeleton_relabelBlocks`).
* Counit analysis (`Disco___1.tex:318-319`): unconditional `indiscrete` left counit
  (`indiscrete_blockMeasure_map`), sharp right-counit repair under a.e. identity 1D marginal CDFs
  (`finest_skeleton_eq_of_cdf_ae_id`, `finest_skeleton_eq_of_marginal_eq_volume`), and explicit
  counterexample $\mu = \delta_0 \in \mathcal{P}_1$ (`exists_finest_skeleton_ne_self`).
* Coassociativity analysis (`Disco___1.tex:305-316`): unconditional leaf marginals and inner
  `Q`-skeleton, sharp outer-skeleton repair under size-1 conditions
  (`CoordPartition.outerSkeleton_refineAt_eq_of_size_one`), and explicit counterexamples when a
  sub-block or unsplit block has size `≥ 2` (`exists_outerSkeleton_refineAt_ne_subblock`,
  `exists_outerSkeleton_refineAt_ne_otherBlock`).

## Source correspondence

* Definition 6.1 (`Disco___1.tex:285-303`): `permAct`, `permAct_one`,
  `permAct_mul`, `CoordPartition.permPartition`, `CoordPartition.relabelBlocks`,
  `CoordPartition.disintegrate`, `CoordPartition.disintegrate_permAct`,
  `CoordPartition.skeleton_relabelBlocks`.
* Section 6 counit (`Disco___1.tex:318-319`, formalized repair and counterexample):
  `indiscrete_blockMeasure_map`, `finest_skeleton_eq_of_cdf_ae_id`,
  `finest_skeleton_eq_of_marginal_eq_volume`, `exists_finest_skeleton_ne_self`.
* Section 6 coassociativity (`Disco___1.tex:305-316`, formalized repair and counterexamples):
  `CoordPartition.refineAt_blockMeasure_left`, `CoordPartition.refineAt_blockMeasure_mid`,
  `CoordPartition.refineAt_blockMeasure_right`, `CoordPartition.outerPartition`,
  `CoordPartition.outerSkeleton_inner_blockMeasure`,
  `CoordPartition.outerSkeleton_refineAt_eq_of_ae`,
  `CoordPartition.outerSkeleton_refineAt_eq_of_size_one`,
  `CoordPartition.exists_outerSkeleton_refineAt_ne_subblock`,
  `CoordPartition.exists_outerSkeleton_refineAt_ne_otherBlock`.

## Formalization notes

* Section 6 (`Disco___1.tex:318-319`) states that $\varepsilon_n(\mu) = \mu$ on the finest
  partition satisfies the cooperad counit law unconditionally. The `indiscrete` left counit holds
  unconditionally, whereas the `finest` right counit `(finest n).skeleton μ = μ` holds when the
  1D marginal CDFs satisfy $F_i(x) = x$ $\mu_i$-a.e. (e.g., uniform 1D marginals) and fails for
  $\mu = \delta_0 \in \mathcal{P}_1$; see `finest_skeleton_eq_of_cdf_ae_id` and
  `exists_finest_skeleton_ne_self`.
* Section 6 (`Disco___1.tex:305-316`) asserts unconditional coassociativity for refinements. Leaf
  marginals and the inner `Q`-skeleton agree unconditionally, and outer-skeleton coassociativity
  holds when all sub-blocks of `Q` and all other blocks `j ≠ r` of `P` have cardinality `1` (or
  under explicit CDF aggregation hypotheses), but fails when a sub-block or non-split block has
  cardinality `≥ 2`; see `CoordPartition.outerSkeleton_refineAt_eq_of_size_one`,
  `CoordPartition.exists_outerSkeleton_refineAt_ne_subblock`, and
  `CoordPartition.exists_outerSkeleton_refineAt_ne_otherBlock`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15006

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval ENNReal NNReal BigOperators ProbabilityTheory

private theorem measurable_pi_reindex {α : Type*} [MeasurableSpace α] {m₁ m₂ : ℕ}
    (f : Fin m₁ → Fin m₂) : Measurable (fun (v : Fin m₂ → α) r ↦ v (f r)) :=
  measurable_pi_iff.2 fun r ↦ measurable_pi_apply (f r)

/-! ### Section 6: Symmetric group action and cooperad cocomposition (Definition 6.1) -/

section SymmetricGroupAction

/-- Left symmetric group action `permAct g μ = (g⁻¹)_* μ` on `ProbCube n` (Definition 6.1). -/
@[nolint defsWithUnderscore]
def permAct {n : ℕ} (g : Equiv.Perm (Fin n)) (μ : ProbCube n) : ProbCube n :=
  μ.map (fun u i ↦ u (g⁻¹ i))

/-- Unfolding `permAct`. -/
theorem permAct_def {n : ℕ} (g : Equiv.Perm (Fin n)) (μ : ProbCube n) :
    permAct g μ = μ.map (fun u i ↦ u (g⁻¹ i)) := by
  rfl

@[simp]
theorem toMeasure_permAct {n : ℕ} (g : Equiv.Perm (Fin n)) (μ : ProbCube n) :
    (permAct g μ : Measure (Fin n → I)) =
      (μ : Measure (Fin n → I)).map (fun u i ↦ u (g⁻¹ i)) := by
  rw [permAct_def, ProbabilityMeasure.toMeasure_map]

/-- Identity permutation acts trivially under `permAct`. -/
@[simp]
theorem permAct_one {n : ℕ} (μ : ProbCube n) : permAct (1 : Equiv.Perm (Fin n)) μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective; simp

/-- Compatibility of `permAct` with group multiplication in `Equiv.Perm (Fin n)`. -/
theorem permAct_mul {n : ℕ} (g₁ g₂ : Equiv.Perm (Fin n)) (μ : ProbCube n) :
    permAct (g₁ * g₂) μ = permAct g₁ (permAct g₂ μ) := by
  rw [permAct_def, permAct_def, permAct_def,
    probCube_map_comp μ (measurable_pi_reindex _) (measurable_pi_reindex _)]
  rfl

/-- `cdfSummary` is equivariant under `permAct`. -/
theorem cdfSummary_permAct {m : ℕ} (τ : Equiv.Perm (Fin m)) (ν : ProbCube m) (u : Fin m → I) :
    cdfSummary (permAct τ ν) (fun r ↦ u (τ⁻¹ r)) = cdfSummary ν u := by
  rw [permAct_def]; exact cdfSummary_map_equiv τ.symm ν u

end SymmetricGroupAction

namespace CoordPartition

section PermPartition

/-- Action of a coordinate permutation `g : Equiv.Perm (Fin n)` on a partition `P`. -/
@[nolint defsWithUnderscore]
def permPartition {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k) :
    CoordPartition n k where
  blocks j := (P.blocks j).map g.toEmbedding
  nonempty j := (P.nonempty j).map
  pairwiseDisjoint _ _ h := (Finset.disjoint_map g.toEmbedding).2 (P.disjoint_blocks h)
  cover := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, iff_true]
    obtain ⟨j, hj⟩ := P.exists_mem_blocks (g⁻¹ i)
    exact ⟨j, g⁻¹ i, hj, by simp⟩

@[simp]
theorem permPartition_blocks {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k)
    (j : Fin k) :
    (P.permPartition g).blocks j = (P.blocks j).map g.toEmbedding := by rfl

@[simp]
theorem permPartition_blockSize {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k)
    (j : Fin k) :
    (P.permPartition g).blockSize j = P.blockSize j := by
  rw [blockSize_def, blockSize_def, permPartition_blocks, Finset.card_map]

/-- Canonical equivalence between the coordinate indices of block `j` in `P` and
`P.permPartition g`. -/
@[nolint defsWithUnderscore]
def permBlockEquiv {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k) (j : Fin k) :
    Fin (P.blockSize j) ≃ Fin ((P.permPartition g).blockSize j) :=
  P.blockMapEquiv j (P.permPartition g) j g g.injective
    (fun i hi ↦ by rw [P.permPartition_blocks g j, Finset.mem_map]; exact ⟨i, hi, rfl⟩)
    (P.permPartition_blockSize g j).symm

/-- Action of `P.permBlockEquiv g j` on coordinate enumeration. -/
theorem permPartition_coordAt {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k)
    (j : Fin k) (r : Fin (P.blockSize j)) :
    (P.permPartition g).coordAt j (P.permBlockEquiv g j r) = g (P.coordAt j r) :=
  P.coordAt_blockMapEquiv j (P.permPartition g) j g _ _ _ r

/-- Induced permutation on `Fin (P.blockSize j)` coming from `g : Equiv.Perm (Fin n)`. -/
@[nolint defsWithUnderscore]
def permBlockPerm {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k) (j : Fin k) :
    Equiv.Perm (Fin (P.blockSize j)) :=
  (P.permBlockEquiv g j).trans (Fin.castOrderIso (P.permPartition_blockSize g j)).toEquiv

/-- Block projection under `P.permPartition g` evaluated at a permuted vector. -/
theorem permPartition_blockProj_symm {n k : ℕ} (g : Equiv.Perm (Fin n)) (P : CoordPartition n k)
    (j : Fin k) (u : Fin n → I) (s : Fin ((P.permPartition g).blockSize j)) :
    (P.permPartition g).blockProj j (fun i ↦ u (g⁻¹ i)) s =
      P.blockProj j u ((P.permBlockEquiv g j).symm s) := by
  simp only [blockProj_apply]
  have hs : s = P.permBlockEquiv g j ((P.permBlockEquiv g j).symm s) :=
    ((P.permBlockEquiv g j).apply_symm_apply s).symm
  conv_lhs => rw [hs, P.permPartition_coordAt]
  simp

/-- Relabel the block order of `P : CoordPartition n k` by a permutation `ρ : Equiv.Perm (Fin k)`.
-/
@[nolint defsWithUnderscore]
def relabelBlocks {n k : ℕ} (ρ : Equiv.Perm (Fin k)) (P : CoordPartition n k) :
    CoordPartition n k where
  blocks j := P.blocks (ρ⁻¹ j)
  nonempty j := P.nonempty (ρ⁻¹ j)
  pairwiseDisjoint _ _ h := P.disjoint_blocks (fun h' ↦ h (ρ.symm.injective h'))
  cover := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, hj⟩ := P.exists_mem_blocks i; exact ⟨ρ j, by simpa using hj⟩

@[simp]
theorem relabelBlocks_blocks {n k : ℕ} (ρ : Equiv.Perm (Fin k)) (P : CoordPartition n k)
    (j : Fin k) :
    (P.relabelBlocks ρ).blocks j = P.blocks (ρ⁻¹ j) := by rfl

@[simp]
theorem relabelBlocks_blockSize {n k : ℕ} (ρ : Equiv.Perm (Fin k)) (P : CoordPartition n k)
    (j : Fin k) :
    (P.relabelBlocks ρ).blockSize j = P.blockSize (ρ⁻¹ j) := by
  rw [blockSize_def, blockSize_def, relabelBlocks_blocks]

/-- Canonical coordinate equivalence for `P.relabelBlocks ρ` at block `j`. -/
@[nolint defsWithUnderscore]
def relabelBlockEquiv {n k : ℕ} (ρ : Equiv.Perm (Fin k)) (P : CoordPartition n k) (j : Fin k) :
    Fin (P.blockSize (ρ⁻¹ j)) ≃ Fin ((P.relabelBlocks ρ).blockSize j) :=
  P.blockMapEquiv (ρ⁻¹ j) (P.relabelBlocks ρ) j id Function.injective_id
    (fun _ h ↦ h) (P.relabelBlocks_blockSize ρ j).symm

/-- Action of `P.relabelBlockEquiv ρ j` on coordinate enumeration. -/
theorem relabelBlocks_coordAt {n k : ℕ} (ρ : Equiv.Perm (Fin k)) (P : CoordPartition n k)
    (j : Fin k) (r : Fin (P.blockSize (ρ⁻¹ j))) :
    (P.relabelBlocks ρ).coordAt j (P.relabelBlockEquiv ρ j r) = P.coordAt (ρ⁻¹ j) r :=
  P.coordAt_blockMapEquiv (ρ⁻¹ j) (P.relabelBlocks ρ) j id _ _ _ r

/-- Block projection under `P.relabelBlocks ρ`. -/
theorem relabelBlocks_blockProj_symm {n k : ℕ} (ρ : Equiv.Perm (Fin k)) (P : CoordPartition n k)
    (j : Fin k) (u : Fin n → I) (s : Fin ((P.relabelBlocks ρ).blockSize j)) :
    (P.relabelBlocks ρ).blockProj j u s =
      P.blockProj (ρ⁻¹ j) u ((P.relabelBlockEquiv ρ j).symm s) := by
  simp only [blockProj_apply]
  have hs : s = P.relabelBlockEquiv ρ j ((P.relabelBlockEquiv ρ j).symm s) :=
    ((P.relabelBlockEquiv ρ j).apply_symm_apply s).symm
  conv_lhs => rw [hs, P.relabelBlocks_coordAt]

end PermPartition

section CooperadCocomposition

variable {n k : ℕ} (P : CoordPartition n k)

/-- The cooperad cocomposition map
$\Delta_{\mathcal{I}}(\mu) = (\mu_1, \dots, \mu_k; \Phi_k)$ (Definition 6.1). -/
@[nolint defsWithUnderscore]
def disintegrate (μ : ProbCube n) : (∀ j : Fin k, ProbCube (P.blockSize j)) × ProbCube k :=
  (P.blockMeasure μ, P.skeleton μ)

/-- Unfolding `disintegrate`. -/
theorem disintegrate_def (μ : ProbCube n) :
    P.disintegrate μ = (P.blockMeasure μ, P.skeleton μ) := by
  rfl

@[simp]
theorem disintegrate_fst (μ : ProbCube n) : (P.disintegrate μ).1 = P.blockMeasure μ := by
  rfl

@[simp]
theorem disintegrate_snd (μ : ProbCube n) : (P.disintegrate μ).2 = P.skeleton μ := by
  rfl

/-- Block marginals under `permPartition g` and `permAct g` match `permAct` of the original
block marginals (Definition 6.1 equivariance, block component). -/
theorem blockMeasure_permPartition_permAct (g : Equiv.Perm (Fin n)) (μ : ProbCube n)
    (j : Fin k) :
    ((P.permPartition g).blockMeasure (permAct g μ) j).map
        (fun w r ↦ w (Fin.cast (P.permPartition_blockSize g j).symm r)) =
      permAct (P.permBlockPerm g j) (P.blockMeasure μ j) := by
  rw [(P.permPartition g).blockMeasure_map_reindex j (permAct g μ) _,
    permAct_def, permAct_def, blockMeasure_def,
    probCube_map_comp μ (measurable_pi_reindex _) (measurable_pi_reindex _),
    probCube_map_comp μ (P.measurable_blockProj j) (measurable_pi_reindex _)]
  congr 1; funext u r; simp only [Function.comp_apply, blockProj_apply]
  have hcast : Fin.cast (P.permPartition_blockSize g j).symm r =
      P.permBlockEquiv g j ((P.permBlockPerm g j)⁻¹ r) := by
    change (Fin.castOrderIso (P.permPartition_blockSize g j)).symm r =
      P.permBlockEquiv g j ((P.permBlockPerm g j).symm r)
    simp [permBlockPerm]
  rw [hcast, P.permPartition_coordAt]; simp

/-- The skeleton of `permAct g μ` under `P.permPartition g` equals `P.skeleton μ`
(Definition 6.1 equivariance, skeleton component). -/
theorem skeleton_permPartition_permAct (g : Equiv.Perm (Fin n)) (μ : ProbCube n) :
    (P.permPartition g).skeleton (permAct g μ) = P.skeleton μ := by
  have hmap : ∀ j : Fin k, (P.permPartition g).blockMeasure (permAct g μ) j =
      (P.blockMeasure μ j).map (fun w r ↦ w ((P.permBlockEquiv g j).symm r)) := fun j ↦ by
    rw [blockMeasure_def, blockMeasure_def, permAct_def,
      probCube_map_comp μ (measurable_pi_reindex _) ((P.permPartition g).measurable_blockProj j),
      probCube_map_comp μ (P.measurable_blockProj j) (measurable_pi_reindex _)]
    congr 1; funext v s; exact P.permPartition_blockProj_symm g j v s
  have hproj : ∀ (u : Fin n → I) (j : Fin k),
      (P.permPartition g).blockProj j (fun i ↦ u (g⁻¹ i)) =
        (fun r ↦ P.blockProj j u ((P.permBlockEquiv g j).symm r)) := fun u j ↦ by
    funext s; exact P.permPartition_blockProj_symm g j u s
  rw [skeleton_def, permAct_def, skeleton_def,
    probCube_map_comp μ (measurable_pi_reindex _) ((P.permPartition g).measurable_jointSummary _)]
  congr 1; funext u j; simp only [Function.comp_apply, jointSummary_apply]
  rw [← permAct_def, hmap j, hproj u j]
  exact cdfSummary_map_equiv (P.permBlockEquiv g j).symm (P.blockMeasure μ j) (P.blockProj j u)

/-- Full equivariance of `disintegrate` under `permAct g` (Definition 6.1). -/
theorem disintegrate_permAct (g : Equiv.Perm (Fin n)) (μ : ProbCube n) :
    (∀ j : Fin k,
      (((P.permPartition g).disintegrate (permAct g μ)).1 j).map
          (fun w r ↦ w (Fin.cast (P.permPartition_blockSize g j).symm r)) =
        permAct (P.permBlockPerm g j) (P.blockMeasure μ j)) ∧
    ((P.permPartition g).disintegrate (permAct g μ)).2 = P.skeleton μ :=
  ⟨fun j ↦ P.blockMeasure_permPartition_permAct g μ j, P.skeleton_permPartition_permAct g μ⟩

/-- Relabeling the blocks of `P` by `ρ : Equiv.Perm (Fin k)` acts on `P.skeleton μ` by
`permAct ρ` (Definition 6.1 block-order equivariance). -/
theorem skeleton_relabelBlocks (ρ : Equiv.Perm (Fin k)) (μ : ProbCube n) :
    (P.relabelBlocks ρ).skeleton μ = permAct ρ (P.skeleton μ) := by
  have hmap : ∀ j : Fin k, (P.relabelBlocks ρ).blockMeasure μ j =
      (P.blockMeasure μ (ρ⁻¹ j)).map (fun w r ↦ w ((P.relabelBlockEquiv ρ j).symm r)) :=
    fun j ↦ by
      rw [blockMeasure_def, blockMeasure_def,
        probCube_map_comp μ (P.measurable_blockProj (ρ⁻¹ j)) (measurable_pi_reindex _)]
      congr 1; funext v s; exact P.relabelBlocks_blockProj_symm ρ j v s
  have hproj : ∀ (u : Fin n → I) (j : Fin k), (P.relabelBlocks ρ).blockProj j u =
      fun r ↦ P.blockProj (ρ⁻¹ j) u ((P.relabelBlockEquiv ρ j).symm r) := fun u j ↦ by
    funext s; exact P.relabelBlocks_blockProj_symm ρ j u s
  rw [skeleton_def, permAct_def, skeleton_def,
    probCube_map_comp μ (P.measurable_jointSummary μ) (measurable_pi_reindex _)]
  congr 1; funext u j; simp only [Function.comp_apply, jointSummary_apply]
  rw [hmap j, hproj u j]
  exact cdfSummary_map_equiv (P.relabelBlockEquiv ρ j).symm _ _

end CooperadCocomposition

end CoordPartition

/-! ### Section 6 counit: left counit, sharp right-counit repair, and counterexample -/

section Counit

/-- Canonical coordinate equivalence `Fin n ≃ Fin ((CoordPartition.indiscrete hn).blockSize 0)`.
-/
@[nolint defsWithUnderscore]
def indiscreteCoordEquiv {n : ℕ} (hn : 0 < n) :
    Fin n ≃ Fin ((CoordPartition.indiscrete hn).blockSize 0) :=
  let g : Fin n → Fin ((CoordPartition.indiscrete hn).blockSize 0) := fun i ↦
    ((CoordPartition.indiscrete hn).blockCoordEquiv 0).symm ⟨i, by simp⟩
  Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun _ _ h ↦ congrArg Subtype.val
      (((CoordPartition.indiscrete hn).blockCoordEquiv 0).symm.injective h), by simp⟩)

/-- `indiscreteCoordEquiv hn` is the inverse of `(CoordPartition.indiscrete hn).coordAt 0`. -/
theorem indiscrete_coordAt_coordEquiv {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (CoordPartition.indiscrete hn).coordAt 0 (indiscreteCoordEquiv hn i) = i := by
  simp [indiscreteCoordEquiv]

/-- **Left counit law (`indiscrete`)**: the single block marginal of
`(CoordPartition.indiscrete hn).disintegrate μ` recovers `μ` via `indiscreteCoordEquiv hn`. -/
theorem indiscrete_blockMeasure_map {n : ℕ} (hn : 0 < n) (μ : ProbCube n) :
    ((CoordPartition.indiscrete hn).blockMeasure μ 0).map
      (fun w i ↦ w (indiscreteCoordEquiv hn i)) = μ := by
  rw [(CoordPartition.indiscrete hn).blockMeasure_map_reindex 0 μ (indiscreteCoordEquiv hn)]
  have hid : (fun (u : Fin n → I) i ↦
      u ((CoordPartition.indiscrete hn).coordAt 0 (indiscreteCoordEquiv hn i))) = id := by
    funext u i; simp [indiscrete_coordAt_coordEquiv]
  rw [hid]
  exact ProbabilityMeasure.toMeasure_injective (by simp)

private theorem indiscrete_jointSummary_eq {m : ℕ} (hm : 0 < m) (ν : ProbCube m)
    (w : Fin m → I) :
    (CoordPartition.indiscrete hm).jointSummary ν w 0 = cdfSummary ν w := by
  rw [CoordPartition.jointSummary_apply]
  have hp : (fun i ↦ (CoordPartition.indiscrete hm).blockProj 0 w (indiscreteCoordEquiv hm i)) =
      w := by
    funext i; simp [CoordPartition.blockProj_apply, indiscrete_coordAt_coordEquiv]
  have hret := (cdfSummary_map_equiv (indiscreteCoordEquiv hm)
    ((CoordPartition.indiscrete hm).blockMeasure ν 0)
    ((CoordPartition.indiscrete hm).blockProj 0 w)).symm
  rwa [indiscrete_blockMeasure_map hm ν, hp] at hret

/-- **Sharp right-counit repair (`finest`)**: when each 1D marginal CDF satisfies
`cdfSummary ((finest n).blockMeasure μ i) (fun _ ↦ x) = x` a.e. with respect to the `i`-th 1D
marginal of `μ`, `(CoordPartition.finest n).skeleton μ = μ`. -/
theorem finest_skeleton_eq_of_cdf_ae_id {n : ℕ} (μ : ProbCube n)
    (h : ∀ i : Fin n, ∀ᵐ x ∂((μ : Measure (Fin n → I)).map (Function.eval i)),
      cdfSummary ((CoordPartition.finest n).blockMeasure μ i) (fun _ ↦ x) = x) :
    (CoordPartition.finest n).skeleton μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [CoordPartition.toMeasure_skeleton]
  have h_ae : (CoordPartition.finest n).jointSummary μ =ᵐ[(μ : Measure (Fin n → I))] id := by
    have hi : ∀ i : Fin n, ∀ᵐ u ∂(μ : Measure (Fin n → I)),
        cdfSummary ((CoordPartition.finest n).blockMeasure μ i) (fun _ ↦ u i) = u i :=
      fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable (h i)
    filter_upwards [ae_all_iff.2 hi] with u hu
    funext i
    simpa [CoordPartition.jointSummary_apply, CoordPartition.finest_blockProj] using hu i
  rw [Measure.map_congr h_ae, Measure.map_id]

/-- Uniform-1D-marginal specialization of `finest_skeleton_eq_of_cdf_ae_id`. -/
theorem finest_skeleton_eq_of_marginal_eq_volume {n : ℕ} (μ : ProbCube n)
    (hunif : ∀ i : Fin n, (μ : Measure (Fin n → I)).map (Function.eval i) = volume) :
    (CoordPartition.finest n).skeleton μ = μ := by
  refine finest_skeleton_eq_of_cdf_ae_id μ fun i ↦ Filter.Eventually.of_forall fun x ↦ ?_
  ext1
  rw [coe_cdfSummary, CoordPartition.toMeasure_blockMeasure,
    Measure.map_apply ((CoordPartition.finest n).measurable_blockProj i) measurableSet_Iic]
  have hpre : (CoordPartition.finest n).blockProj i ⁻¹' Set.Iic (fun _ ↦ x) =
      Function.eval i ⁻¹' Set.Iic x := by
    ext u; simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def, CoordPartition.finest_blockProj]
    exact ⟨fun h ↦ h ⟨0, (CoordPartition.finest n).blockSize_pos i⟩, fun h _ ↦ h⟩
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic, hunif i,
    unitInterval.volume_Iic, ENNReal.toReal_ofReal x.2.1]

/-- **Counterexample to unqualified right counit**: for `μ = δ_0 ∈ ProbCube 1`,
`(CoordPartition.finest 1).skeleton μ = δ_1 ≠ μ`. -/
theorem exists_finest_skeleton_ne_self :
    ∃ μ : ProbCube 1, (CoordPartition.finest 1).skeleton μ ≠ μ := by
  let μ : ProbCube 1 := ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨μ, ?_⟩
  have hj0 : (CoordPartition.finest 1).jointSummary μ 0 = 1 := by
    funext i; ext1
    simp only [CoordPartition.jointSummary_apply, CoordPartition.finest_blockProj,
      Pi.one_apply, show ((1 : I) : ℝ) = 1 from rfl,
      coe_cdfSummary, CoordPartition.toMeasure_blockMeasure]
    rw [Measure.map_apply ((CoordPartition.finest 1).measurable_blockProj i) measurableSet_Iic]
    change (Measure.dirac (0 : Fin 1 → I) _).toReal = 1
    rw [Measure.dirac_apply' _ (((CoordPartition.finest 1).measurable_blockProj i)
      measurableSet_Iic), Set.indicator_of_mem (by simp [Set.Iic, Pi.le_def])]
    simp
  have hskel : ((CoordPartition.finest 1).skeleton μ : Measure (Fin 1 → I)) = Measure.dirac 1 := by
    rw [CoordPartition.toMeasure_skeleton]
    change (Measure.dirac (0 : Fin 1 → I)).map ((CoordPartition.finest 1).jointSummary μ) = _
    rw [Measure.map_dirac' ((CoordPartition.finest 1).measurable_jointSummary μ), hj0]
  intro heq
  have h1 := congrArg (fun m : ProbCube 1 ↦ (m : Measure (Fin 1 → I)) {1}) heq
  rw [hskel] at h1
  change Measure.dirac (1 : Fin 1 → I) {1} = Measure.dirac (0 : Fin 1 → I) {1} at h1
  have h01 : (0 : Fin 1 → I) ≠ 1 := fun h ↦ by
    have hv := congrArg (fun f : Fin 1 → I ↦ (f 0 : ℝ)) h; norm_num at hv
  rw [Measure.dirac_apply' _ (measurableSet_singleton (1 : Fin 1 → I)),
    Measure.dirac_apply' _ (measurableSet_singleton (1 : Fin 1 → I))] at h1
  simp [h01] at h1

end Counit

/-! ### Section 6 coassociativity: unconditional components, sharp repair, and counterexamples -/

namespace CoordPartition

section Coassociativity

/-- Leaf marginals at left indices `j < r` of `P.refineAt r Q` recover `P.blockMeasure μ j`
unconditionally (Definition 6.1). -/
theorem refineAt_blockMeasure_left {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) (j : Fin k) (hj : j < r) :
    ((P.refineAt r Q).blockMeasure μ (refineLeft r kr j hj)).map
      (fun w t ↦ w (P.refineLeftBlockEquiv r Q j hj t)) = P.blockMeasure μ j := by
  rw [(P.refineAt r Q).blockMeasure_map_reindex (refineLeft r kr j hj) μ _, blockMeasure_def]
  congr 1; funext u t; simp [blockProj_apply, P.refineAt_coordAt_left]

/-- Leaf marginals at middle indices `s : Fin kr` of `P.refineAt r Q` recover
`Q.blockMeasure (P.blockMeasure μ r) s` unconditionally (Definition 6.1). -/
theorem refineAt_blockMeasure_mid {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) (s : Fin kr) :
    ((P.refineAt r Q).blockMeasure μ (refineMid r kr s)).map
      (fun w t ↦ w (P.refineMidBlockEquiv r Q s t)) = Q.blockMeasure (P.blockMeasure μ r) s := by
  rw [(P.refineAt r Q).blockMeasure_map_reindex (refineMid r kr s) μ _,
    blockMeasure_def, blockMeasure_def,
    probCube_map_comp μ (P.measurable_blockProj r) (Q.measurable_blockProj s)]
  congr 1; funext u t; simp [blockProj_apply, P.refineAt_coordAt_mid]

/-- Leaf marginals at right indices `r < j` of `P.refineAt r Q` recover `P.blockMeasure μ j`
unconditionally (Definition 6.1). -/
theorem refineAt_blockMeasure_right {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) (j : Fin k) (hj : r < j) :
    ((P.refineAt r Q).blockMeasure μ (refineRight r kr j hj)).map
      (fun w t ↦ w (P.refineRightBlockEquiv r Q j hj t)) = P.blockMeasure μ j := by
  rw [(P.refineAt r Q).blockMeasure_map_reindex (refineRight r kr j hj) μ _, blockMeasure_def]
  congr 1; funext u t; simp [blockProj_apply, P.refineAt_coordAt_right]

private def outerBlocks {k : ℕ} (r : Fin k) (kr : ℕ) (j : Fin k) : Finset (Fin (k - 1 + kr)) :=
  if hlt : j < r then {refineLeft r kr j hlt}
  else if heq : j = r then Finset.univ.image (refineMid r kr)
  else {refineRight r kr j (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq))}

private theorem mem_outerBlocks_cases {k kr : ℕ} {r j : Fin k} {i : Fin (k - 1 + kr)}
    (hi : i ∈ outerBlocks r kr j) :
    (∃ hlt : j < r, i = refineLeft r kr j hlt) ∨
    (j = r ∧ ∃ s : Fin kr, i = refineMid r kr s) ∨
    (∃ hgt : r < j, i = refineRight r kr j hgt) := by
  simp only [outerBlocks] at hi
  split_ifs at hi
  · rw [Finset.mem_singleton] at hi; exact Or.inl ⟨‹_›, hi⟩
  · rcases Finset.mem_image.1 hi with ⟨s, -, rfl⟩; exact Or.inr (Or.inl ⟨‹_›, s, rfl⟩)
  · rw [Finset.mem_singleton] at hi
    exact Or.inr (Or.inr ⟨lt_of_le_of_ne (not_lt.1 ‹¬ j < r›) (Ne.symm ‹j ≠ r›), hi⟩)

/-- Coarse-graining partition on the refined skeleton space `Fin (k - 1 + kr)` keeping `j ≠ r` as
singletons and grouping the `kr` sub-block coordinates `refineMid r kr s` into block `r`. -/
@[nolint defsWithUnderscore]
def outerPartition {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) :
    CoordPartition (k - 1 + kr) k where
  blocks := outerBlocks r kr
  nonempty j := by
    simp only [outerBlocks]; split_ifs
    · exact Finset.singleton_nonempty _
    · exact ⟨refineMid r kr ⟨0, hkr⟩, Finset.mem_image.2 ⟨⟨0, hkr⟩, Finset.mem_univ _, rfl⟩⟩
    · exact Finset.singleton_nonempty _
  pairwiseDisjoint j₁ j₂ hne := by
    dsimp only; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rcases mem_outerBlocks_cases hi₁ with ⟨h1, rfl⟩ | ⟨rfl, s₁, rfl⟩ | ⟨h1, rfl⟩ <;>
      rcases mem_outerBlocks_cases hi₂ with ⟨h2, h⟩ | ⟨hj2, s₂, h⟩ | ⟨h2, h⟩ <;>
      first
      | exact hne hj2.symm
      | exact hne (Fin.ext (by
          have := congrArg Fin.val h
          simp only [refineLeft_val, refineRight_val] at this; omega))
      | (have := congrArg Fin.val h
         simp only [refineLeft_val, refineMid_val, refineRight_val] at this; omega)
  cover := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, outerBlocks]
    by_cases h1 : i.1 < r.1
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp only [show (⟨i.1, by omega⟩ : Fin k) < r from h1, dite_true, Finset.mem_singleton]
      exact Fin.ext (by simp)
    · by_cases h2 : i.1 < r.1 + kr
      · refine ⟨r, ?_⟩
        simp only [lt_irrefl, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨i.1 - r.1, by omega⟩, Fin.ext (by simp [refineMid_val]; omega)⟩
      · let j : Fin k := ⟨i.1 + 1 - kr, by omega⟩
        have hnr : ¬ (j < r) := by change ¬ (i.1 + 1 - kr < r.1); omega
        have hner : j ≠ r := fun heq ↦ by
          have := congrArg Fin.val heq; change i.1 + 1 - kr = r.1 at this; omega
        refine ⟨j, ?_⟩
        simp only [hnr, dite_false, hner, Finset.mem_singleton]
        exact Fin.ext (by simp [refineRight_val, j]; omega)

@[simp]
theorem outerPartition_blocks_lt {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) (j : Fin k)
    (hj : j < r) :
    (outerPartition r kr hkr).blocks j = {refineLeft r kr j hj} := by
  change outerBlocks r kr j = _; simp [outerBlocks, hj]

@[simp]
theorem outerPartition_blocks_self {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) :
    (outerPartition r kr hkr).blocks r = Finset.univ.image (refineMid r kr) := by
  change outerBlocks r kr r = _; simp [outerBlocks]

@[simp]
theorem outerPartition_blocks_gt {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) (j : Fin k)
    (hj : r < j) :
    (outerPartition r kr hkr).blocks j = {refineRight r kr j hj} := by
  change outerBlocks r kr j = _
  have hn1 : ¬ (j < r) := not_lt.2 hj.le
  have hn2 : j ≠ r := hj.ne'
  simp [outerBlocks, hn1, hn2]

@[simp]
theorem outerPartition_blockSize_ne {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) (j : Fin k)
    (hj : j ≠ r) :
    (outerPartition r kr hkr).blockSize j = 1 := by
  rcases lt_or_gt_of_ne hj with h | h <;> simp [blockSize_def, h]

@[simp]
theorem outerPartition_blockSize_self {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) :
    (outerPartition r kr hkr).blockSize r = kr := by
  have hinj : Function.Injective (refineMid r kr) := fun s₁ s₂ h ↦ by
    have := congrArg Fin.val h; simp only [refineMid_val] at this; exact Fin.ext (by omega)
  rw [blockSize_def, outerPartition_blocks_self, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

/-- Canonical equivalence between `Fin kr` and the `r`-th block coordinates of
`outerPartition r kr hkr`. -/
@[nolint defsWithUnderscore]
def outerMidBlockEquiv {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) :
    Fin kr ≃ Fin ((outerPartition r kr hkr).blockSize r) :=
  let g : Fin kr → Fin ((outerPartition r kr hkr).blockSize r) := fun s ↦
    ((outerPartition r kr hkr).blockCoordEquiv r).symm
      ⟨refineMid r kr s, by
        rw [outerPartition_blocks_self]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun s₁ s₂ h ↦ Fin.ext (by
      have h1 := congrArg Subtype.val
        (((outerPartition r kr hkr).blockCoordEquiv r).symm.injective h)
      have h2 := congrArg Fin.val h1; simp only [refineMid_val] at h2; omega),
     by simp⟩)

/-- Action of `outerMidBlockEquiv` on coordinate enumeration. -/
theorem outerPartition_coordAt_self {k : ℕ} (r : Fin k) (kr : ℕ) (hkr : 0 < kr) (s : Fin kr) :
    (outerPartition r kr hkr).coordAt r (outerMidBlockEquiv r kr hkr s) = refineMid r kr s := by
  simp [outerMidBlockEquiv]

/-- Block-`r` projection of `(P.refineAt r Q).jointSummary μ u` equals
`Q.jointSummary (P.blockMeasure μ r) (P.blockProj r u)`. -/
theorem outerPartition_blockProj_refineAt_jointSummary {n k kr : ℕ} (P : CoordPartition n k)
    (r : Fin k) (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) (u : Fin n → I) :
    (fun s ↦ (outerPartition r kr (P.refine_kr_pos r Q)).blockProj r
      ((P.refineAt r Q).jointSummary μ u)
      (outerMidBlockEquiv r kr (P.refine_kr_pos r Q) s)) =
      Q.jointSummary (P.blockMeasure μ r) (P.blockProj r u) := by
  funext s
  simp only [blockProj_apply, outerPartition_coordAt_self, jointSummary_apply]
  rw [← P.refineAt_blockMeasure_mid r Q μ s, ← P.refineAt_blockProj_mid r Q s u]
  exact (cdfSummary_map_equiv (P.refineMidBlockEquiv r Q s)
    ((P.refineAt r Q).blockMeasure μ (refineMid r kr s)) _).symm

/-- **Unconditional inner-skeleton coassociativity**: the `r`-th block marginal of the refined
skeleton `(P.refineAt r Q).skeleton μ` coincides with `Q.skeleton (P.blockMeasure μ r)`. -/
theorem outerSkeleton_inner_blockMeasure {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) :
    ((outerPartition r kr (P.refine_kr_pos r Q)).blockMeasure
      ((P.refineAt r Q).skeleton μ) r).map
        (fun w s ↦ w (outerMidBlockEquiv r kr (P.refine_kr_pos r Q) s)) =
      Q.skeleton (P.blockMeasure μ r) := by
  rw [(outerPartition r kr (P.refine_kr_pos r Q)).blockMeasure_map_reindex r
      ((P.refineAt r Q).skeleton μ) (outerMidBlockEquiv r kr (P.refine_kr_pos r Q)),
    skeleton_def, skeleton_def,
    probCube_map_comp μ ((P.refineAt r Q).measurable_jointSummary μ) (measurable_pi_reindex _)]
  nth_rw 1 [blockMeasure_def]
  rw [probCube_map_comp μ (P.measurable_blockProj r) (Q.measurable_jointSummary _)]
  congr 1; funext u s
  simp only [Function.comp_apply, ← blockProj_apply]
  exact congrArg (fun f ↦ f s) (P.outerPartition_blockProj_refineAt_jointSummary r Q μ u)

/-- **Coassociativity outer-skeleton repair (general CDF-aggregation form)**: under explicit
block CDF aggregation hypotheses, the coarse-grained outer skeleton recovers `P.skeleton μ`. -/
theorem outerSkeleton_refineAt_eq_of_ae {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n)
    (h_other : ∀ j : Fin k, j ≠ r → ∀ᵐ u ∂(μ : Measure (Fin n → I)),
      cdfSummary ((outerPartition r kr (P.refine_kr_pos r Q)).blockMeasure
        ((P.refineAt r Q).skeleton μ) j)
        ((outerPartition r kr (P.refine_kr_pos r Q)).blockProj j
          ((P.refineAt r Q).jointSummary μ u)) =
      cdfSummary (P.blockMeasure μ j) (P.blockProj j u))
    (h_mid : ∀ᵐ u ∂(μ : Measure (Fin n → I)),
      cdfSummary (Q.skeleton (P.blockMeasure μ r))
        (Q.jointSummary (P.blockMeasure μ r) (P.blockProj r u)) =
      cdfSummary (P.blockMeasure μ r) (P.blockProj r u)) :
    (outerPartition r kr (P.refine_kr_pos r Q)).skeleton ((P.refineAt r Q).skeleton μ) =
      P.skeleton μ := by
  let S := outerPartition r kr (P.refine_kr_pos r Q)
  let J := P.refineAt r Q
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_skeleton, toMeasure_skeleton, toMeasure_skeleton,
    Measure.map_map (S.measurable_jointSummary (J.skeleton μ)) (J.measurable_jointSummary μ)]
  refine Measure.map_congr ?_
  have h_all : ∀ j : Fin k, ∀ᵐ u ∂(μ : Measure (Fin n → I)),
      S.jointSummary (J.skeleton μ) (J.jointSummary μ u) j = P.jointSummary μ u j := by
    intro j
    by_cases hj : j = r
    · subst hj
      filter_upwards [h_mid] with u hu
      simp only [jointSummary_apply]
      have heq : cdfSummary (S.blockMeasure (J.skeleton μ) j)
            (S.blockProj j (J.jointSummary μ u)) =
          cdfSummary (Q.skeleton (P.blockMeasure μ j))
            (Q.jointSummary (P.blockMeasure μ j) (P.blockProj j u)) := by
        rw [← P.outerSkeleton_inner_blockMeasure j Q μ,
          ← P.outerPartition_blockProj_refineAt_jointSummary j Q μ u]
        exact (cdfSummary_map_equiv (outerMidBlockEquiv j kr (P.refine_kr_pos j Q)) _ _).symm
      exact heq.trans hu
    · filter_upwards [h_other j hj] with u hu; simpa [jointSummary_apply] using hu
  filter_upwards [ae_all_iff.2 h_all] with u hu; funext j; exact hu j

private theorem cdfSummary_skeleton_of_all_size_one {m k : ℕ} (Q : CoordPartition m k)
    (hsize : ∀ s : Fin k, Q.blockSize s = 1) (ν : ProbCube m) (v : Fin m → I) :
    cdfSummary (Q.skeleton ν) (Q.jointSummary ν v) = cdfSummary ν v := by
  have hk : k = m := by
    have hsum := Q.sum_blockSize; simp_rw [hsize] at hsum; simpa using hsum
  subst hk
  let f : Fin k → Fin k := fun s ↦ Q.coordAt s ⟨0, Q.blockSize_pos s⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ by
    by_contra hne
    have hmem : f s₂ ∈ Q.blocks s₂ := Q.coordAt_mem s₂ _
    rw [← h] at hmem
    exact Finset.disjoint_left.1 (Q.disjoint_blocks hne) (Q.coordAt_mem s₁ _) hmem
  let e : Fin k ≃ Fin k :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, rfl⟩)
  have he_coord : ∀ s (t : Fin (Q.blockSize s)), Q.coordAt s t = e s := fun s t ↦ by
    have ht : t = ⟨0, Q.blockSize_pos s⟩ := Fin.ext (by have := t.2; have := hsize s; omega)
    subst ht; rfl
  have hproj : ∀ (w : Fin k → I) s, Q.blockProj s w = fun _ ↦ w (e s) := fun w s ↦ by
    funext t; simp [blockProj_apply, he_coord s t]
  have hbm : ∀ s, Q.blockMeasure ν s =
      ((finest k).blockMeasure ν (e s)).map
        (fun z _ ↦ z ⟨0, (finest k).blockSize_pos (e s)⟩) := fun s ↦ by
    rw [(finest k).blockMeasure_map_reindex (e s) ν _, blockMeasure_def]
    congr 1; funext w t
    have hw := congrArg (fun g ↦ g t) (hproj w s)
    simpa [blockProj_apply, finest_blockProj] using hw
  have hjs : ∀ w, Q.jointSummary ν w = fun s ↦ (finest k).jointSummary ν w (e s) := fun w ↦ by
    funext s
    simp only [jointSummary_apply, hproj, finest_blockProj, hbm s]
    let es : Fin (Q.blockSize s) ≃ Fin ((finest k).blockSize (e s)) :=
      ⟨fun _ ↦ ⟨0, (finest k).blockSize_pos (e s)⟩, fun _ ↦ ⟨0, Q.blockSize_pos s⟩,
       fun t ↦ Fin.ext (by have := t.2; have := hsize s; omega),
       fun t ↦ Fin.ext (by have := t.2; have := finest_blockSize k (e s); omega)⟩
    exact cdfSummary_map_equiv es ((finest k).blockMeasure ν (e s)) (fun _ ↦ w (e s))
  have hskel : Q.skeleton ν = ((finest k).skeleton ν).map (fun y s ↦ y (e s)) := by
    rw [skeleton_def, skeleton_def,
      probCube_map_comp ν ((finest k).measurable_jointSummary ν) (measurable_pi_reindex e)]
    congr 1; funext w s; exact congrArg (fun g ↦ g s) (hjs w)
  rw [hskel, hjs v]
  exact (cdfSummary_map_equiv e ((finest k).skeleton ν) ((finest k).jointSummary ν v)).trans
    (cdfSummary_skeleton_finest_eq ν v)

private theorem cdfSummary_self_pushforward {m : ℕ} (hm : m = 1) (ν : ProbCube m)
    (v : Fin m → I) :
    cdfSummary (ν.map (fun w (_ : Fin 1) ↦ cdfSummary ν w)) (fun _ ↦ cdfSummary ν v) =
      cdfSummary ν v := by
  subst hm
  let I1 : CoordPartition 1 1 := indiscrete (by omega)
  have hI1_all : ∀ s : Fin 1, I1.blockSize s = 1 := fun s ↦ by simp [I1]
  have hI1_skel : I1.skeleton ν = ν.map (fun w _ ↦ cdfSummary ν w) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_skeleton, ProbabilityMeasure.toMeasure_map]
    congr 1; funext w s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
    exact indiscrete_jointSummary_eq (by omega) ν w
  have hI1_js : I1.jointSummary ν v = fun _ ↦ cdfSummary ν v := by
    funext s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
    exact indiscrete_jointSummary_eq (by omega) ν v
  rw [← hI1_skel, ← hI1_js]
  exact cdfSummary_skeleton_of_all_size_one I1 hI1_all ν v

private theorem cdfSummary_other_size_one_aux {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) (j : Fin k) (hj : j ≠ r)
    (hsize : P.blockSize j = 1) (u : Fin n → I) (i₀ : Fin (k - 1 + kr))
    (hi₀ : ∀ t : Fin ((outerPartition r kr (P.refine_kr_pos r Q)).blockSize j),
      (outerPartition r kr (P.refine_kr_pos r Q)).coordAt j t = i₀)
    (e : Fin (P.blockSize j) ≃ Fin ((P.refineAt r Q).blockSize i₀))
    (he_meas : ((P.refineAt r Q).blockMeasure μ i₀).map (fun w t ↦ w (e t)) = P.blockMeasure μ j)
    (he_proj : (fun t ↦ (P.refineAt r Q).blockProj i₀ u (e t)) = P.blockProj j u) :
    cdfSummary ((outerPartition r kr (P.refine_kr_pos r Q)).blockMeasure
      ((P.refineAt r Q).skeleton μ) j)
      ((outerPartition r kr (P.refine_kr_pos r Q)).blockProj j
        ((P.refineAt r Q).jointSummary μ u)) =
      cdfSummary (P.blockMeasure μ j) (P.blockProj j u) := by
  let hkr := P.refine_kr_pos r Q
  let S := outerPartition r kr hkr
  let J := P.refineAt r Q
  have hszS : S.blockSize j = 1 := outerPartition_blockSize_ne r kr hkr j hj
  have h1D_eq : (J.blockMeasure μ i₀).map (cdfSummary (J.blockMeasure μ i₀)) =
      (P.blockMeasure μ j).map (cdfSummary (P.blockMeasure μ j)) := by
    rw [← he_meas]; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_cdfSummary _) (measurable_pi_reindex e)]
    congr 1; funext w; exact (cdfSummary_map_equiv e (J.blockMeasure μ i₀) w).symm
  let eS : Fin 1 ≃ Fin (S.blockSize j) :=
    ⟨fun _ ↦ ⟨0, S.blockSize_pos j⟩, fun _ ↦ 0,
     fun _ ↦ Subsingleton.elim _ _, fun t ↦ Fin.ext (by have := t.2; omega)⟩
  have hS_bm : (S.blockMeasure (J.skeleton μ) j).map (fun z s ↦ z (eS s)) =
      (P.blockMeasure μ j).map (fun w (_ : Fin 1) ↦ cdfSummary (P.blockMeasure μ j) w) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hm_rep : Measurable (fun (x : I) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.2 fun _ ↦ measurable_id
    have hcomp : (fun z s ↦ z (eS s)) ∘ S.blockProj j =
        (fun x (_ : Fin 1) ↦ x) ∘ Function.eval i₀ := by
      funext t s; simp only [Function.comp_apply, blockProj_apply]; rw [hi₀ (eS s)]
    rw [ProbabilityMeasure.toMeasure_map, toMeasure_blockMeasure,
      Measure.map_map (measurable_pi_reindex eS) (S.measurable_blockProj j), hcomp,
      ← Measure.map_map hm_rep (measurable_pi_apply i₀), ← ProbabilityMeasure.toMeasure_map,
      J.map_eval_skeleton μ i₀, h1D_eq, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map hm_rep (measurable_cdfSummary (P.blockMeasure μ j))]
    rfl
  have hS_proj : (fun s ↦ S.blockProj j (J.jointSummary μ u) (eS s)) =
      fun _ ↦ cdfSummary (P.blockMeasure μ j) (P.blockProj j u) := by
    funext s; simp only [blockProj_apply]
    rw [hi₀ (eS s), jointSummary_apply, ← he_meas, ← he_proj]
    exact (cdfSummary_map_equiv e (J.blockMeasure μ i₀) (J.blockProj i₀ u)).symm
  rw [← cdfSummary_map_equiv eS (S.blockMeasure (J.skeleton μ) j)
    (S.blockProj j (J.jointSummary μ u)), hS_bm, hS_proj]
  exact cdfSummary_self_pushforward hsize (P.blockMeasure μ j) (P.blockProj j u)

private theorem cdfSummary_other_size_one {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n) (j : Fin k) (hj : j ≠ r)
    (hsize : P.blockSize j = 1) (u : Fin n → I) :
    cdfSummary ((outerPartition r kr (P.refine_kr_pos r Q)).blockMeasure
      ((P.refineAt r Q).skeleton μ) j)
      ((outerPartition r kr (P.refine_kr_pos r Q)).blockProj j
        ((P.refineAt r Q).jointSummary μ u)) =
      cdfSummary (P.blockMeasure μ j) (P.blockProj j u) := by
  let hkr := P.refine_kr_pos r Q
  let S := outerPartition r kr hkr
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · refine P.cdfSummary_other_size_one_aux r Q μ j hj hsize u (refineLeft r kr j hlt) ?_
      (P.refineLeftBlockEquiv r Q j hlt) (P.refineAt_blockMeasure_left r Q μ j hlt)
      (P.refineAt_blockProj_left r Q j hlt u)
    intro t; have hmem := S.coordAt_mem j t
    rwa [outerPartition_blocks_lt r kr hkr j hlt, Finset.mem_singleton] at hmem
  · refine P.cdfSummary_other_size_one_aux r Q μ j hj hsize u (refineRight r kr j hgt) ?_
      (P.refineRightBlockEquiv r Q j hgt) (P.refineAt_blockMeasure_right r Q μ j hgt)
      (P.refineAt_blockProj_right r Q j hgt u)
    intro t; have hmem := S.coordAt_mem j t
    rwa [outerPartition_blocks_gt r kr hkr j hgt, Finset.mem_singleton] at hmem

/-- **Sharp coassociativity outer-skeleton repair**: when all sub-blocks of `Q` and all other
blocks `j ≠ r` of `P` have cardinality `1`, coarse-graining `(P.refineAt r Q).skeleton μ`
along `outerPartition` recovers `P.skeleton μ` identically. -/
theorem outerSkeleton_refineAt_eq_of_size_one {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube n)
    (hQ : ∀ s : Fin kr, Q.blockSize s = 1)
    (hP : ∀ j : Fin k, j ≠ r → P.blockSize j = 1) :
    (outerPartition r kr (P.refine_kr_pos r Q)).skeleton ((P.refineAt r Q).skeleton μ) =
      P.skeleton μ :=
  P.outerSkeleton_refineAt_eq_of_ae r Q μ
    (fun j hj ↦ Filter.Eventually.of_forall fun u ↦
      P.cdfSummary_other_size_one r Q μ j hj (hP j hj) u)
    (Filter.Eventually.of_forall fun u ↦
      cdfSummary_skeleton_of_all_size_one Q hQ (P.blockMeasure μ r) (P.blockProj r u))

private def swapP0 : Fin 3 → I := ![0, 1, 0]
private def swapP1 : Fin 3 → I := ![1, 0, 1]

private def swapCounterMeasure : ProbCube 3 :=
  ⟨((2 : ℝ≥0∞)⁻¹) • Measure.dirac swapP0 + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac swapP1,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

private theorem swapCounterMeasure_apply {S : Set (Fin 3 → I)} (hS : MeasurableSet S) :
    (swapCounterMeasure : Measure (Fin 3 → I)) S =
      S.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) swapP0 +
        S.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) swapP1 := by
  change (((2 : ℝ≥0∞)⁻¹) • Measure.dirac swapP0 +
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac swapP1) S = _
  rw [add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS, smul_eq_mul, smul_eq_mul]
  simp [Set.indicator]

private theorem swapCounter_cdf_half {m : ℕ} {f : (Fin 3 → I) → (Fin m → I)}
    (hf : Measurable f) {u v : Fin 3 → I}
    (huv : (u = swapP0 ∧ v = swapP1) ∨ (u = swapP1 ∧ v = swapP0)) (hnot : ¬ f v ≤ f u) :
    (cdfSummary (swapCounterMeasure.map f) (f u) : ℝ) = 1 / 2 := by
  rw [coe_cdfSummary, ProbabilityMeasure.toMeasure_map, Measure.map_apply hf measurableSet_Iic,
    swapCounterMeasure_apply (hf measurableSet_Iic)]
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 : swapP0 ∈ f ⁻¹' Set.Iic (f swapP0) := Set.mem_preimage.2 (Set.mem_Iic.2 le_rfl)
    have h1 : swapP1 ∉ f ⁻¹' Set.Iic (f swapP0) := hnot
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, add_zero, ENNReal.toReal_inv]
    norm_num
  · have h0 : swapP0 ∉ f ⁻¹' Set.Iic (f swapP1) := hnot
    have h1 : swapP1 ∈ f ⁻¹' Set.Iic (f swapP1) := Set.mem_preimage.2 (Set.mem_Iic.2 le_rfl)
    rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, zero_add, ENNReal.toReal_inv]
    norm_num

private theorem swapCounter_skeleton_null {m : ℕ} {g : (Fin 3 → I) → (Fin m → I)}
    (hg : Measurable g) {E : Set (Fin m → I)} (hE : MeasurableSet E)
    (h0 : g swapP0 ∉ E) (h1 : g swapP1 ∉ E) :
    (swapCounterMeasure.map g : Measure (Fin m → I)) E = 0 := by
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hE, swapCounterMeasure_apply (hg hE),
    Set.indicator_of_notMem (show swapP0 ∉ g ⁻¹' E from h0),
    Set.indicator_of_notMem (show swapP1 ∉ g ⁻¹' E from h1), add_zero]

private theorem swapCounter_skeleton_pos {m : ℕ} {g : (Fin 3 → I) → (Fin m → I)}
    (hg : Measurable g) {E : Set (Fin m → I)} (hE : MeasurableSet E)
    {u : Fin 3 → I} (hu : u = swapP0 ∨ u = swapP1) (hmem : g u ∈ E) :
    (swapCounterMeasure.map g : Measure (Fin m → I)) E ≠ 0 := by
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hE, swapCounterMeasure_apply (hg hE)]
  rcases hu with rfl | rfl
  · rw [Set.indicator_of_mem (show swapP0 ∈ g ⁻¹' E from hmem)]; intro h
    have h0 := le_zero_iff.1 (h ▸ (le_self_add : (2 : ℝ≥0∞)⁻¹ ≤ _))
    norm_num at h0
  · rw [Set.indicator_of_mem (show swapP1 ∈ g ⁻¹' E from hmem)]; intro h
    have h0 := le_zero_iff.1 (h ▸ (le_add_self : (2 : ℝ≥0∞)⁻¹ ≤ _))
    norm_num at h0

/-- **Counterexample to unqualified outer-skeleton coassociativity (size-`≥ 2` sub-block)**:
for `P = indiscrete 3`, `Q = ({0,1}, {2})`, and `μ = 1/2 δ_{(0,1,0)} + 1/2 δ_{(1,0,1)}`,
coarse-graining `(P.refineAt 0 Q).skeleton μ` does not equal `P.skeleton μ`. -/
theorem exists_outerSkeleton_refineAt_ne_subblock :
    ∃ (k kr : ℕ) (P : CoordPartition 3 k) (r : Fin k)
      (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube 3),
      (∀ j : Fin k, j ≠ r → P.blockSize j = 1) ∧
      (∃ s : Fin kr, 2 ≤ Q.blockSize s) ∧
      (outerPartition r kr (P.refine_kr_pos r Q)).skeleton ((P.refineAt r Q).skeleton μ) ≠
        P.skeleton μ := by
  let P : CoordPartition 3 1 := indiscrete (by omega)
  let r : Fin 1 := 0
  let Q : CoordPartition (P.blockSize r) 2 :=
    { blocks := fun s ↦
        if s = 0 then Finset.univ.filter (fun t ↦ P.coordAt r t ∈ ({0, 1} : Finset (Fin 3)))
        else Finset.univ.filter (fun t ↦ P.coordAt r t = 2)
      nonempty := fun s ↦ by
        fin_cases s
        · obtain ⟨t, ht⟩ := P.exists_coordAt_eq (by simp [P] : (0 : Fin 3) ∈ P.blocks r)
          exact ⟨t, by simp [ht]⟩
        · obtain ⟨t, ht⟩ := P.exists_coordAt_eq (by simp [P] : (2 : Fin 3) ∈ P.blocks r)
          exact ⟨t, by simp [ht]⟩
      pairwiseDisjoint := fun s₁ s₂ hne ↦ by
        fin_cases s₁ <;> fin_cases s₂
        · exact (hne rfl).elim
        · rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega
        · rw [Finset.disjoint_right]; intro t h1 h2; simp at h1 h2; omega
        · exact (hne rfl).elim
      cover := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have hc : P.coordAt r t = 0 ∨ P.coordAt r t = 1 ∨ P.coordAt r t = 2 := by omega
        rcases hc with h | h | h <;> [exact ⟨0, by simp [h]⟩; exact ⟨0, by simp [h]⟩;
          exact ⟨1, by simp [h]⟩] }
  let μ := swapCounterMeasure
  let S := outerPartition r 2 (P.refine_kr_pos r Q)
  let J := P.refineAt r Q
  have hP_sz : ∀ j : Fin 1, j ≠ r → P.blockSize j = 1 :=
    fun j hj ↦ (hj (Subsingleton.elim j r)).elim
  have hQ_sz : ∃ s : Fin 2, 2 ≤ Q.blockSize s := by
    obtain ⟨t₀, ht₀⟩ := P.exists_coordAt_eq (by simp [P] : (0 : Fin 3) ∈ P.blocks r)
    obtain ⟨t₁, ht₁⟩ := P.exists_coordAt_eq (by simp [P] : (1 : Fin 3) ∈ P.blocks r)
    have ht01 : t₀ ≠ t₁ := fun h ↦ by
      have hc := congrArg (P.coordAt r) h
      rw [ht₀, ht₁] at hc
      exact absurd hc (by decide)
    have hm0 : t₀ ∈ Q.blocks 0 := by simp [Q, ht₀]
    have hm1 : t₁ ∈ Q.blocks 0 := by simp [Q, ht₁]
    exact ⟨0, by rw [blockSize_def]; exact Finset.one_lt_card.2 ⟨t₀, hm0, t₁, hm1, ht01⟩⟩
  refine ⟨1, 2, P, r, Q, μ, hP_sz, hQ_sz, ?_⟩
  have hn_10 : ¬ swapP1 ≤ swapP0 := fun h ↦ by simpa [swapP0, swapP1] using h 0
  have hn_01 : ¬ swapP0 ≤ swapP1 := fun h ↦ by simpa [swapP0, swapP1] using h 1
  have hP_p₀ : (P.jointSummary μ swapP0 0 : ℝ) = 1 / 2 := by
    rw [indiscrete_jointSummary_eq (by omega) μ swapP0]
    simpa using swapCounter_cdf_half measurable_id (Or.inl ⟨rfl, rfl⟩) hn_10
  have hP_p₁ : (P.jointSummary μ swapP1 0 : ℝ) = 1 / 2 := by
    rw [indiscrete_jointSummary_eq (by omega) μ swapP1]
    simpa using swapCounter_cdf_half measurable_id (Or.inr ⟨rfl, rfl⟩) hn_01
  have hP_null : (P.skeleton μ : Measure (Fin 1 → I)) {1} = 0 := by
    rw [skeleton_def]
    refine swapCounter_skeleton_null (P.measurable_jointSummary μ) (measurableSet_singleton 1) ?_ ?_
    · intro h
      have hv := congrArg (fun f : Fin 1 → I ↦ (f 0 : ℝ)) h
      rw [hP_p₀] at hv; norm_num at hv
    · intro h
      have hv := congrArg (fun f : Fin 1 → I ↦ (f 0 : ℝ)) h
      rw [hP_p₁] at hv; norm_num at hv
  have hQ0_incomp1 : ¬ Q.blockProj 0 (P.blockProj r swapP1) ≤
      Q.blockProj 0 (P.blockProj r swapP0) := fun h ↦ by
    obtain ⟨t₀, ht₀⟩ := P.exists_coordAt_eq (by simp [P] : (0 : Fin 3) ∈ P.blocks r)
    obtain ⟨a₀, ha₀⟩ := Q.exists_coordAt_eq (show t₀ ∈ Q.blocks 0 by simp [Q, ht₀])
    have ha := h a₀; simp only [blockProj_apply, ha₀, ht₀] at ha; simp [swapP1, swapP0] at ha
  have hQ0_incomp2 : ¬ Q.blockProj 0 (P.blockProj r swapP0) ≤
      Q.blockProj 0 (P.blockProj r swapP1) := fun h ↦ by
    obtain ⟨t₁, ht₁⟩ := P.exists_coordAt_eq (by simp [P] : (1 : Fin 3) ∈ P.blocks r)
    obtain ⟨a₁, ha₁⟩ := Q.exists_coordAt_eq (show t₁ ∈ Q.blocks 0 by simp [Q, ht₁])
    have ha := h a₁; simp only [blockProj_apply, ha₁, ht₁] at ha; simp [swapP0, swapP1] at ha
  have hQ1_le : Q.blockProj 1 (P.blockProj r swapP0) ≤ Q.blockProj 1 (P.blockProj r swapP1) :=
    fun a ↦ by
      have hmem : Q.coordAt 1 a ∈ Q.blocks 1 := Q.coordAt_mem 1 a
      dsimp only [Q] at hmem
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      simp only [blockProj_apply]
      change swapP0 (P.coordAt r (Q.coordAt 1 a)) ≤ swapP1 (P.coordAt r (Q.coordAt 1 a))
      rw [hmem]; simp [swapP0, swapP1]
  have hQ_p₀_le_p₁ : Q.jointSummary (P.blockMeasure μ r) (P.blockProj r swapP0) ≤
      Q.jointSummary (P.blockMeasure μ r) (P.blockProj r swapP1) := fun s ↦ by
    fin_cases s <;> dsimp
    · let f0 : (Fin 3 → I) → Fin (Q.blockSize 0) → I := fun u ↦ Q.blockProj 0 (P.blockProj r u)
      have hf0 : Measurable f0 := (Q.measurable_blockProj 0).comp (P.measurable_blockProj r)
      have hf0_eq : μ.map f0 = Q.blockMeasure (P.blockMeasure μ r) 0 := by
        rw [blockMeasure_def, blockMeasure_def,
          probCube_map_comp μ (P.measurable_blockProj r) (Q.measurable_blockProj 0)]
        rfl
      have h0 := swapCounter_cdf_half hf0 (Or.inl ⟨rfl, rfl⟩) hQ0_incomp1
      have h1 := swapCounter_cdf_half hf0 (Or.inr ⟨rfl, rfl⟩) hQ0_incomp2
      rw [hf0_eq] at h0 h1
      exact Subtype.coe_le_coe.1
        (by simp only [jointSummary_apply]; dsimp [f0] at h0 h1; rw [h0, h1])
    · simp only [jointSummary_apply]; exact cdfSummary_monotone _ hQ1_le
  have hS_p₁ : S.jointSummary (J.skeleton μ) (J.jointSummary μ swapP1) = 1 := by
    funext j; have hj : j = r := Subsingleton.elim j r; subst hj
    simp only [jointSummary_apply, Pi.one_apply]
    have heq : cdfSummary (S.blockMeasure (J.skeleton μ) r)
          (S.blockProj r (J.jointSummary μ swapP1)) =
        cdfSummary (Q.skeleton (P.blockMeasure μ r))
          (Q.jointSummary (P.blockMeasure μ r) (P.blockProj r swapP1)) := by
      rw [← P.outerSkeleton_inner_blockMeasure r Q μ,
        ← P.outerPartition_blockProj_refineAt_jointSummary r Q μ swapP1]
      exact (cdfSummary_map_equiv (outerMidBlockEquiv r 2 (P.refine_kr_pos r Q)) _ _).symm
    rw [heq]; ext1
    rw [coe_cdfSummary, toMeasure_skeleton, toMeasure_blockMeasure,
      Measure.map_map (Q.measurable_jointSummary _) (P.measurable_blockProj r),
      Measure.map_apply ((Q.measurable_jointSummary _).comp (P.measurable_blockProj r))
        measurableSet_Iic,
      swapCounterMeasure_apply
        (((Q.measurable_jointSummary _).comp (P.measurable_blockProj r)) measurableSet_Iic)]
    have h0mem : swapP0 ∈ ((Q.jointSummary (P.blockMeasure μ r) ∘ P.blockProj r) ⁻¹'
        Set.Iic (Q.jointSummary (P.blockMeasure μ r) (P.blockProj r swapP1))) :=
      Set.mem_Iic.2 hQ_p₀_le_p₁
    have h1mem : swapP1 ∈ ((Q.jointSummary (P.blockMeasure μ r) ∘ P.blockProj r) ⁻¹'
        Set.Iic (Q.jointSummary (P.blockMeasure μ r) (P.blockProj r swapP1))) :=
      Set.mem_preimage.2 (Set.mem_Iic.2 le_rfl)
    rw [Set.indicator_of_mem h0mem, Set.indicator_of_mem h1mem, ENNReal.inv_two_add_inv_two,
      ENNReal.toReal_one]
    rfl
  have hS_pos : (S.skeleton (J.skeleton μ) : Measure (Fin 1 → I)) {1} ≠ 0 := by
    rw [skeleton_def]
    have hcomp : (J.skeleton μ).map (S.jointSummary (J.skeleton μ)) =
        μ.map (S.jointSummary (J.skeleton μ) ∘ J.jointSummary μ) := by
      nth_rw 1 [skeleton_def]
      exact probCube_map_comp μ (J.measurable_jointSummary μ) (S.measurable_jointSummary _)
    rw [hcomp]
    exact swapCounter_skeleton_pos
      ((S.measurable_jointSummary (J.skeleton μ)).comp (J.measurable_jointSummary μ))
      (measurableSet_singleton 1) (Or.inr rfl) (by simpa using hS_p₁)
  intro heq
  have h1 := congrArg (fun m : ProbCube 1 ↦ (m : Measure (Fin 1 → I)) {1}) heq
  rw [hP_null] at h1; exact hS_pos h1

/-- **Counterexample to unqualified outer-skeleton coassociativity (size-`≥ 2` other
block)**: for `P = ({0,1}, {2})`, `r = 1`, `Q = indiscrete 1`, and
`μ = 1/2 δ_{(0,1,0)} + 1/2 δ_{(1,0,1)}`, coarse-graining `(P.refineAt 1 Q).skeleton μ` does not
equal `P.skeleton μ`. -/
theorem exists_outerSkeleton_refineAt_ne_otherBlock :
    ∃ (k kr : ℕ) (P : CoordPartition 3 k) (r : Fin k)
      (Q : CoordPartition (P.blockSize r) kr) (μ : ProbCube 3),
      (∀ s : Fin kr, Q.blockSize s = 1) ∧
      (∃ j : Fin k, j ≠ r ∧ 2 ≤ P.blockSize j) ∧
      (outerPartition r kr (P.refine_kr_pos r Q)).skeleton ((P.refineAt r Q).skeleton μ) ≠
        P.skeleton μ := by
  let P : CoordPartition 3 2 :=
    { blocks := fun j ↦ if j = 0 then {0, 1} else {2}
      nonempty := fun j ↦ by fin_cases j <;> simp
      pairwiseDisjoint := fun j₁ j₂ h ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact (h rfl).elim
        · decide
        · decide
        · exact (h rfl).elim
      cover := by decide }
  let r : Fin 2 := 1
  let Q : CoordPartition (P.blockSize r) 1 := indiscrete (P.blockSize_pos r)
  let μ := swapCounterMeasure
  let S := outerPartition r 1 (P.refine_kr_pos r Q)
  let J := P.refineAt r Q
  have hQ_sz : ∀ s : Fin 1, Q.blockSize s = 1 := fun s ↦ by
    dsimp [Q]; rw [indiscrete_blockSize, blockSize_def]; dsimp [P, r]; decide
  have hP_sz : ∃ j : Fin 2, j ≠ r ∧ 2 ≤ P.blockSize j :=
    ⟨0, by decide, by rw [blockSize_def]; dsimp [P]; decide⟩
  refine ⟨2, 1, P, r, Q, μ, hQ_sz, hP_sz, ?_⟩
  have hP0_incomp1 : ¬ P.blockProj 0 swapP1 ≤ P.blockProj 0 swapP0 := fun h ↦ by
    obtain ⟨t₀, ht₀⟩ := P.exists_coordAt_eq (by simp [P] : (0 : Fin 3) ∈ P.blocks 0)
    have h0 := h t₀; simp only [blockProj_apply, ht₀] at h0; simp [swapP1, swapP0] at h0
  have hP0_incomp2 : ¬ P.blockProj 0 swapP0 ≤ P.blockProj 0 swapP1 := fun h ↦ by
    obtain ⟨t₁, ht₁⟩ := P.exists_coordAt_eq (by simp [P] : (1 : Fin 3) ∈ P.blocks 0)
    have h1 := h t₁; simp only [blockProj_apply, ht₁] at h1; simp [swapP0, swapP1] at h1
  have hP_p₀ : (P.jointSummary μ swapP0 0 : ℝ) = 1 / 2 := by
    simpa [jointSummary_apply, blockMeasure_def] using
      swapCounter_cdf_half (P.measurable_blockProj 0) (Or.inl ⟨rfl, rfl⟩) hP0_incomp1
  have hP_p₁ : (P.jointSummary μ swapP1 0 : ℝ) = 1 / 2 := by
    simpa [jointSummary_apply, blockMeasure_def] using
      swapCounter_cdf_half (P.measurable_blockProj 0) (Or.inr ⟨rfl, rfl⟩) hP0_incomp2
  let E : Set (Fin 2 → I) := { t | t 0 = 1 }
  have hE : MeasurableSet E := (measurable_pi_apply 0) (measurableSet_singleton 1)
  have hP_null : (P.skeleton μ : Measure (Fin 2 → I)) E = 0 := by
    rw [skeleton_def]
    refine swapCounter_skeleton_null (P.measurable_jointSummary μ) hE ?_ ?_
    · intro h; have hv := congrArg Subtype.val (show P.jointSummary μ swapP0 0 = 1 from h)
      rw [hP_p₀] at hv; norm_num at hv
    · intro h; have hv := congrArg Subtype.val (show P.jointSummary μ swapP1 0 = 1 from h)
      rw [hP_p₁] at hv; norm_num at hv
  have hlt0 : (0 : Fin 2) < r := by decide
  let i₀ : Fin (2 - 1 + 1) := refineLeft r 1 0 hlt0
  have hi₀_coord : ∀ t : Fin (S.blockSize 0), S.coordAt 0 t = i₀ := fun t ↦ by
    have hmem := S.coordAt_mem 0 t
    rwa [outerPartition_blocks_lt r 1 (P.refine_kr_pos r Q) 0 hlt0, Finset.mem_singleton] at hmem
  have hJ_eq : ∀ u, J.jointSummary μ u i₀ = P.jointSummary μ u 0 := fun u ↦ by
    rw [jointSummary_apply, jointSummary_apply, ← P.refineAt_blockMeasure_left r Q μ 0 hlt0,
      ← P.refineAt_blockProj_left r Q 0 hlt0 u]
    exact (cdfSummary_map_equiv (P.refineLeftBlockEquiv r Q 0 hlt0)
      (J.blockMeasure μ i₀) (J.blockProj i₀ u)).symm
  have hJ_p₀_p₁ : J.jointSummary μ swapP1 i₀ = J.jointSummary μ swapP0 i₀ := by
    rw [hJ_eq swapP1, hJ_eq swapP0]; ext1; rw [hP_p₁, hP_p₀]
  have hS_p₀ : S.jointSummary (J.skeleton μ) (J.jointSummary μ swapP0) 0 = 1 := by
    ext1
    rw [jointSummary_apply, coe_cdfSummary, toMeasure_blockMeasure, toMeasure_skeleton,
      Measure.map_map (S.measurable_blockProj 0) (J.measurable_jointSummary μ),
      Measure.map_apply ((S.measurable_blockProj 0).comp (J.measurable_jointSummary μ))
        measurableSet_Iic,
      swapCounterMeasure_apply
        (((S.measurable_blockProj 0).comp (J.measurable_jointSummary μ)) measurableSet_Iic)]
    have h0mem : swapP0 ∈ ((S.blockProj 0 ∘ J.jointSummary μ) ⁻¹'
        Set.Iic (S.blockProj 0 (J.jointSummary μ swapP0))) := fun _ ↦ le_rfl
    have h1mem : swapP1 ∈ ((S.blockProj 0 ∘ J.jointSummary μ) ⁻¹'
        Set.Iic (S.blockProj 0 (J.jointSummary μ swapP0))) := fun t ↦ by
      simp only [Function.comp_apply, blockProj_apply, hi₀_coord t]
      change J.jointSummary μ swapP1 i₀ ≤ J.jointSummary μ swapP0 i₀
      rw [hJ_p₀_p₁]
    rw [Set.indicator_of_mem h0mem, Set.indicator_of_mem h1mem, ENNReal.inv_two_add_inv_two,
      ENNReal.toReal_one]
    rfl
  have hS_pos : (S.skeleton (J.skeleton μ) : Measure (Fin 2 → I)) E ≠ 0 := by
    rw [skeleton_def]
    have hcomp : (J.skeleton μ).map (S.jointSummary (J.skeleton μ)) =
        μ.map (S.jointSummary (J.skeleton μ) ∘ J.jointSummary μ) := by
      nth_rw 1 [skeleton_def]
      exact probCube_map_comp μ (J.measurable_jointSummary μ) (S.measurable_jointSummary _)
    rw [hcomp]
    exact swapCounter_skeleton_pos
      ((S.measurable_jointSummary (J.skeleton μ)).comp (J.measurable_jointSummary μ))
      hE (Or.inl rfl) (by simpa [E] using hS_p₀)
  intro heq
  have h1 := congrArg (fun m : ProbCube 2 ↦ (m : Measure (Fin 2 → I)) E) heq
  rw [hP_null] at h1; exact hS_pos h1

end Coassociativity

end CoordPartition

end Papers.arxiv_2610_15006
