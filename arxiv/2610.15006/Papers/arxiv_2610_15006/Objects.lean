module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuexing Lu, "DisCo Algebra: Why
   Disintegration and Combination Are Not Inverses", arXiv:2610.15006v3,
   https://arxiv.org/abs/2610.15006v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Objects, Coordinate Partitions, Block CDF Summaries, and Compatibility

Formalizes Sections 2–4 of Xuexing Lu, *DisCo Algebra: Why Disintegration and Combination Are Not
Inverses* (`arXiv:2610.15006v3`, `Disco___1.tex`):

* Bare probability measures $\mathcal{P}_n := \mathrm{Prob}(\mathbb{I}^n)$ (`ProbCube n`) on the
  unit interval cube `Fin n → unitInterval`, together with its standard Borel structure.
* Ordered coordinate partitions $\mathcal{I} = (I_1, \dots, I_k)$ (`CoordPartition n k`) into
  nonempty pairwise disjoint blocks covering `Fin n`, bridged to Mathlib's `Finpartition`,
  coordinate reordering `piEquiv`, block projections `blockProj`, block marginals `blockMeasure`,
  and block product measures `blockProdMeasure` / `indepMeasure`.
* Intrinsic block-wise joint CDF summaries $\Psi_j$ (`cdfSummary`), proof of their Borel
  measurability via dyadic outer approximation, joint dimension-reduction map
  $\Pi_{\mathcal{I}}$ (`jointSummary`), and skeleton pushforward $\Phi_k$ (`skeleton`).
* Marginal compatibility (Remark 4.1): $(\pi_j)_* \Phi_k = (\Psi_j)_* \mu_j$.
* Iterative CDF compatibility analysis (§4 bullet 3): proved under 1D sub-blocks (`|J_s| = 1`),
  with an explicit 3-dimensional counterexample when a sub-block has size `≥ 2`.

## Source correspondence

* Section 2 (`Disco___1.tex:120-135`): `ProbCube`, `standardBorelSpace_unitInterval`,
  `standardBorelSpace_cube`.
* Section 3 (`Disco___1.tex:136-157`): `CoordPartition`, `CoordPartition.toFinpartition`,
  `CoordPartition.piEquiv`, `CoordPartition.blockProj`, `CoordPartition.blockMeasure`,
  `CoordPartition.blockJointMeasure`, `CoordPartition.blockProdMeasure`.
* Section 4 (`Disco___1.tex:159-189`): `cdfSummary`, `measurable_cdfSummary`,
  `CoordPartition.jointSummary`, `CoordPartition.skeleton`, `CoordPartition.skeletonInd`.
* Remark 4.1 (`Disco___1.tex:190-204`):
  `CoordPartition.map_eval_skeleton`, `CoordPartition.toMeasure_map_eval_skeleton`.
* Section 4 bullet 3 (`Disco___1.tex:175-177`, formalized repair and counterexample):
  `cdfSummary_skeleton_finest_eq` (sharp repair for size-1 sub-blocks) and
  `exists_coarse_cdf_ne_aggregated_subblock_cdf` (counterexample for sub-block size `≥ 2`).

## Formalization notes

* Section 4 bullet 3 (`Disco___1.tex:175-177`) states that refining sub-blocks and aggregating
  their CDFs via the summary measure always equals the coarse block CDF by measure additivity.
  This holds when every sub-block has cardinality `1`, but fails when a sub-block has
  cardinality `≥ 2`; see `exists_coarse_cdf_ne_aggregated_subblock_cdf`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15006

open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal NNReal BigOperators

/-! ### Section 2: Bare probability measures on the unit cube -/

/-- The space $\mathcal{P}_n = \mathrm{Prob}(\mathbb{I}^n)$ of Borel probability measures on
`Fin n → unitInterval`. -/
@[nolint defsWithUnderscore]
abbrev ProbCube (n : ℕ) : Type := ProbabilityMeasure (Fin n → I)

/-- Every Borel probability measure on `Fin n → unitInterval` has finite measure and total mass `1`
coerced to `Measure`. -/
lemma probCube_coe_isProbability (n : ℕ) (μ : ProbCube n) :
    IsProbabilityMeasure (μ : Measure (Fin n → I)) :=
  μ.prop

/-- `unitInterval` is a standard Borel space (compact Polish subset of `ℝ`). -/
lemma standardBorelSpace_unitInterval : StandardBorelSpace I :=
  inferInstance

/-- `Fin n → unitInterval` is a standard Borel space. -/
lemma standardBorelSpace_cube (n : ℕ) : StandardBorelSpace (Fin n → I) :=
  inferInstance

/-! ### Section 3: Coordinate partitions and block projections -/

/-- An ordered coordinate partition $\mathcal{I} = (I_1, \dots, I_k)$ of `{0, ..., n - 1}` into `k`
nonempty pairwise disjoint blocks whose union is all of `Fin n`. -/
@[ext]
structure CoordPartition (n k : ℕ) where
  /-- The `j`-th coordinate block `I_j ⊆ Fin n`. -/
  blocks : Fin k → Finset (Fin n)
  /-- Every block is nonempty (`|I_j| ≥ 1`). -/
  nonempty : ∀ j, (blocks j).Nonempty
  /-- Distinct blocks are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun j₁ j₂ ↦ Disjoint (blocks j₁) (blocks j₂)
  /-- The blocks cover `Finset.univ : Finset (Fin n)`. -/
  cover : Finset.univ.biUnion blocks = Finset.univ

attribute [nolint defsWithUnderscore] CoordPartition.blocks

namespace CoordPartition

variable {n k : ℕ} (P : CoordPartition n k)

/-- The cardinality $m_j = |I_j|$ of the `j`-th block. -/
@[nolint defsWithUnderscore]
def blockSize (j : Fin k) : ℕ := (P.blocks j).card

/-- Definitional unfolding of `blockSize`. -/
theorem blockSize_def (j : Fin k) : P.blockSize j = (P.blocks j).card := by
  rfl

/-- Every block size is strictly positive. -/
theorem blockSize_pos (j : Fin k) : 0 < P.blockSize j :=
  (P.nonempty j).card_pos

/-- Every block size is positive as a `NeZero` instance. -/
instance instNeZeroBlockSize (j : Fin k) : NeZero (P.blockSize j) :=
  ⟨(P.blockSize_pos j).ne'⟩

/-- Two distinct block indices produce disjoint blocks. -/
theorem disjoint_blocks {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) : Disjoint (P.blocks j₁) (P.blocks j₂) :=
  P.pairwiseDisjoint h

/-- Every coordinate `i : Fin n` belongs to some block `P.blocks j`. -/
theorem exists_mem_blocks (i : Fin n) : ∃ j : Fin k, i ∈ P.blocks j := by
  have hi : i ∈ Finset.univ.biUnion P.blocks := by
    rw [P.cover]
    exact Finset.mem_univ i
  simpa [Finset.mem_biUnion] using hi

/-- Every coordinate `i : Fin n` belongs to a unique block index `j : Fin k`. -/
theorem existsUnique_mem_blocks (i : Fin n) : ∃! j : Fin k, i ∈ P.blocks j := by
  obtain ⟨j, hj⟩ := P.exists_mem_blocks i
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.1 (P.disjoint_blocks hne) hj' hj

/-- The block index containing coordinate `i : Fin n`. -/
@[nolint defsWithUnderscore]
def blockIndex (i : Fin n) : Fin k :=
  (P.exists_mem_blocks i).choose

/-- `i` belongs to `P.blocks (P.blockIndex i)`. -/
@[simp]
theorem mem_blocks_blockIndex (i : Fin n) : i ∈ P.blocks (P.blockIndex i) :=
  (P.exists_mem_blocks i).choose_spec

/-- `P.blockIndex i = j` iff `i ∈ P.blocks j`. -/
@[simp]
theorem blockIndex_eq_iff {i : Fin n} {j : Fin k} :
    P.blockIndex i = j ↔ i ∈ P.blocks j := by
  constructor
  · rintro rfl
    exact P.mem_blocks_blockIndex i
  · intro hj
    by_contra hne
    exact Finset.disjoint_left.1 (P.disjoint_blocks hne) (P.mem_blocks_blockIndex i) hj

/-- The blocks sum in cardinality to `n`: $\sum_{j=1}^k m_j = n$. -/
theorem sum_blockSize : ∑ j : Fin k, P.blockSize j = n := by
  have hcard : (Finset.univ.biUnion P.blocks).card = ∑ j : Fin k, (P.blocks j).card :=
    Finset.card_biUnion fun j₁ _ j₂ _ h ↦ P.disjoint_blocks h
  rw [P.cover, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [blockSize_def] using hcard.symm

/-- View `P` as a Mathlib `Finpartition (Finset.univ : Finset (Fin n))` by forgetting the
ordering of the blocks. -/
@[nolint defsWithUnderscore]
def toFinpartition : Finpartition (Finset.univ : Finset (Fin n)) where
  parts := Finset.univ.image P.blocks
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    rcases Finset.mem_image.1 ha with ⟨j₁, -, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨j₂, -, rfl⟩
    have hne : j₁ ≠ j₂ := fun h ↦ hab (by subst h; rfl)
    exact P.disjoint_blocks hne
  sup_parts := by
    rw [Finset.sup_image, Function.comp_def, Finset.sup_eq_biUnion]
    exact P.cover
  bot_notMem := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨j, -, hj⟩
    exact (P.nonempty j).ne_empty hj

/-- The map `j ↦ P.blocks j` is injective. -/
theorem blocks_injective : Function.Injective P.blocks := by
  intro j₁ j₂ h
  by_contra hne
  have hdisj := P.disjoint_blocks hne
  rw [h] at hdisj
  obtain ⟨i, hi⟩ := P.nonempty j₂
  exact Finset.disjoint_left.1 hdisj hi hi

/-- Increasing enumeration `Fin (P.blockSize j) ≃o P.blocks j` of the coordinates in block `j`. -/
@[nolint defsWithUnderscore]
def blockOrderIso (j : Fin k) : Fin (P.blockSize j) ≃o P.blocks j :=
  (P.blocks j).orderIsoOfFin rfl

/-- The coordinate index in `Fin n` at rank `r` inside block `j`. -/
@[nolint defsWithUnderscore]
def coordAt (j : Fin k) (r : Fin (P.blockSize j)) : Fin n :=
  (P.blockOrderIso j r).1

/-- `P.coordAt j r` belongs to `P.blocks j`. -/
@[simp]
theorem coordAt_mem (j : Fin k) (r : Fin (P.blockSize j)) : P.coordAt j r ∈ P.blocks j :=
  (P.blockOrderIso j r).2

/-- `P.blockIndex (P.coordAt j r) = j`. -/
@[simp]
theorem blockIndex_coordAt (j : Fin k) (r : Fin (P.blockSize j)) :
    P.blockIndex (P.coordAt j r) = j :=
  P.blockIndex_eq_iff.2 (P.coordAt_mem j r)

/-- For `i : Fin n`, its rank inside `P.blocks (P.blockIndex i)`. -/
@[nolint defsWithUnderscore]
def rankOf (i : Fin n) : Fin (P.blockSize (P.blockIndex i)) :=
  (P.blockOrderIso (P.blockIndex i)).symm ⟨i, P.mem_blocks_blockIndex i⟩

/-- Canonical equivalence `Fin n ≃ (j : Fin k) × Fin (P.blockSize j)` induced by the ordered
partition `P`. -/
@[nolint defsWithUnderscore]
def coordEquiv : Fin n ≃ (j : Fin k) × Fin (P.blockSize j) where
  toFun i := ⟨P.blockIndex i, P.rankOf i⟩
  invFun p := P.coordAt p.1 p.2
  left_inv i := by
    change ((P.blockOrderIso (P.blockIndex i))
      ((P.blockOrderIso (P.blockIndex i)).symm ⟨i, P.mem_blocks_blockIndex i⟩)).1 = i
    simp
  right_inv p := by
    rcases p with ⟨j, r⟩
    refine Sigma.ext (P.blockIndex_coordAt j r) ?_
    have h : ∀ j' (_ : j' = j) hmem,
        HEq ((P.blockOrderIso j').symm ⟨(P.blockOrderIso j r).1, hmem⟩) r := by
      rintro j' rfl hmem
      exact heq_of_eq (by simp)
    exact h _ (P.blockIndex_coordAt j r) _

@[simp]
theorem coordEquiv_apply_fst (i : Fin n) : (P.coordEquiv i).1 = P.blockIndex i := by
  rfl

@[simp]
theorem coordEquiv_symm_apply (p : (j : Fin k) × Fin (P.blockSize j)) :
    P.coordEquiv.symm p = P.coordAt p.1 p.2 := by
  rfl

/-- The coordinate projection $\pi_{I_j} : \mathbb{I}^n \to \mathbb{I}^{m_j}$ onto the `j`-th
block in increasing coordinate order. -/
@[nolint defsWithUnderscore]
def blockProj (j : Fin k) (u : Fin n → I) : Fin (P.blockSize j) → I :=
  fun r ↦ u (P.coordAt j r)

/-- Unfolding `blockProj` coordinatewise. -/
@[simp]
theorem blockProj_apply (j : Fin k) (u : Fin n → I) (r : Fin (P.blockSize j)) :
    P.blockProj j u r = u (P.coordAt j r) := by
  rfl

/-- `blockProj j` is continuous. -/
@[continuity, fun_prop]
theorem continuous_blockProj (j : Fin k) : Continuous (P.blockProj j) :=
  continuous_pi fun r ↦ continuous_apply (P.coordAt j r)

/-- `blockProj j` is measurable. -/
@[fun_prop]
theorem measurable_blockProj (j : Fin k) : Measurable (P.blockProj j) :=
  (P.continuous_blockProj j).measurable

/-- The block-reordering equivalence
$\pi_{\mathcal{I}} : \mathbb{I}^n \simeq^m \prod_{j=1}^k \mathbb{I}^{m_j}$. -/
@[nolint defsWithUnderscore]
def piEquiv :
    (Fin n → I) ≃ᵐ (∀ j : Fin k, Fin (P.blockSize j) → I) where
  toFun u j := P.blockProj j u
  invFun v i := v (P.blockIndex i) (P.rankOf i)
  left_inv u := by
    funext i
    exact congrArg u (P.coordEquiv.left_inv i)
  right_inv v := by
    funext j r
    exact congrArg (fun x : (j' : Fin k) × Fin (P.blockSize j') ↦ v x.1 x.2)
      (P.coordEquiv.right_inv ⟨j, r⟩)
  measurable_toFun := measurable_pi_iff.2 fun j ↦ P.measurable_blockProj j
  measurable_invFun := measurable_pi_iff.2 fun i ↦
    (measurable_pi_apply (P.rankOf i)).comp (measurable_pi_apply (P.blockIndex i))

@[simp]
theorem piEquiv_apply (u : Fin n → I) (j : Fin k) : P.piEquiv u j = P.blockProj j u := by
  rfl

@[simp]
theorem piEquiv_symm_apply (v : ∀ j : Fin k, Fin (P.blockSize j) → I) (i : Fin n) :
    P.piEquiv.symm v i = v (P.blockIndex i) (P.rankOf i) := by
  rfl

@[simp]
theorem blockProj_piEquiv_symm (v : ∀ j : Fin k, Fin (P.blockSize j) → I) (j : Fin k) :
    P.blockProj j (P.piEquiv.symm v) = v j := by
  funext r
  exact congrArg (fun f ↦ f j r) (P.piEquiv.apply_symm_apply v)

/-- The `j`-th block marginal measure $\mu_j = (\pi_{I_j})_* \mu \in \mathcal{P}_{m_j}$. -/
@[nolint defsWithUnderscore]
def blockMeasure (μ : ProbCube n) (j : Fin k) : ProbCube (P.blockSize j) :=
  μ.map (P.blockProj j)

/-- Unfolding `blockMeasure`. -/
theorem blockMeasure_def (μ : ProbCube n) (j : Fin k) :
    P.blockMeasure μ j = μ.map (P.blockProj j) := by
  rfl

@[simp]
theorem toMeasure_blockMeasure (μ : ProbCube n) (j : Fin k) :
    (P.blockMeasure μ j : Measure (Fin (P.blockSize j) → I)) =
      (μ : Measure (Fin n → I)).map (P.blockProj j) := by
  rfl

/-- The block-wise joint measure $\mu_{\mathcal{I}} = (\pi_{\mathcal{I}})_* \mu$. -/
@[nolint defsWithUnderscore]
def blockJointMeasure (μ : ProbCube n) :
    ProbabilityMeasure (∀ j : Fin k, Fin (P.blockSize j) → I) :=
  μ.map P.piEquiv

/-- Unfolding `blockJointMeasure`. -/
theorem blockJointMeasure_def (μ : ProbCube n) :
    P.blockJointMeasure μ = μ.map P.piEquiv := by
  rfl

@[simp]
theorem toMeasure_blockJointMeasure (μ : ProbCube n) :
    (P.blockJointMeasure μ : Measure (∀ j : Fin k, Fin (P.blockSize j) → I)) =
      (μ : Measure (Fin n → I)).map P.piEquiv := by
  rfl

/-- Evaluating the `j`-th block coordinate of `blockJointMeasure μ` recovers `blockMeasure μ j`. -/
theorem blockJointMeasure_map_eval (μ : ProbCube n) (j : Fin k) :
    ((P.blockJointMeasure μ : Measure (∀ i : Fin k, Fin (P.blockSize i) → I)).map
      (Function.eval j)) =
      (P.blockMeasure μ j : Measure (Fin (P.blockSize j) → I)) := by
  rw [toMeasure_blockJointMeasure, Measure.map_map (measurable_pi_apply j) P.piEquiv.measurable]
  rfl

/-- Assemble block measures $(\nu_1, \dots, \nu_k)$ into their product measure
$\bigotimes_{j=1}^k \nu_j \in \mathcal{P}_n$ via $\pi_{\mathcal{I}}^{-1}$. -/
@[nolint defsWithUnderscore]
def blockProdMeasure (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) : ProbCube n :=
  (ProbabilityMeasure.pi ν).map P.piEquiv.symm

/-- Unfolding `blockProdMeasure`. -/
theorem blockProdMeasure_def (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    P.blockProdMeasure ν = (ProbabilityMeasure.pi ν).map P.piEquiv.symm := by
  rfl

@[simp]
theorem toMeasure_blockProdMeasure (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    (P.blockProdMeasure ν : Measure (Fin n → I)) =
      (Measure.pi fun j ↦ (ν j : Measure (Fin (P.blockSize j) → I))).map P.piEquiv.symm := by
  rfl

/-- The `j`-th block marginal of `P.blockProdMeasure ν` is `ν j`. -/
@[simp]
theorem blockMeasure_blockProdMeasure (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) (j : Fin k) :
    P.blockMeasure (P.blockProdMeasure ν) j = ν j := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_blockMeasure, toMeasure_blockProdMeasure,
    Measure.map_map (P.measurable_blockProj j) P.piEquiv.symm.measurable]
  have hcomp : P.blockProj j ∘ P.piEquiv.symm = Function.eval j := by
    funext v r
    exact congrArg (fun f ↦ f r) (P.blockProj_piEquiv_symm v j)
  rw [hcomp]
  exact (measurePreserving_eval
    (fun j ↦ (ν j : Measure (Fin (P.blockSize j) → I))) j).map_eq

/-- The block-independent reference measure $\mu_1 \otimes \cdots \otimes \mu_k \in \mathcal{P}_n$
formed from the block marginals of `μ`. -/
@[nolint defsWithUnderscore]
def indepMeasure (μ : ProbCube n) : ProbCube n :=
  P.blockProdMeasure (P.blockMeasure μ)

/-- Unfolding `indepMeasure`. -/
theorem indepMeasure_def (μ : ProbCube n) :
    P.indepMeasure μ = P.blockProdMeasure (P.blockMeasure μ) := by
  rfl

@[simp]
theorem blockMeasure_indepMeasure (μ : ProbCube n) (j : Fin k) :
    P.blockMeasure (P.indepMeasure μ) j = P.blockMeasure μ j :=
  P.blockMeasure_blockProdMeasure (P.blockMeasure μ) j

end CoordPartition

/-! ### Canonical partitions: 1-block (indiscrete) and finest (singletons) -/

namespace CoordPartition

/-- The trivial 1-block partition $\mathcal{I}_{\mathrm{top}} = (\{0,\dots,n-1\})$ for `n ≥ 1`. -/
@[nolint defsWithUnderscore]
def indiscrete {n : ℕ} (hn : 0 < n) : CoordPartition n 1 where
  blocks _ := Finset.univ
  nonempty _ := Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hn)
  pairwiseDisjoint j₁ j₂ h := (h (Subsingleton.elim j₁ j₂)).elim
  cover := by simp

@[simp]
theorem indiscrete_blocks {n : ℕ} (hn : 0 < n) (j : Fin 1) :
    (indiscrete hn).blocks j = Finset.univ := by
  rfl

@[simp]
theorem indiscrete_blockSize {n : ℕ} (hn : 0 < n) (j : Fin 1) :
    (indiscrete hn).blockSize j = n := by
  simp [blockSize]

/-- The finest partition $\mathcal{I}_{\mathrm{bot}} = (\{0\}, \dots, \{n-1\})$ into `n` singleton
blocks. -/
@[nolint defsWithUnderscore]
def finest (n : ℕ) : CoordPartition n n where
  blocks i := {i}
  nonempty i := Finset.singleton_nonempty i
  pairwiseDisjoint _ _ h := Finset.disjoint_singleton.2 h
  cover := by
    ext i
    simp

@[simp]
theorem finest_blocks (n : ℕ) (i : Fin n) : (finest n).blocks i = {i} := by
  rfl

@[simp]
theorem finest_blockSize (n : ℕ) (i : Fin n) : (finest n).blockSize i = 1 := by
  simp [blockSize]

@[simp]
theorem finest_coordAt (n : ℕ) (i : Fin n) (r : Fin ((finest n).blockSize i)) :
    (finest n).coordAt i r = i := by
  have hmem := (finest n).coordAt_mem i r
  simpa using hmem

@[simp]
theorem finest_blockProj (n : ℕ) (i : Fin n) (u : Fin n → I) :
    (finest n).blockProj i u = fun _ ↦ u i := by
  ext r
  simp [blockProj]

end CoordPartition

/-! ### Section 4: Intrinsic block-wise joint CDF summaries -/

/-- The intrinsic joint cumulative distribution function
$\Psi(u) := \nu(\prod_{i} [0, u_i]) \in [0, 1]$ of a probability measure `ν : ProbCube m`. -/
@[nolint defsWithUnderscore]
def cdfSummary {m : ℕ} (ν : ProbCube m) (u : Fin m → I) : I :=
  ⟨((ν : Measure (Fin m → I)) (Set.Iic u)).toReal,
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩⟩

/-- Unfolding `cdfSummary` coerced to `ℝ`. -/
@[simp]
theorem coe_cdfSummary {m : ℕ} (ν : ProbCube m) (u : Fin m → I) :
    (cdfSummary ν u : ℝ) = ((ν : Measure (Fin m → I)) (Set.Iic u)).toReal := by
  rfl

/-- `cdfSummary ν u` in `ℝ≥0∞` equals `(ν : Measure _) (Set.Iic u)`. -/
theorem ofReal_coe_cdfSummary {m : ℕ} (ν : ProbCube m) (u : Fin m → I) :
    ENNReal.ofReal (cdfSummary ν u : ℝ) = (ν : Measure (Fin m → I)) (Set.Iic u) := by
  rw [coe_cdfSummary, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `cdfSummary ν` is monotone with respect to the pointwise order on `Fin m → I`. -/
theorem cdfSummary_monotone {m : ℕ} (ν : ProbCube m) : Monotone (cdfSummary ν) := by
  intro u v huv
  change ((ν : Measure (Fin m → I)) (Set.Iic u)).toReal ≤
    ((ν : Measure (Fin m → I)) (Set.Iic v)).toReal
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 huv))

/-- The dyadic ceiling index `⌊2^n * x⌋₊` used to outer-approximate `Set.Iic u` from above. -/
private def dyadicIdx (n : ℕ) (x : I) : ℕ :=
  Nat.floor ((2 : ℝ) ^ n * (x : ℝ))

private theorem measurable_dyadicIdx (n : ℕ) : Measurable (dyadicIdx n) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_subtype_coe)

private def dyadicUpper (n : ℕ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / (2 : ℝ) ^ n

private theorem le_dyadicUpper_dyadicIdx (n : ℕ) (x : I) :
    (x : ℝ) < dyadicUpper n (dyadicIdx n x) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicUpper, lt_div_iff₀ h2, dyadicIdx]
  simpa [mul_comm] using Nat.lt_floor_add_one ((2 : ℝ) ^ n * (x : ℝ))

private theorem dyadicUpper_dyadicIdx_le (n : ℕ) (x : I) :
    dyadicUpper n (dyadicIdx n x) ≤ (x : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl : (dyadicIdx n x : ℝ) ≤ (2 : ℝ) ^ n * (x : ℝ) :=
    Nat.floor_le (mul_nonneg h2.le x.2.1)
  rw [dyadicUpper, div_le_iff₀ h2]
  nlinarith [mul_inv_cancel₀ h2.ne']

private theorem dyadicUpper_dyadicIdx_antitone (x : I) :
    Antitone (fun n ↦ dyadicUpper n (dyadicIdx n x)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n * (x : ℝ) := mul_nonneg h2.le x.2.1
  have hk : (2 : ℝ) ^ n * (x : ℝ) < (dyadicIdx n x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2x : (2 : ℝ) ^ (n + 1) * (x : ℝ) < ((2 * dyadicIdx n x + 2 : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ']
    linarith
  have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (x : ℝ) := mul_nonneg (by positivity) x.2.1
  have hlt : dyadicIdx (n + 1) x < 2 * dyadicIdx n x + 2 :=
    (Nat.floor_lt h2nonneg).2 h2x
  have hle_nat : dyadicIdx (n + 1) x + 1 ≤ 2 * (dyadicIdx n x + 1) := by omega
  have hle_real : ((dyadicIdx (n + 1) x : ℝ) + 1) ≤ 2 * ((dyadicIdx n x : ℝ) + 1) := by
    exact_mod_cast hle_nat
  rw [dyadicUpper, dyadicUpper, pow_succ', div_le_div_iff₀ (by positivity) h2]
  nlinarith

/-- The joint CDF summary $\Psi : \mathbb{I}^m \to \mathbb{I}$ of any Borel probability measure
on $\mathbb{I}^m$ is Borel measurable. -/
@[fun_prop]
theorem measurable_cdfSummary {m : ℕ} (ν : ProbCube m) : Measurable (cdfSummary ν) := by
  refine Measurable.subtype_mk ?_
  let approxSet : ℕ → (Fin m → ℕ) → Set (Fin m → I) := fun n c ↦
    Set.univ.pi fun i ↦ { x : I | (x : ℝ) ≤ dyadicUpper n (c i) }
  have hmeas_approxSet : ∀ n c, MeasurableSet (approxSet n c) := fun n c ↦ by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    exact (measurable_subtype_coe measurableSet_Iic :
      MeasurableSet ((Subtype.val : I → ℝ) ⁻¹' Set.Iic (dyadicUpper n (c i))))
  let g : ℕ → (Fin m → I) → ℝ := fun n u ↦
    ((ν : Measure (Fin m → I)) (approxSet n (fun i ↦ dyadicIdx n (u i)))).toReal
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
    have hdisc : Measurable (fun c : Fin m → ℕ ↦
        ((ν : Measure (Fin m → I)) (approxSet n c)).toReal) :=
      measurable_of_countable (f := fun c : Fin m → ℕ ↦
        ((ν : Measure (Fin m → I)) (approxSet n c)).toReal)
    exact hdisc.comp
      (measurable_pi_iff.2 fun i ↦ (measurable_dyadicIdx n).comp (measurable_pi_apply i))
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.2 fun u ↦ ?_)
  have hanti : Antitone (fun n ↦ approxSet n (fun i ↦ dyadicIdx n (u i))) := by
    intro a b hab v hv i hi
    exact (hv i hi).trans (dyadicUpper_dyadicIdx_antitone (u i) hab)
  have hinter : (⋂ n, approxSet n (fun i ↦ dyadicIdx n (u i))) = Set.Iic u := by
    ext v
    simp only [Set.mem_iInter, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq,
      Set.mem_Iic, Pi.le_def, approxSet]
    constructor
    · intro hv i
      refine Subtype.coe_le_coe.1
        (le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (v i : ℝ)) (f := atTop))
          ?_ fun n ↦ hv n i)
      have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h0 : Tendsto (fun n : ℕ ↦ (u i : ℝ) + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 ((u i : ℝ) + 0)) :=
        tendsto_const_nhds.add hpow
      rw [add_zero] at h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Filter.Eventually.of_forall fun n ↦ (le_dyadicUpper_dyadicIdx n (u i)).le)
        (Filter.Eventually.of_forall fun n ↦ dyadicUpper_dyadicIdx_le n (u i))
    · intro hv n i
      exact (Subtype.coe_le_coe.2 (hv i)).trans (le_dyadicUpper_dyadicIdx n (u i)).le
  have htend_enn : Tendsto (fun n ↦ (ν : Measure (Fin m → I))
      (approxSet n (fun i ↦ dyadicIdx n (u i)))) atTop
      (𝓝 ((ν : Measure (Fin m → I)) (Set.Iic u))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas_approxSet n _).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn

namespace CoordPartition

variable {n k : ℕ} (P : CoordPartition n k)

/-- The dimension-reduction map
$\Pi_{\mathcal{I}} = \Psi_1 \times \cdots \times \Psi_k : \mathbb{I}^n \to \mathbb{I}^k$
associated with `μ ∈ ProbCube n`. -/
@[nolint defsWithUnderscore]
def jointSummary (μ : ProbCube n) (u : Fin n → I) : Fin k → I :=
  fun j ↦ cdfSummary (P.blockMeasure μ j) (P.blockProj j u)

@[simp]
theorem jointSummary_apply (μ : ProbCube n) (u : Fin n → I) (j : Fin k) :
    P.jointSummary μ u j = cdfSummary (P.blockMeasure μ j) (P.blockProj j u) := by
  rfl

/-- `P.jointSummary μ` is Borel measurable. -/
@[fun_prop]
theorem measurable_jointSummary (μ : ProbCube n) : Measurable (P.jointSummary μ) :=
  measurable_pi_iff.2 fun j ↦
    (measurable_cdfSummary (P.blockMeasure μ j)).comp (P.measurable_blockProj j)

/-- The skeleton measure $\Phi_k := (\Pi_{\mathcal{I}})_* \mu \in \mathcal{P}_k$. -/
@[nolint defsWithUnderscore]
def skeleton (μ : ProbCube n) : ProbCube k :=
  μ.map (P.jointSummary μ)

/-- Unfolding `skeleton`. -/
theorem skeleton_def (μ : ProbCube n) :
    P.skeleton μ = μ.map (P.jointSummary μ) := by
  rfl

@[simp]
theorem toMeasure_skeleton (μ : ProbCube n) :
    (P.skeleton μ : Measure (Fin k → I)) =
      (μ : Measure (Fin n → I)).map (P.jointSummary μ) := by
  rfl

/-- The independent product $\Phi_k^{\mathrm{ind}} := \bigotimes_{j=1}^k (\Psi_j)_* \mu_j \in
\mathcal{P}_k$ of the 1D block summary measures. -/
@[nolint defsWithUnderscore]
def skeletonInd (μ : ProbCube n) : ProbCube k :=
  ProbabilityMeasure.pi fun j ↦
    (P.blockMeasure μ j).map (cdfSummary (P.blockMeasure μ j))

/-- Unfolding `skeletonInd`. -/
theorem skeletonInd_def (μ : ProbCube n) :
    P.skeletonInd μ =
      ProbabilityMeasure.pi fun j ↦
        (P.blockMeasure μ j).map (cdfSummary (P.blockMeasure μ j)) := by
  rfl

@[simp]
theorem toMeasure_skeletonInd (μ : ProbCube n) :
    (P.skeletonInd μ : Measure (Fin k → I)) =
      Measure.pi fun j ↦
        (P.blockMeasure μ j : Measure (Fin (P.blockSize j) → I)).map
          (cdfSummary (P.blockMeasure μ j)) := by
  rfl

/-! ### Remark 4.1: marginal agreement with block CDF pushforwards -/

/-- **Compatibility** (Remark 4.1, `Disco___1.tex:190-204`): for every `μ ∈ ProbCube n`
and block index `j : Fin k`, the `j`-th coordinate marginal of the skeleton $\Phi_k$ coincides with
the CDF-summary pushforward $(\Psi_j)_* \mu_j$. -/
theorem map_eval_skeleton (μ : ProbCube n) (j : Fin k) :
    (P.skeleton μ).map (Function.eval j) =
      (P.blockMeasure μ j).map (cdfSummary (P.blockMeasure μ j)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_skeleton, ProbabilityMeasure.toMeasure_map,
    toMeasure_blockMeasure, Measure.map_map (measurable_pi_apply j) (P.measurable_jointSummary μ),
    Measure.map_map (measurable_cdfSummary _) (P.measurable_blockProj j)]
  rfl

/-- Measure-level version of `map_eval_skeleton`. -/
theorem toMeasure_map_eval_skeleton (μ : ProbCube n) (j : Fin k) :
    ((P.skeleton μ : Measure (Fin k → I)).map (Function.eval j)) =
      (P.blockMeasure μ j : Measure (Fin (P.blockSize j) → I)).map
        (cdfSummary (P.blockMeasure μ j)) := by
  exact congrArg ProbabilityMeasure.toMeasure (P.map_eval_skeleton μ j)

/-- Evaluating `blockMeasure` on `indepMeasure` leaves `skeletonInd` unchanged. -/
@[simp]
theorem skeletonInd_indepMeasure (μ : ProbCube n) :
    P.skeletonInd (P.indepMeasure μ) = P.skeletonInd μ := by
  simp [skeletonInd_def]

/-- For the block-independent product measure $\mu_1 \otimes \cdots \otimes \mu_k$, the skeleton
equals $\Phi_k^{\mathrm{ind}}$. -/
@[simp]
theorem skeleton_indepMeasure (μ : ProbCube n) :
    P.skeleton (P.indepMeasure μ) = P.skeletonInd μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_skeleton, toMeasure_skeletonInd, indepMeasure_def, toMeasure_blockProdMeasure,
    Measure.map_map (P.measurable_jointSummary _) P.piEquiv.symm.measurable]
  have hcomp : P.jointSummary (P.blockProdMeasure (P.blockMeasure μ)) ∘ P.piEquiv.symm =
      fun v j ↦ cdfSummary (P.blockMeasure μ j) (v j) := by
    funext v j
    simp [jointSummary, ← indepMeasure_def]
  rw [hcomp]
  exact Measure.pi_map_pi fun j ↦ (measurable_cdfSummary (P.blockMeasure μ j)).aemeasurable

end CoordPartition

/-! ### Section 4 bullet 3: 1D sub-block CDF aggregation and size-≥-2 counterexample -/

/-- For a finite family of 1D coordinates (a partition into blocks of size `1`), a single coordinate
value has zero `ν`-excess above `u j` with the same marginal CDF value. -/
private theorem measure_excess_cdf_eq_zero {k : ℕ} (ν : ProbCube k) (j : Fin k) (u : Fin k → I) :
    (ν : Measure (Fin k → I)) { v : Fin k → I |
      u j < v j ∧
        cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ v j) ≤
          cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ u j) } = 0 := by
  let S : Set I := { x : I | u j < x ∧
    cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ x) ≤
      cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ u j) }
  have hpre : { v : Fin k → I | u j < v j ∧
      cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ v j) ≤
        cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ u j) } =
      (fun v ↦ v j) ⁻¹' S := rfl
  rw [hpre]
  let νj : Measure I := (ν : Measure (Fin k → I)).map (fun v ↦ v j)
  have hνj_cdf : ∀ x : I, (cdfSummary ((CoordPartition.finest k).blockMeasure ν j)
      (fun _ ↦ x) : ℝ) = (νj (Set.Iic x)).toReal := fun x ↦ by
    rw [coe_cdfSummary]
    congr 1
    rw [CoordPartition.toMeasure_blockMeasure,
      Measure.map_apply ((CoordPartition.finest k).measurable_blockProj j) measurableSet_Iic,
      Measure.map_apply (measurable_pi_apply j) measurableSet_Iic]
    congr 1
    ext v
    simp [Set.Iic, Pi.le_def]
  have hS_eq : S = { x : I | u j < x ∧ νj (Set.Iic x) ≤ νj (Set.Iic (u j)) } := by
    ext x
    simp only [S, Set.mem_ofPred_eq, ← Subtype.coe_le_coe, hνj_cdf]
    rw [ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  have hIoc_null : ∀ x : I, x ∈ S →
      (ν : Measure (Fin k → I)) ((fun v ↦ v j) ⁻¹' Set.Ioc (u j) x) = 0 :=
    fun x hx ↦ by
      have hx' : u j < x ∧ νj (Set.Iic x) ≤ νj (Set.Iic (u j)) := by
        simpa [hS_eq] using hx
      rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Ioc]
      change νj (Set.Ioc (u j) x) = 0
      have hsub : Set.Iic (u j) ⊆ Set.Iic x := Set.Iic_subset_Iic.2 hx'.1.le
      have hdiff : Set.Ioc (u j) x = Set.Iic x \ Set.Iic (u j) := by
        ext y; simp [Set.Ioc, Set.Iic, not_le]; tauto
      rw [hdiff, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_eq_zero_iff_le.2 hx'.2
  rcases Set.eq_empty_or_nonempty S with hempty | hne
  · simp [hempty]
  · let s : I := sSup S
    by_cases hs_mem : s ∈ S
    · have hsub : (fun v : Fin k → I ↦ v j) ⁻¹' S ⊆ (fun v ↦ v j) ⁻¹' Set.Ioc (u j) s := by
        intro v hv
        have hv' : u j < v j ∧ νj (Set.Iic (v j)) ≤ νj (Set.Iic (u j)) := by
          simpa [hS_eq] using hv
        exact ⟨hv'.1, le_sSup hv⟩
      exact measure_mono_null hsub (hIoc_null s hs_mem)
    · have hc := exists_seq_tendsto_sSup hne (OrderTop.bddAbove _)
      rcases hc with ⟨c, -, hc_tend, hc_mem⟩
      have hsub : (fun v : Fin k → I ↦ v j) ⁻¹' S ⊆
          ⋃ n, (fun v : Fin k → I ↦ v j) ⁻¹' Set.Ioc (u j) (c n) := by
        intro v hv
        have hv' : u j < v j ∧ νj (Set.Iic (v j)) ≤ νj (Set.Iic (u j)) := by
          simpa [hS_eq] using hv
        have hvlt : v j < s := lt_of_le_of_ne (le_sSup hv) fun h ↦ hs_mem (h ▸ hv)
        obtain ⟨n, hn⟩ := (hc_tend.eventually (Ioi_mem_nhds hvlt)).exists
        exact Set.mem_iUnion.2 ⟨n, hv'.1, hn.le⟩
      exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hIoc_null (c n) (hc_mem n))

/-- **Sharp repair for §4 bullet 3** (`Disco___1.tex:175-177`): when all sub-blocks have
cardinality `1` (the finest partition $\mathcal{I}_{\mathrm{bot}}$), evaluating the skeleton's
joint CDF at the 1D marginal CDFs $(\Psi_1(u_1), \dots, \Psi_k(u_k))$ recovers the coarse joint
CDF $\Psi(u)$ identically for all `ν ∈ ProbCube k` and `u : Fin k → I`. -/
theorem cdfSummary_skeleton_finest_eq {k : ℕ} (ν : ProbCube k) (u : Fin k → I) :
    cdfSummary ((CoordPartition.finest k).skeleton ν)
      ((CoordPartition.finest k).jointSummary ν u) = cdfSummary ν u := by
  ext1
  simp only [coe_cdfSummary]
  congr 1
  rw [CoordPartition.toMeasure_skeleton,
    Measure.map_apply ((CoordPartition.finest k).measurable_jointSummary ν) measurableSet_Iic]
  set A : Set (Fin k → I) := Set.Iic u
  set B : Set (Fin k → I) := (CoordPartition.finest k).jointSummary ν ⁻¹'
    Set.Iic ((CoordPartition.finest k).jointSummary ν u)
  have hAB : A ⊆ B := fun v hv j ↦ by
    simp only [CoordPartition.jointSummary_apply, CoordPartition.finest_blockProj]
    exact cdfSummary_monotone _ fun _ ↦ hv j
  have hdiff : B \ A ⊆ ⋃ j : Fin k, { v : Fin k → I |
      u j < v j ∧
        cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ v j) ≤
          cdfSummary ((CoordPartition.finest k).blockMeasure ν j) (fun _ ↦ u j) } := by
    intro v ⟨hvB, hvA⟩
    rw [Set.mem_Iic, Pi.le_def] at hvA
    push Not at hvA
    rcases hvA with ⟨j, hj⟩
    have hvBj := hvB j
    simp only [CoordPartition.jointSummary_apply, CoordPartition.finest_blockProj] at hvBj
    exact Set.mem_iUnion.2 ⟨j, hj, hvBj⟩
  have hnull : (ν : Measure (Fin k → I)) (B \ A) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null fun j ↦ measure_excess_cdf_eq_zero ν j u)
  refine le_antisymm ?_ (measure_mono hAB)
  calc (ν : Measure (Fin k → I)) B
      = (ν : Measure (Fin k → I)) (A ∪ (B \ A)) := by rw [Set.union_sdiff_cancel hAB]
    _ ≤ (ν : Measure (Fin k → I)) A + (ν : Measure (Fin k → I)) (B \ A) :=
        measure_union_le A (B \ A)
    _ = (ν : Measure (Fin k → I)) A := by rw [hnull, add_zero]

/-- **Counterexample to unqualified §4 bullet 3** (`Disco___1.tex:175-177`): when a sub-block
has cardinality `≥ 2`, refining into sub-blocks `(J₁ = {0, 1}, J₂ = {2})` on `Fin 3` and
aggregating sub-block CDFs via the summary skeleton $\Phi_2$ strictly exceeds the coarse 3D
joint CDF in general (`1 ≠ 1/2` for $\mu = \frac{1}{2}\delta_{(0,1,0)} +
\frac{1}{2}\delta_{(1,0,1)}$). -/
theorem exists_coarse_cdf_ne_aggregated_subblock_cdf :
    ∃ (μ : ProbCube 3) (J : CoordPartition 3 2) (u : Fin 3 → I),
      (J.blockSize 0 = 2 ∧ J.blockSize 1 = 1) ∧
      cdfSummary (J.skeleton μ) (J.jointSummary μ u) ≠ cdfSummary μ u := by
  let J : CoordPartition 3 2 :=
    { blocks := fun j ↦ if j = 0 then {0, 1} else {2}
      nonempty := fun j ↦ by fin_cases j <;> simp
      pairwiseDisjoint := by
        intro j₁ j₂ h
        fin_cases j₁ <;> fin_cases j₂
        · exact (h rfl).elim
        · decide
        · decide
        · exact (h rfl).elim
      cover := by decide }
  let p₀ : Fin 3 → I := ![0, 1, 0]
  let p₁ : Fin 3 → I := ![1, 0, 1]
  let μm : Measure (Fin 3 → I) :=
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac p₀ + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac p₁
  have hμ_prob : IsProbabilityMeasure μm := ⟨by simp [μm, ENNReal.inv_two_add_inv_two]⟩
  let μ : ProbCube 3 := ⟨μm, hμ_prob⟩
  let u : Fin 3 → I := ![0, 1, 1]
  have hcard0 : J.blockSize 0 = 2 := by
    rw [CoordPartition.blockSize_def]; decide
  have hcard1 : J.blockSize 1 = 1 := by
    rw [CoordPartition.blockSize_def]; decide
  refine ⟨μ, J, u, ⟨hcard0, hcard1⟩, ?_⟩
  have hle_p₀ : p₀ ≤ u := by intro i; fin_cases i <;> simp [p₀, u]
  have hnle_p₁ : ¬ p₁ ≤ u := by
    intro h
    have h0 := h 0
    simp [p₁, u] at h0
  have hcoarse : (cdfSummary μ u : ℝ) = 1 / 2 := by
    rw [coe_cdfSummary]
    have hm : μm (Set.Iic u) = (2 : ℝ≥0∞)⁻¹ := by
      simp [μm, Measure.dirac_apply' _ measurableSet_Iic, Set.mem_Iic, hle_p₀, hnle_p₁]
    change (μm (Set.Iic u)).toReal = 1 / 2
    rw [hm, ENNReal.toReal_inv]
    norm_num
  have hord00 : (J.blockOrderIso 0 ⟨0, by omega⟩).1 = 0 ∧
      (J.blockOrderIso 0 ⟨1, by omega⟩).1 = 1 := by
    have hlt : (J.blockOrderIso 0 ⟨0, by omega⟩).1 < (J.blockOrderIso 0 ⟨1, by omega⟩).1 :=
      (J.blockOrderIso 0).strictMono (Fin.mk_lt_mk.2 zero_lt_one)
    have hmem0 : (J.blockOrderIso 0 ⟨0, by omega⟩).1 ∈ ({0, 1} : Finset (Fin 3)) := by
      simp [J]
    have hmem1 : (J.blockOrderIso 0 ⟨1, by omega⟩).1 ∈ ({0, 1} : Finset (Fin 3)) := by
      simp [J]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim
    · exact ⟨h0, h1⟩
    · rw [h0, h1] at hlt; exact absurd hlt (by decide)
    · rw [h0, h1] at hlt; exact (lt_irrefl _ hlt).elim
  have hord10 : (J.blockOrderIso 1 ⟨0, by omega⟩).1 = 2 := by
    have hmem : (J.blockOrderIso 1 ⟨0, by omega⟩).1 ∈ ({2} : Finset (Fin 3)) := by
      simp [J]
    exact Finset.mem_singleton.1 hmem
  have hblock0 : ∀ v : Fin 3 → I,
      J.blockProj 0 v ⟨0, by omega⟩ = v 0 ∧ J.blockProj 0 v ⟨1, by omega⟩ = v 1 := fun v ↦
    ⟨by change v (J.blockOrderIso 0 ⟨0, by omega⟩).1 = v 0; rw [hord00.1],
     by change v (J.blockOrderIso 0 ⟨1, by omega⟩).1 = v 1; rw [hord00.2]⟩
  have hblock1 : ∀ v : Fin 3 → I, J.blockProj 1 v ⟨0, by omega⟩ = v 2 := fun v ↦ by
    change v (J.blockOrderIso 1 ⟨0, by omega⟩).1 = v 2; rw [hord10]
  have h0_p₀_le_u : J.blockProj 0 p₀ ≤ J.blockProj 0 u := fun r ↦ by
    have hr : r.1 = 0 ∨ r.1 = 1 := by omega
    rcases hr with hr | hr
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr
      rw [hr', (hblock0 p₀).1, (hblock0 u).1]; simp [p₀, u]
    · have hr' : r = ⟨1, by omega⟩ := Fin.ext hr
      rw [hr', (hblock0 p₀).2, (hblock0 u).2]; simp [p₀, u]
  have h0_p₁_not_p₀ : ¬ J.blockProj 0 p₁ ≤ J.blockProj 0 p₀ := fun h ↦ by
    have h0 := h ⟨0, by omega⟩
    rw [(hblock0 p₁).1, (hblock0 p₀).1] at h0
    simp [p₁, p₀] at h0
  have h0_p₀_not_p₁ : ¬ J.blockProj 0 p₀ ≤ J.blockProj 0 p₁ := fun h ↦ by
    have h1 := h ⟨1, by omega⟩
    rw [(hblock0 p₀).2, (hblock0 p₁).2] at h1
    simp [p₀, p₁] at h1
  have h0_p₁_not_u : ¬ J.blockProj 0 p₁ ≤ J.blockProj 0 u := fun h ↦ by
    have h0 := h ⟨0, by omega⟩
    rw [(hblock0 p₁).1, (hblock0 u).1] at h0
    simp [p₁, u] at h0
  have h1_p₀_le_u : J.blockProj 1 p₀ ≤ J.blockProj 1 u := fun r ↦ by
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hr, hblock1 p₀, hblock1 u]; simp [p₀, u]
  have h1_p₁_le_u : J.blockProj 1 p₁ ≤ J.blockProj 1 u := fun r ↦ by
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hr, hblock1 p₁, hblock1 u]; simp [p₁, u]
  have hcdf0_p₀ : (cdfSummary (J.blockMeasure μ 0) (J.blockProj 0 p₀) : ℝ) =
      (cdfSummary (J.blockMeasure μ 0) (J.blockProj 0 u) : ℝ) := by
    simp only [coe_cdfSummary, CoordPartition.toMeasure_blockMeasure]
    congr 1
    rw [Measure.map_apply (J.measurable_blockProj 0) measurableSet_Iic,
      Measure.map_apply (J.measurable_blockProj 0) measurableSet_Iic]
    change μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 p₀)) =
      μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 u))
    have h_p₀ : μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 p₀)) = (2 : ℝ≥0∞)⁻¹ := by
      simp [μm, Measure.dirac_apply' _ ((J.measurable_blockProj 0) measurableSet_Iic),
        Set.mem_preimage, Set.mem_Iic, h0_p₁_not_p₀]
    have h_u : μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 u)) = (2 : ℝ≥0∞)⁻¹ := by
      simp [μm, Measure.dirac_apply' _ ((J.measurable_blockProj 0) measurableSet_Iic),
        Set.mem_preimage, Set.mem_Iic, h0_p₀_le_u, h0_p₁_not_u]
    rw [h_p₀, h_u]
  have hcdf0_p₁ : (cdfSummary (J.blockMeasure μ 0) (J.blockProj 0 p₁) : ℝ) =
      (cdfSummary (J.blockMeasure μ 0) (J.blockProj 0 u) : ℝ) := by
    simp only [coe_cdfSummary, CoordPartition.toMeasure_blockMeasure]
    congr 1
    rw [Measure.map_apply (J.measurable_blockProj 0) measurableSet_Iic,
      Measure.map_apply (J.measurable_blockProj 0) measurableSet_Iic]
    change μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 p₁)) =
      μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 u))
    have h_p₁ : μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 p₁)) = (2 : ℝ≥0∞)⁻¹ := by
      simp [μm, Measure.dirac_apply' _ ((J.measurable_blockProj 0) measurableSet_Iic),
        Set.mem_preimage, Set.mem_Iic, h0_p₀_not_p₁]
    have h_u : μm (J.blockProj 0 ⁻¹' Set.Iic (J.blockProj 0 u)) = (2 : ℝ≥0∞)⁻¹ := by
      simp [μm, Measure.dirac_apply' _ ((J.measurable_blockProj 0) measurableSet_Iic),
        Set.mem_preimage, Set.mem_Iic, h0_p₀_le_u, h0_p₁_not_u]
    rw [h_p₁, h_u]
  have hjs_p₀ : J.jointSummary μ p₀ ≤ J.jointSummary μ u := fun j ↦ by
    fin_cases j
    · exact Subtype.coe_le_coe.1 hcdf0_p₀.le
    · exact cdfSummary_monotone _ h1_p₀_le_u
  have hjs_p₁ : J.jointSummary μ p₁ ≤ J.jointSummary μ u := fun j ↦ by
    fin_cases j
    · exact Subtype.coe_le_coe.1 hcdf0_p₁.le
    · exact cdfSummary_monotone _ h1_p₁_le_u
  have hagg : (cdfSummary (J.skeleton μ) (J.jointSummary μ u) : ℝ) = 1 := by
    rw [coe_cdfSummary, CoordPartition.toMeasure_skeleton,
      Measure.map_apply (J.measurable_jointSummary μ) measurableSet_Iic]
    change (μm (J.jointSummary μ ⁻¹' Set.Iic (J.jointSummary μ u))).toReal = 1
    have hfull : μm (J.jointSummary μ ⁻¹' Set.Iic (J.jointSummary μ u)) = 1 := by
      simp [μm, Measure.dirac_apply' _ ((J.measurable_jointSummary μ) measurableSet_Iic),
        Set.mem_preimage, Set.mem_Iic, hjs_p₀, hjs_p₁, ENNReal.inv_two_add_inv_two]
    rw [hfull, ENNReal.toReal_one]
  intro heq
  have hval := congrArg Subtype.val heq
  rw [hagg, hcoarse] at hval
  norm_num at hval

end Papers.arxiv_2610_15006
