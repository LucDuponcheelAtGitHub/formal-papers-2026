module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh,
   "Furtherness in finite topological spaces", arXiv:2603.18580,
   https://arxiv.org/abs/2603.18580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18580.Furtherness
public import PaperLib.Topology.UniformSpace.Premetric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Topologies Induced by Furtherness and Furtherness Matrices

This module formalizes Section 3 of Akhilesh Badra and Hemant Kumar Singh,
*"Furtherness in finite topological spaces"*, `arXiv:2603.18580`.

On a finite topological space $X$, the forward open balls $B^+(x, n) = \{y \in X \mid
\Psi(x, y) < n\}$ form a basis for the underlying topology of $X$, while the backward open balls
$B^-(x, n) = \{y \in X \mid \Psi(y, x) < n\}$ form a basis for the opposite topology
`oppositeTopology X`, whose open sets are the closed sets of $X$. The symmetrized furtherness
$\overline{\Psi}(x, y) = \max(\Psi(x, y), \Psi(y, x))$ is a pseudometric whose open balls generate
the join topology `‹TopologicalSpace X› ⊓ oppositeTopology X` (in Mathlib's lattice order on
topologies, the coarsest topology finer than both `‹TopologicalSpace X›` and `oppositeTopology X`),
which becomes a discrete metric topology when $X$ is $T_0$. The furtherness matrix
$\Psi(X)_{x,y} = \Psi(x, y)$ encodes $T_0$ separation (via distinctness of rows or columns),
minimal open sets, closures of singletons, extremal elements, contractibility via zero rows or
columns, and uniform upper bounds by row zero counts.

## Main declarations

- `Papers.arxiv_2603_18580.forwardBall`, `Papers.arxiv_2603_18580.backwardBall`: forward and
  backward open balls of integer radius $n$, with minimal-open-set and closure identifications at
  radius $1$ (`forwardBall_one_eq_nhdsKer`, `backwardBall_one_eq_closure_singleton`) and basis /
  topology-generation theorems (`generateFrom_forwardBalls_eq`,
  `generateFrom_backwardBalls_eq_opposite`).
- `Papers.arxiv_2603_18580.oppositeTopology`: the opposite topology on an Alexandrov-discrete
  space whose open sets are the closed sets of the original topology.
- `Papers.arxiv_2603_18580.symmFurthernessNat`, `Papers.arxiv_2603_18580.symmFurtherness`,
  `Papers.arxiv_2603_18580.symmBall`: symmetrized furtherness, pseudometric verification
  (`isPseudometric_symmFurtherness`), join topology generation (`generateFrom_symmBalls_eq_inf`,
  `weakMetricTopology_symmFurtherness_eq_inf`), repaired disconnectedness theorem
  (`not_connectedSpace_symm_of_not_indiscrete`), and $T_0$ metric / discreteness results
  (`isMetricDist_symmFurtherness`, `symmTopology_eq_bot_of_t0`).
- `Papers.arxiv_2603_18580.furthernessMatrix`, `Papers.arxiv_2603_18580.furthernessRealMatrix`,
  `Papers.arxiv_2603_18580.furthernessMatrixOfEquiv`: the furtherness matrix $\Psi(X)$, basic
  indiscrete/discrete/open-singleton/kernel/closure properties, row-order monotonicity
  (`furthernessNat_eq_zero_iff_row_le`), $T_0$ row/column injectivity criteria
  (`t0Space_iff_rows_injective`, `t0Space_iff_cols_injective`), extremal elements
  (`isGreatest_iff_row_eq_zero`, `isLeast_iff_col_eq_zero`), contractibility from a zero row or
  column (`contractibleSpace_of_zero_row_or_col`), and row-zero upper bounds
  (`furthernessNat_le_ncard_row_zeros`, `furthernessNat_le_sup_row_zeros`).
- `Papers.arxiv_2603_18580.Example1.furthernessMatrix_eq`,
  `Papers.arxiv_2603_18580.Example2.furthernessMatrix_eq`: explicit matrix computations on the
  three-point and four-point benchmark spaces.

## Source correspondence

- `Paper_2.2.tex` (`arXiv:2603.18580`, Section 3):
  - Forward and backward balls and generated topologies (Subsection 3.1): `forwardBall`,
    `backwardBall`, `isOpen_forwardBall`, `isClosed_backwardBall`, `generateFrom_forwardBalls_eq`,
    `oppositeTopology`, `backwardBall_one_eq_closure_singleton`,
    `generateFrom_backwardBalls_eq_opposite`.
  - Symmetrized furtherness and topology (Remark 3.3 and surrounding remarks):
    `symmFurtherness`, `symmBall`, `isPseudometric_symmFurtherness`,
    `generateFrom_symmBalls_eq_inf`, `not_connectedSpace_symm_of_not_indiscrete`,
    `isMetricDist_symmFurtherness`, `symmTopology_eq_bot_of_t0`.
  - Furtherness matrix and properties (Subsection 3.2): `furthernessMatrix`,
    `furthernessMatrix_diag`, `furthernessMatrix_eq_zero_of_indiscrete`,
    `furthernessMatrix_eq_one_of_discrete`, `isOpen_singleton_iff_row_zero_set_eq_singleton`,
    `nhdsKer_singleton_eq_setOf_matrix_eq_zero`, `closure_singleton_eq_setOf_matrix_eq_zero`,
    `furthernessNat_eq_zero_iff_row_le`, `t0Space_iff_rows_injective`,
    `t0Space_iff_cols_injective`, `isGreatest_iff_row_eq_zero`, `isLeast_iff_col_eq_zero`,
    `contractibleSpace_of_zero_row_or_col`, `furthernessNat_le_ncard_row_zeros`,
    `furthernessNat_le_sup_row_zeros`, and matrix evaluations on `Example1` and `Example2`.

## Formalization Notes

- In Subsection 3.1 of `Paper_2.2.tex` (`arXiv:2603.18580`, immediately following Remark 3.3), the
  paper states that the symmetrized topology $(X, \overline{\mathcal{T}})$ is always disconnected
  whenever $|X| > 1$. This fails for finite indiscrete spaces with $|X| > 1$, where
  $\mathcal{T} = \mathcal{T}^{\mathrm{op}} = \overline{\mathcal{T}}$ is the indiscrete topology
  and hence connected; see `nontrivial_indiscrete_connectedSpace_symm` for a two-point
  counterexample (`Fin 2` equipped with the indiscrete topology `⊤`) and
  `not_connectedSpace_symm_of_not_indiscrete` (as well as `connectedSpace_symm_iff_indiscrete`)
  for the repaired statement requiring that $X$ not be indiscrete.
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2603_18580

/-! ### Forward and Backward Open Balls -/

section FurthernessBalls

variable {X : Type*} [TopologicalSpace X]

/-- The forward open ball $B^+(x, n) = \{y \in X \mid \Psi(x, y) < n\}$ of radius $n$ centered at
`x`. -/
@[expose] noncomputable def forwardBall (x : X) (n : ℕ) : Set X :=
  {y : X | furthernessNat x y < n}

/-- Definitional unfolding of `forwardBall`. -/
lemma forwardBall_def (x : X) (n : ℕ) : forwardBall x n = {y : X | furthernessNat x y < n} := rfl

/-- Membership characterization for `forwardBall`: `y ∈ forwardBall x n ↔ furthernessNat x y < n`.
-/
@[simp, grind =]
lemma mem_forwardBall_iff {x y : X} {n : ℕ} : y ∈ forwardBall x n ↔ furthernessNat x y < n :=
  Iff.rfl

/-- Real-valued membership characterization for `forwardBall`. -/
lemma mem_forwardBall_iff_furtherness {x y : X} {n : ℕ} :
    y ∈ forwardBall x n ↔ furtherness x y < (n : ℝ) := by
  rw [mem_forwardBall_iff, furtherness_def, Nat.cast_lt]

/-- A forward open ball of radius `0` is empty. -/
@[simp]
lemma forwardBall_zero (x : X) : forwardBall x 0 = ∅ := by
  ext y; simp

/-- Monotonicity of `forwardBall` in the radius. -/
lemma forwardBall_mono {x : X} {m n : ℕ} (h : m ≤ n) : forwardBall x m ⊆ forwardBall x n :=
  fun _ hy ↦ Nat.lt_of_lt_of_le hy h

/-- The backward open ball $B^-(x, n) = \{y \in X \mid \Psi(y, x) < n\}$ of radius $n$ centered at
`x`. -/
@[expose] noncomputable def backwardBall (x : X) (n : ℕ) : Set X :=
  {y : X | furthernessNat y x < n}

/-- Definitional unfolding of `backwardBall`. -/
lemma backwardBall_def (x : X) (n : ℕ) : backwardBall x n = {y : X | furthernessNat y x < n} := rfl

/-- Membership characterization for `backwardBall`: `y ∈ backwardBall x n ↔ furthernessNat y x < n`.
-/
@[simp, grind =]
lemma mem_backwardBall_iff {x y : X} {n : ℕ} : y ∈ backwardBall x n ↔ furthernessNat y x < n :=
  Iff.rfl

/-- Real-valued membership characterization for `backwardBall`. -/
lemma mem_backwardBall_iff_furtherness {x y : X} {n : ℕ} :
    y ∈ backwardBall x n ↔ furtherness y x < (n : ℝ) := by
  rw [mem_backwardBall_iff, furtherness_def, Nat.cast_lt]

/-- A backward open ball of radius `0` is empty. -/
@[simp]
lemma backwardBall_zero (x : X) : backwardBall x 0 = ∅ := by
  ext y; simp

/-- Monotonicity of `backwardBall` in the radius. -/
lemma backwardBall_mono {x : X} {m n : ℕ} (h : m ≤ n) : backwardBall x m ⊆ backwardBall x n :=
  fun _ hy ↦ Nat.lt_of_lt_of_le hy h

variable [Finite X]

/-- Every point belongs to its own forward ball of positive radius. -/
lemma mem_forwardBall_self (x : X) {n : ℕ} (hn : 0 < n) : x ∈ forwardBall x n := by
  simpa [mem_forwardBall_iff, furthernessNat_self] using hn

/-- Every point belongs to its own backward ball of positive radius. -/
lemma mem_backwardBall_self (x : X) {n : ℕ} (hn : 0 < n) : x ∈ backwardBall x n := by
  simpa [mem_backwardBall_iff, furthernessNat_self] using hn

/-- In a finite topological space, `forwardBall x 1` equals the minimal open neighborhood
`nhdsKer {x}`. -/
theorem forwardBall_one_eq_nhdsKer (x : X) : forwardBall x 1 = nhdsKer {x} := by
  ext y
  rw [mem_forwardBall_iff, Nat.lt_one_iff, mem_nhdsKer_singleton_iff_furthernessNat_eq_zero]

/-- Every forward open ball `forwardBall x n` in a finite space is open. -/
theorem isOpen_forwardBall (x : X) (n : ℕ) : IsOpen (forwardBall x n) := by
  rw [← nhdsKer_subset_iff_isOpen, Set.subset_def]
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_nhdsKer_iff_specializes.mp hz
  have hyz : furthernessNat y z = 0 :=
    mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp (mem_nhdsKer_singleton.mpr hzy)
  have htri : furthernessNat x z ≤ furthernessNat x y + furthernessNat y z :=
    furthernessNat_triangle x z y
  rw [hyz, add_zero] at htri
  exact lt_of_le_of_lt htri hy

/-- Membership in `closure A` in a finite topological space is equivalent to having zero
furtherness to some point of `A`. -/
theorem mem_closure_iff_exists_furthernessNat_eq_zero {A : Set X} {y : X} :
    y ∈ closure A ↔ ∃ a ∈ A, furthernessNat y a = 0 := by
  rw [mem_closure_iff]
  refine ⟨fun h ↦ ?_, fun ⟨a, haA, hya⟩ U hUo hyU ↦ ?_⟩
  · obtain ⟨a, haU, haA⟩ := h (nhdsKer {y}) isOpen_nhdsKer (subset_nhdsKer (mem_singleton y))
    exact ⟨a, haA, mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp haU⟩
  · have ha_ker : a ∈ nhdsKer {y} := mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr hya
    exact ⟨a, nhdsKer_minimal (singleton_subset_iff.mpr hyU) hUo ha_ker, haA⟩

/-- In a finite topological space, `closure A = {y : X | ∃ a ∈ A, furthernessNat y a = 0}`. -/
theorem closure_eq_setOf_exists_furthernessNat_eq_zero (A : Set X) :
    closure A = {y : X | ∃ a ∈ A, furthernessNat y a = 0} := by
  ext y; exact mem_closure_iff_exists_furthernessNat_eq_zero

/-- In a finite topological space, `y ∈ closure {x}` iff `furthernessNat y x = 0`. -/
theorem mem_closure_singleton_iff_furthernessNat_eq_zero {x y : X} :
    y ∈ closure ({x} : Set X) ↔ furthernessNat y x = 0 := by
  rw [mem_closure_iff_exists_furthernessNat_eq_zero]
  simp

/-- In a finite topological space, `backwardBall x 1` equals `closure {x}`. -/
theorem backwardBall_one_eq_closure_singleton (x : X) :
    backwardBall x 1 = closure ({x} : Set X) := by
  ext y
  rw [mem_backwardBall_iff, Nat.lt_one_iff, mem_closure_singleton_iff_furthernessNat_eq_zero]

/-- Every backward open ball `backwardBall x n` in a finite space is closed. -/
theorem isClosed_backwardBall (x : X) (n : ℕ) : IsClosed (backwardBall x n) := by
  rw [← isOpen_compl_iff, ← nhdsKer_subset_iff_isOpen, Set.subset_def]
  intro z hz hzx
  obtain ⟨y, hy, hzy⟩ := mem_nhdsKer_iff_specializes.mp hz
  have hyz : furthernessNat y z = 0 :=
    mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp (mem_nhdsKer_singleton.mpr hzy)
  have htri : furthernessNat y x ≤ furthernessNat y z + furthernessNat z x :=
    furthernessNat_triangle y x z
  rw [hyz, zero_add] at htri
  exact hy (lt_of_le_of_lt htri hzx)

/-- The collection of positive-radius forward open balls is a topological basis for a finite
space. -/
theorem isTopologicalBasis_forwardBalls :
    TopologicalSpace.IsTopologicalBasis
      {B : Set X | ∃ (x : X) (n : ℕ), 0 < n ∧ B = forwardBall x n} where
  exists_subset_inter := by
    rintro B₁ ⟨x₁, n₁, _, rfl⟩ B₂ ⟨x₂, n₂, _, rfl⟩ x hx
    refine ⟨forwardBall x 1, ⟨x, 1, zero_lt_one, rfl⟩, mem_forwardBall_self x zero_lt_one, ?_⟩
    rw [forwardBall_one_eq_nhdsKer]
    exact nhdsKer_minimal (singleton_subset_iff.mpr hx)
      ((isOpen_forwardBall x₁ n₁).inter (isOpen_forwardBall x₂ n₂))
  sUnion_eq := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    exact Set.mem_sUnion.mpr
      ⟨forwardBall x 1, ⟨x, 1, zero_lt_one, rfl⟩, mem_forwardBall_self x zero_lt_one⟩
  eq_generateFrom := by
    refine le_antisymm ?_ ?_
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨x, n, _, rfl⟩
      exact isOpen_forwardBall x n
    · intro U hU
      rw [@isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom _)]
      intro x hx
      refine ⟨forwardBall x 1, ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, 1, zero_lt_one, rfl⟩,
        mem_forwardBall_self x zero_lt_one⟩
      rw [forwardBall_one_eq_nhdsKer]
      exact nhdsKer_minimal (singleton_subset_iff.mpr hx) hU

/-- The collection of positive-radius forward open balls generates the topology of a finite
space. -/
theorem generateFrom_forwardBalls_eq :
    TopologicalSpace.generateFrom {B : Set X | ∃ (x : X) (n : ℕ), 0 < n ∧ B = forwardBall x n} =
      ‹TopologicalSpace X› :=
  isTopologicalBasis_forwardBalls.eq_generateFrom.symm

end FurthernessBalls

/-! ### Opposite Topology and Backward Balls -/

section OppositeTopology

/-- The opposite topology on an Alexandrov-discrete space `X`, whose open sets are precisely the
closed sets of `X`. -/
@[expose, instance_reducible]
def oppositeTopology (X : Type*) [TopologicalSpace X] [AlexandrovDiscrete X] :
    TopologicalSpace X where
  IsOpen := IsClosed
  isOpen_univ := isClosed_univ
  isOpen_inter _ _ := IsClosed.inter
  isOpen_sUnion _ := isClosed_sUnion

section OppositeAPI

variable {X : Type*} [TopologicalSpace X] [AlexandrovDiscrete X]

/-- A set is open in `oppositeTopology X` iff it is closed in `X`. -/
@[simp]
theorem isOpen_oppositeTopology_iff {s : Set X} :
    @IsOpen X (oppositeTopology X) s ↔ IsClosed s :=
  Iff.rfl

/-- A set is closed in `oppositeTopology X` iff it is open in `X`. -/
@[simp]
theorem isClosed_oppositeTopology_iff {s : Set X} :
    @IsClosed X (oppositeTopology X) s ↔ IsOpen s := by
  rw [← @isOpen_compl_iff X s (oppositeTopology X), isOpen_oppositeTopology_iff,
    isClosed_compl_iff]

/-- The opposite topology of an Alexandrov-discrete space is Alexandrov-discrete. -/
theorem alexandrovDiscrete_oppositeTopology :
    @AlexandrovDiscrete X (oppositeTopology X) :=
  @AlexandrovDiscrete.mk X (oppositeTopology X) fun S hS ↦ by
    simp only [isOpen_oppositeTopology_iff] at hS ⊢
    exact isClosed_sInter hS

/-- The minimal open set containing `x` in `oppositeTopology X` is `closure {x}` in `X`. -/
theorem nhdsKer_oppositeTopology_singleton (x : X) :
    @nhdsKer X (oppositeTopology X) {x} = closure ({x} : Set X) := by
  refine Subset.antisymm ?_ ?_
  · exact @nhdsKer_minimal X (oppositeTopology X) {x} (closure {x})
      (singleton_subset_iff.mpr (subset_closure (mem_singleton x)))
      (isOpen_oppositeTopology_iff.mpr isClosed_closure)
  · exact closure_minimal
      (singleton_subset_iff.mpr ((@subset_nhdsKer X (oppositeTopology X) {x}) (mem_singleton x)))
      (isOpen_oppositeTopology_iff.mp (@isOpen_nhdsKer X (oppositeTopology X)
        alexandrovDiscrete_oppositeTopology {x}))

end OppositeAPI

section BackwardBasis

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- The collection of positive-radius backward open balls is a topological basis for
`oppositeTopology X`. -/
theorem isTopologicalBasis_backwardBalls :
    @TopologicalSpace.IsTopologicalBasis X (oppositeTopology X)
      {B : Set X | ∃ (x : X) (n : ℕ), 0 < n ∧ B = backwardBall x n} := by
  refine @TopologicalSpace.IsTopologicalBasis.mk X (oppositeTopology X) _ ?_ ?_ ?_
  · rintro B₁ ⟨x₁, n₁, _, rfl⟩ B₂ ⟨x₂, n₂, _, rfl⟩ x hx
    refine ⟨backwardBall x 1, ⟨x, 1, zero_lt_one, rfl⟩, mem_backwardBall_self x zero_lt_one, ?_⟩
    rw [backwardBall_one_eq_closure_singleton, ← nhdsKer_oppositeTopology_singleton]
    exact @nhdsKer_minimal X (oppositeTopology X) {x} (backwardBall x₁ n₁ ∩ backwardBall x₂ n₂)
      (singleton_subset_iff.mpr hx)
      (isOpen_oppositeTopology_iff.mpr
        ((isClosed_backwardBall x₁ n₁).inter (isClosed_backwardBall x₂ n₂)))
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    exact Set.mem_sUnion.mpr
      ⟨backwardBall x 1, ⟨x, 1, zero_lt_one, rfl⟩, mem_backwardBall_self x zero_lt_one⟩
  · refine le_antisymm ?_ ?_
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨x, n, _, rfl⟩
      exact isOpen_oppositeTopology_iff.mpr (isClosed_backwardBall x n)
    · intro U hU
      rw [@isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom _)]
      intro x hx
      refine ⟨backwardBall x 1, ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, 1, zero_lt_one, rfl⟩,
        mem_backwardBall_self x zero_lt_one⟩
      rw [backwardBall_one_eq_closure_singleton]
      exact (isOpen_oppositeTopology_iff.mp hU).closure_subset_iff.mpr (singleton_subset_iff.mpr hx)

/-- The collection of positive-radius backward open balls generates `oppositeTopology X`. -/
theorem generateFrom_backwardBalls_eq_opposite :
    TopologicalSpace.generateFrom
        {B : Set X | ∃ (x : X) (n : ℕ), 0 < n ∧ B = backwardBall x n} =
      oppositeTopology X :=
  (@TopologicalSpace.IsTopologicalBasis.eq_generateFrom X (oppositeTopology X) _
    isTopologicalBasis_backwardBalls).symm

end BackwardBasis

end OppositeTopology

/-! ### Symmetrized Furtherness and Topology -/

section SymmFurtherness

variable {X : Type*} [TopologicalSpace X]

/-- The $\mathbb{N}$-valued symmetrized furtherness
$\overline{\Psi}(x, y) = \max(\Psi(x, y), \Psi(y, x))$. -/
@[expose] noncomputable def symmFurthernessNat (x y : X) : ℕ :=
  max (furthernessNat x y) (furthernessNat y x)

/-- Definitional unfolding of `symmFurthernessNat`. -/
lemma symmFurthernessNat_def (x y : X) :
    symmFurthernessNat x y = max (furthernessNat x y) (furthernessNat y x) := rfl

/-- The $\mathbb{R}$-valued symmetrized furtherness
$\overline{\Psi}(x, y) = \max(\Psi(x, y), \Psi(y, x))$. -/
@[expose] noncomputable def symmFurtherness (x y : X) : ℝ :=
  Metric.symmetrizeDist (furtherness (X := X)) x y

/-- Definitional unfolding of `symmFurtherness`. -/
lemma symmFurtherness_def (x y : X) :
    symmFurtherness x y = Metric.symmetrizeDist (furtherness (X := X)) x y := rfl

/-- `symmFurtherness` is the real cast of `symmFurthernessNat`. -/
lemma symmFurtherness_eq_cast (x y : X) :
    symmFurtherness x y = (symmFurthernessNat x y : ℝ) := by
  simp [symmFurtherness_def, Metric.symmetrizeDist_apply, furtherness_def, symmFurthernessNat_def]

/-- Symmetry of `symmFurtherness`. -/
lemma symmFurtherness_comm (x y : X) : symmFurtherness x y = symmFurtherness y x :=
  Metric.symmetrizeDist_comm (furtherness (X := X)) x y

/-- The symmetrized open ball $B(x, n) = B^+(x, n) \cap B^-(x, n)$ of radius $n$ centered at `x`.
-/
@[expose] noncomputable def symmBall (x : X) (n : ℕ) : Set X :=
  forwardBall x n ∩ backwardBall x n

/-- Definitional unfolding of `symmBall`. -/
lemma symmBall_def (x : X) (n : ℕ) : symmBall x n = forwardBall x n ∩ backwardBall x n := rfl

/-- Membership characterization of `symmBall`. -/
@[simp, grind =]
lemma mem_symmBall_iff {x y : X} {n : ℕ} :
    y ∈ symmBall x n ↔ y ∈ forwardBall x n ∧ y ∈ backwardBall x n :=
  Iff.rfl

/-- Characterization of `symmBall x n` in terms of `symmFurthernessNat`. -/
lemma mem_symmBall_iff_symmFurthernessNat {x y : X} {n : ℕ} :
    y ∈ symmBall x n ↔ symmFurthernessNat x y < n := by
  rw [mem_symmBall_iff, mem_forwardBall_iff, mem_backwardBall_iff, symmFurthernessNat_def,
    max_lt_iff]

/-- Characterization of `symmBall x n` in terms of `symmFurtherness`. -/
lemma mem_symmBall_iff_symmFurtherness {x y : X} {n : ℕ} :
    y ∈ symmBall x n ↔ symmFurtherness x y < (n : ℝ) := by
  rw [mem_symmBall_iff_symmFurthernessNat, symmFurtherness_eq_cast, Nat.cast_lt]

/-- A symmetrized open ball of radius `0` is empty. -/
@[simp]
lemma symmBall_zero (x : X) : symmBall x 0 = ∅ := by
  ext y; simp

section FiniteSymm

variable [Finite X]

/-- Every point belongs to its own symmetrized ball of positive radius. -/
lemma mem_symmBall_self (x : X) {n : ℕ} (hn : 0 < n) : x ∈ symmBall x n :=
  ⟨mem_forwardBall_self x hn, mem_backwardBall_self x hn⟩

/-- In a finite topological space, `symmBall x 1` is the topological indistinguishability class of
`x`. -/
theorem symmBall_one_eq_setOf_inseparable (x : X) :
    symmBall x 1 = {y : X | Inseparable x y} := by
  ext y
  rw [mem_symmBall_iff, forwardBall_one_eq_nhdsKer, backwardBall_one_eq_closure_singleton,
    mem_nhdsKer_singleton, ← specializes_iff_mem_closure]
  exact ⟨fun ⟨hyx, hxy⟩ ↦ hxy.antisymm hyx, fun h ↦ ⟨h.symm.specializes, h.specializes⟩⟩

/-- On any finite topological space `X`, `symmFurtherness` is a pseudometric. -/
theorem isPseudometric_symmFurtherness :
    QuasiUniformity.IsPseudometric (symmFurtherness (X := X)) :=
  QuasiUniformity.isPseudometric_symmetrizeDist (isQuasiPseudometric_furtherness X)

/-- Every `symmBall x n` is open in `‹TopologicalSpace X› ⊓ oppositeTopology X`. -/
theorem isOpen_symmBall_inf (x : X) (n : ℕ) :
    @IsOpen X (‹TopologicalSpace X› ⊓ oppositeTopology X) (symmBall x n) := by
  have h1 : @IsOpen X (‹TopologicalSpace X› ⊓ oppositeTopology X) (forwardBall x n) :=
    (isOpen_forwardBall x n).mono inf_le_left
  have h2 : @IsOpen X (‹TopologicalSpace X› ⊓ oppositeTopology X) (backwardBall x n) :=
    (isOpen_oppositeTopology_iff.mpr (isClosed_backwardBall x n)).mono inf_le_right
  exact @IsOpen.inter X (‹TopologicalSpace X› ⊓ oppositeTopology X) _ _ h1 h2

/-- The positive-radius symmetrized balls form a topological basis for
`‹TopologicalSpace X› ⊓ oppositeTopology X`. -/
theorem isTopologicalBasis_symmBalls :
    @TopologicalSpace.IsTopologicalBasis X (‹TopologicalSpace X› ⊓ oppositeTopology X)
      {B : Set X | ∃ (x : X) (n : ℕ), 0 < n ∧ B = symmBall x n} := by
  refine @TopologicalSpace.IsTopologicalBasis.mk X
    (‹TopologicalSpace X› ⊓ oppositeTopology X) _ ?_ ?_ ?_
  · rintro B₁ ⟨x₁, n₁, _, rfl⟩ B₂ ⟨x₂, n₂, _, rfl⟩ x hx
    refine ⟨symmBall x 1, ⟨x, 1, zero_lt_one, rfl⟩, mem_symmBall_self x zero_lt_one, ?_⟩
    intro y hy
    rw [symmBall_one_eq_setOf_inseparable] at hy
    refine ⟨?_, ?_⟩
    · refine ⟨(hy.mem_open_iff (isOpen_forwardBall x₁ n₁)).mp hx.1.1,
        (hy.mem_closed_iff (isClosed_backwardBall x₁ n₁)).mp hx.1.2⟩
    · refine ⟨(hy.mem_open_iff (isOpen_forwardBall x₂ n₂)).mp hx.2.1,
        (hy.mem_closed_iff (isClosed_backwardBall x₂ n₂)).mp hx.2.2⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    exact Set.mem_sUnion.mpr
      ⟨symmBall x 1, ⟨x, 1, zero_lt_one, rfl⟩, mem_symmBall_self x zero_lt_one⟩
  · refine le_antisymm ?_ ?_
    · refine le_generateFrom (t := ‹TopologicalSpace X› ⊓ oppositeTopology X) fun _ hmem ↦ ?_
      rcases hmem with ⟨x, n, _, rfl⟩
      exact isOpen_symmBall_inf x n
    · refine le_inf ?_ ?_
      · intro U hU
        rw [@isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom _)]
        intro x hx
        refine ⟨symmBall x 1, ?_,
          TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, 1, zero_lt_one, rfl⟩,
          mem_symmBall_self x zero_lt_one⟩
        intro y hy
        exact nhdsKer_minimal (singleton_subset_iff.mpr hx) hU
          (forwardBall_one_eq_nhdsKer x ▸ hy.1)
      · intro U hU
        rw [@isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom _)]
        intro x hx
        refine ⟨symmBall x 1, ?_,
          TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, 1, zero_lt_one, rfl⟩,
          mem_symmBall_self x zero_lt_one⟩
        intro y hy
        have hclosed : IsClosed U := isOpen_oppositeTopology_iff.mp hU
        exact hclosed.closure_subset_iff.mpr (singleton_subset_iff.mpr hx)
          (backwardBall_one_eq_closure_singleton x ▸ hy.2)

/-- The topology generated by the open balls of `symmFurtherness` is the coarsest topology
finer than both `‹TopologicalSpace X›` and `oppositeTopology X` (denoted
`‹TopologicalSpace X› ⊓ oppositeTopology X` in Mathlib's complete lattice of topologies). -/
theorem generateFrom_symmBalls_eq_inf :
    TopologicalSpace.generateFrom {B : Set X | ∃ (x : X) (n : ℕ), 0 < n ∧ B = symmBall x n} =
      ‹TopologicalSpace X› ⊓ oppositeTopology X :=
  (@TopologicalSpace.IsTopologicalBasis.eq_generateFrom X
    (‹TopologicalSpace X› ⊓ oppositeTopology X) _ isTopologicalBasis_symmBalls).symm

omit [Finite X] in
private lemma forwardOpenBall_symmFurtherness_eq_symmBall (x : X) {r : ℝ} :
    QuasiUniformity.forwardOpenBall (symmFurtherness (X := X)) x r = symmBall x (Nat.ceil r) := by
  ext y
  rw [QuasiUniformity.mem_forwardOpenBall, symmFurtherness_eq_cast,
    mem_symmBall_iff_symmFurthernessNat, Nat.lt_ceil]

/-- The `Metric.weakMetricTopology` of `symmFurtherness` coincides with
`‹TopologicalSpace X› ⊓ oppositeTopology X`. -/
theorem weakMetricTopology_symmFurtherness_eq_inf :
    Metric.weakMetricTopology (symmFurtherness (X := X)) =
      ‹TopologicalSpace X› ⊓ oppositeTopology X := by
  have hgen :
      @QuasiUniformity.GeneratesSinglePremetricTopology X
        (Metric.weakMetricTopology (symmFurtherness (X := X))) (symmFurtherness (X := X)) :=
    (@QuasiUniformity.generatesSinglePremetricTopology_iff_eq_weakMetricTopology X
      (Metric.weakMetricTopology (symmFurtherness (X := X))) (symmFurtherness (X := X))
      isPseudometric_symmFurtherness.isQuasiPseudometric).mpr rfl
  rw [@QuasiUniformity.generatesSinglePremetricTopology_iff X
      (Metric.weakMetricTopology (symmFurtherness (X := X))) _,
    @QuasiUniformity.generatesPremetricTopology_iff X
      (Metric.weakMetricTopology (symmFurtherness (X := X))) _] at hgen
  rw [hgen, ← generateFrom_symmBalls_eq_inf]
  congr 1
  ext U
  constructor
  · rintro ⟨d, hd, x, r, hr, rfl⟩
    rw [Set.mem_singleton_iff.mp hd, forwardOpenBall_symmFurtherness_eq_symmBall]
    exact ⟨x, Nat.ceil r, Nat.ceil_pos.mpr hr, rfl⟩
  · rintro ⟨x, n, hn, rfl⟩
    refine ⟨symmFurtherness (X := X), Set.mem_singleton _, x, (n : ℝ), Nat.cast_pos.mpr hn, ?_⟩
    ext y
    rw [QuasiUniformity.mem_forwardOpenBall, symmFurtherness_eq_cast,
      mem_symmBall_iff_symmFurthernessNat, Nat.cast_lt]

/-- `symmFurtherness` generates the topology `‹TopologicalSpace X› ⊓ oppositeTopology X` in the
sense of `QuasiUniformity.GeneratesSinglePremetricTopology`. -/
theorem generatesSinglePremetricTopology_symmFurtherness :
    @QuasiUniformity.GeneratesSinglePremetricTopology X
      (‹TopologicalSpace X› ⊓ oppositeTopology X) (symmFurtherness (X := X)) :=
  (@QuasiUniformity.generatesSinglePremetricTopology_iff_eq_weakMetricTopology X
    (‹TopologicalSpace X› ⊓ oppositeTopology X) (symmFurtherness (X := X))
    isPseudometric_symmFurtherness.isQuasiPseudometric).mpr
    weakMetricTopology_symmFurtherness_eq_inf.symm

/-- If a finite topological space `X` is not indiscrete, then the symmetrized space
`(X, ‹TopologicalSpace X› ⊓ oppositeTopology X)` is disconnected. -/
theorem not_connectedSpace_symm_of_not_indiscrete (h : ¬ IndiscreteTopology X) :
    ¬ @ConnectedSpace X (‹TopologicalSpace X› ⊓ oppositeTopology X) := by
  have hnt : NontrivialTopology X := TopologicalSpace.not_indiscrete_iff.mp h
  have hne_top : ‹TopologicalSpace X› ≠ ⊤ := hnt.ne_top
  have hex : ∃ U : Set X, IsOpen U ∧ U ≠ ∅ ∧ U ≠ Set.univ := by
    by_contra! hall
    apply hne_top
    ext U
    refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
    · by_cases hUe : U = ∅
      · exact hUe ▸ @isOpen_empty X ⊤
      · exact (hall U hU (Set.nonempty_iff_ne_empty.mpr hUe)) ▸ @isOpen_univ X ⊤
    · rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
      · exact isOpen_empty
      · exact isOpen_univ
  obtain ⟨U, hU_open, hU_ne_empty, hU_ne_univ⟩ := hex
  intro hconn
  have hU_open_symm : @IsOpen X (‹TopologicalSpace X› ⊓ oppositeTopology X) U :=
    hU_open.mono inf_le_left
  have hUc_open_symm : @IsOpen X (‹TopologicalSpace X› ⊓ oppositeTopology X) Uᶜ :=
    (isOpen_oppositeTopology_iff.mpr hU_open.isClosed_compl).mono inf_le_right
  have hU_ne : (Set.univ ∩ U).Nonempty := by
    rw [Set.univ_inter]
    exact Set.nonempty_iff_ne_empty.mpr hU_ne_empty
  have hUc_ne : (Set.univ ∩ Uᶜ).Nonempty := by
    rw [Set.univ_inter]
    exact Set.nonempty_compl.mpr hU_ne_univ
  obtain ⟨x, -, hxU, hxUc⟩ :=
    (@PreconnectedSpace.isPreconnected_univ X _ hconn.toPreconnectedSpace)
      U Uᶜ hU_open_symm hUc_open_symm (by simp) hU_ne hUc_ne
  exact hxUc hxU

/-- For a nonempty finite space `X`, `(X, ‹TopologicalSpace X› ⊓ oppositeTopology X)` is
connected if and only if `X` is indiscrete. -/
theorem connectedSpace_symm_iff_indiscrete [Nonempty X] :
    @ConnectedSpace X (‹TopologicalSpace X› ⊓ oppositeTopology X) ↔ IndiscreteTopology X := by
  refine ⟨fun hconn ↦ ?_, fun hind ↦ ?_⟩
  · by_contra hnot
    exact not_connectedSpace_symm_of_not_indiscrete hnot hconn
  · rcases hind with ⟨htop⟩
    have hopp : @oppositeTopology X ‹TopologicalSpace X› Finite.toAlexandrovDiscrete = ⊤ := by
      ext s
      rw [isOpen_oppositeTopology_iff, TopologicalSpace.isOpen_top_iff]
      have hInd : @IndiscreteTopology X ‹TopologicalSpace X› := ⟨htop⟩
      exact @IndiscreteTopology.isClosed_iff X ‹TopologicalSpace X› hInd s
    have hinf : ‹TopologicalSpace X› ⊓ oppositeTopology X = ⊤ := by
      rw [hopp, htop, top_inf_eq]
    rw [hinf]
    refine @ConnectedSpace.mk X ⊤
      (@PreconnectedSpace.mk X ⊤ fun u v hu hv _ h1 h2 ↦ ?_) ‹Nonempty X›
    obtain ⟨a, -, hau⟩ := h1
    obtain ⟨b, -, hbv⟩ := h2
    rcases (TopologicalSpace.isOpen_top_iff u).mp hu with rfl | rfl
    · exact False.elim hau
    · rcases (TopologicalSpace.isOpen_top_iff v).mp hv with rfl | rfl
      · exact False.elim hbv
      · exact ⟨a, trivial, trivial, trivial⟩

/-- Counterexample showing that a finite indiscrete space of cardinality at least `2` (`Fin 2`
equipped with the indiscrete topology `⊤`) is finite and nontrivial while its symmetrized topology
remains indiscrete and connected. -/
theorem nontrivial_indiscrete_connectedSpace_symm :
    ∃ (Y : Type) (t : TopologicalSpace Y) (hFin : Finite Y), Nontrivial Y ∧
      @ConnectedSpace Y (t ⊓ @oppositeTopology Y t (@Finite.toAlexandrovDiscrete Y t hFin)) := by
  refine ⟨Fin 2, ⊤, inferInstance, inferInstance, ?_⟩
  exact (@connectedSpace_symm_iff_indiscrete (Fin 2) ⊤ inferInstance inferInstance).mpr
    (@IndiscreteTopology.mk (Fin 2) ⊤ rfl)

/-- On a finite $T_0$ space `X`, `symmFurtherness` is a metric distance function
(`QuasiUniformity.IsMetricDist`). -/
theorem isMetricDist_symmFurtherness [T0Space X] :
    QuasiUniformity.IsMetricDist (symmFurtherness (X := X)) := by
  rw [QuasiUniformity.isMetricDist_def]
  constructor
  · exact isPseudometric_symmFurtherness
  · intro x y h
    have hy : y ∈ symmBall x 1 := by
      rw [mem_symmBall_iff_symmFurtherness, h, Nat.cast_one]
      exact zero_lt_one
    have hsingle : symmBall x 1 = {x} := by
      rw [symmBall_one_eq_setOf_inseparable]
      ext z
      simp [inseparable_iff_eq, eq_comm]
    rw [hsingle, Set.mem_singleton_iff] at hy
    exact hy.symm

/-- On a finite $T_0$ space `X`, the symmetrized topology
`‹TopologicalSpace X› ⊓ oppositeTopology X` is the discrete topology `⊥`. -/
theorem symmTopology_eq_bot_of_t0 [T0Space X] :
    ‹TopologicalSpace X› ⊓ oppositeTopology X = ⊥ := by
  refine @eq_bot_of_singletons_open X (‹TopologicalSpace X› ⊓ oppositeTopology X) fun x ↦ ?_
  have hsingle : symmBall x 1 = {x} := by
    rw [symmBall_one_eq_setOf_inseparable]
    ext y
    simp [inseparable_iff_eq, eq_comm]
  rw [← hsingle]
  exact isOpen_symmBall_inf x 1

/-- On a finite $T_0$ space `X`, the symmetrized topology carries `DiscreteTopology`. -/
theorem discreteTopology_symm_of_t0 [T0Space X] :
    @DiscreteTopology X (‹TopologicalSpace X› ⊓ oppositeTopology X) :=
  @DiscreteTopology.mk X (‹TopologicalSpace X› ⊓ oppositeTopology X) symmTopology_eq_bot_of_t0

/-- On a finite $T_0$ space `X`, `Metric.weakMetricTopology (symmFurtherness (X := X))` is the
discrete topology `⊥`. -/
theorem weakMetricTopology_symmFurtherness_eq_bot_of_t0 [T0Space X] :
    Metric.weakMetricTopology (symmFurtherness (X := X)) = ⊥ := by
  rw [weakMetricTopology_symmFurtherness_eq_inf, symmTopology_eq_bot_of_t0]

end FiniteSymm

end SymmFurtherness

/-! ### Furtherness Matrix and Structural Properties -/

section FurthernessMatrix

/-- The $\mathbb{N}$-valued furtherness matrix $\Psi(X)$ of a topological space `X`,
indexed by `X × X` with $(x, y)$-entry `furthernessNat x y`. -/
@[expose] noncomputable def furthernessMatrix (X : Type*) [TopologicalSpace X] : Matrix X X ℕ :=
  Matrix.of furthernessNat

/-- The $\mathbb{R}$-valued furtherness matrix of a topological space `X`. -/
@[expose] noncomputable def furthernessRealMatrix (X : Type*) [TopologicalSpace X] :
    Matrix X X ℝ :=
  Matrix.of furtherness

/-- The indexed `n × n` furtherness matrix of `X` with respect to an enumeration `e : Fin n ≃ X`.
-/
@[expose] noncomputable def furthernessMatrixOfEquiv (X : Type*) [TopologicalSpace X]
    {n : ℕ} (e : Fin n ≃ X) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ furthernessNat (e i) (e j)

variable {X : Type*} [TopologicalSpace X]

/-- Definitional unfolding of `furthernessMatrix`. -/
lemma furthernessMatrix_def : furthernessMatrix X = Matrix.of furthernessNat := rfl

/-- Entry evaluation of `furthernessMatrix`. -/
@[simp, grind =]
lemma furthernessMatrix_apply (x y : X) : furthernessMatrix X x y = furthernessNat x y := rfl

/-- Definitional unfolding of `furthernessRealMatrix`. -/
lemma furthernessRealMatrix_def : furthernessRealMatrix X = Matrix.of furtherness := rfl

/-- Entry evaluation of `furthernessRealMatrix`. -/
@[simp, grind =]
lemma furthernessRealMatrix_apply (x y : X) : furthernessRealMatrix X x y = furtherness x y := rfl

/-- Entry evaluation of `furthernessMatrixOfEquiv`. -/
@[simp, grind =]
lemma furthernessMatrixOfEquiv_apply {n : ℕ} (e : Fin n ≃ X) (i j : Fin n) :
    furthernessMatrixOfEquiv X e i j = furthernessNat (e i) (e j) := rfl

/-- `furthernessMatrixOfEquiv X e` is the `submatrix` reindexing of `furthernessMatrix X` by `e`.
-/
lemma furthernessMatrixOfEquiv_eq_submatrix {n : ℕ} (e : Fin n ≃ X) :
    furthernessMatrixOfEquiv X e = (furthernessMatrix X).submatrix e e := rfl

variable [Finite X]

/-- In a finite $T_0$ space, the $(x, y)$-entry of `furthernessMatrix X` equals
`(nhdsKer {y} \ nhdsKer {x}).ncard`. -/
theorem furthernessMatrix_apply_of_t0 [T0Space X] (x y : X) :
    furthernessMatrix X x y = (nhdsKer {y} \ nhdsKer {x}).ncard :=
  furthernessNat_eq_ncard_sdiff_of_t0 x y

/-- Every diagonal entry of `furthernessMatrix X` is `0`. -/
theorem furthernessMatrix_diag (x : X) : furthernessMatrix X x x = 0 :=
  furthernessNat_self x

/-- The diagonal of `furthernessMatrix X` is `0`. -/
@[simp]
theorem furthernessMatrix_diag_eq_zero : (furthernessMatrix X).diag = 0 := by
  ext x; simp

/-- The furtherness matrix of a finite indiscrete space is the zero matrix. -/
theorem furthernessMatrix_eq_zero_of_indiscrete [IndiscreteTopology X] :
    furthernessMatrix X = 0 := by
  ext x y
  exact furthernessNat_eq_zero_of_indiscrete x y

/-- The $\mathbb{R}$-valued furtherness matrix of a finite indiscrete space is the zero matrix. -/
theorem furthernessRealMatrix_eq_zero_of_indiscrete [IndiscreteTopology X] :
    furthernessRealMatrix X = 0 := by
  ext x y
  exact furtherness_eq_zero_of_indiscrete x y

/-- Off-diagonal entries of the furtherness matrix of a finite discrete space equal `1`. -/
theorem furthernessMatrix_eq_one_of_discrete [DiscreteTopology X] {x y : X} (hxy : x ≠ y) :
    furthernessMatrix X x y = 1 :=
  furthernessNat_eq_one_of_discrete hxy

/-- Entries of the furtherness matrix of a finite discrete space are `0` on the diagonal and `1`
off the diagonal. -/
theorem furthernessMatrix_of_discrete_apply [DiscreteTopology X] [DecidableEq X] (x y : X) :
    furthernessMatrix X x y = if x = y then 0 else 1 := by
  split_ifs with hxy
  · subst hxy; simp
  · exact furthernessMatrix_eq_one_of_discrete hxy

/-- The minimal open neighborhood `nhdsKer {x}` consists of all `y` whose entry in the row of `x`
is `0`. -/
theorem nhdsKer_singleton_eq_setOf_matrix_eq_zero (x : X) :
    nhdsKer {x} = {y : X | furthernessMatrix X x y = 0} :=
  nhdsKer_singleton_eq_setOf_furthernessNat_eq_zero x

/-- The cardinality of `nhdsKer {x}` equals the number of zeros in row `x` of `furthernessMatrix X`.
-/
theorem ncard_nhdsKer_singleton_eq_row_zeros (x : X) :
    (nhdsKer {x}).ncard = {y : X | furthernessMatrix X x y = 0}.ncard := by
  rw [nhdsKer_singleton_eq_setOf_matrix_eq_zero]

/-- The closure `closure {x}` consists of all `y` whose entry in the column of `x` is `0`. -/
theorem closure_singleton_eq_setOf_matrix_eq_zero (x : X) :
    closure ({x} : Set X) = {y : X | furthernessMatrix X y x = 0} := by
  ext y
  exact mem_closure_singleton_iff_furthernessNat_eq_zero

/-- The cardinality of `closure {x}` equals the number of zeros in column `x` of
`furthernessMatrix X`. -/
theorem ncard_closure_singleton_eq_col_zeros (x : X) :
    (closure ({x} : Set X)).ncard = {y : X | furthernessMatrix X y x = 0}.ncard := by
  rw [closure_singleton_eq_setOf_matrix_eq_zero]

/-- A singleton `{x}` is open in `X` iff `x` is the unique zero in row `x` of `furthernessMatrix X`.
-/
theorem isOpen_singleton_iff_row_zero_set_eq_singleton (x : X) :
    IsOpen ({x} : Set X) ↔ {y : X | furthernessMatrix X x y = 0} = {x} := by
  rw [← nhdsKer_eq_iff_isOpen, nhdsKer_singleton_eq_setOf_matrix_eq_zero]

/-- A singleton `{x}` is open in `X` iff row `x` of `furthernessMatrix X` has exactly one zero. -/
theorem isOpen_singleton_iff_row_zero_ncard_eq_one (x : X) :
    IsOpen ({x} : Set X) ↔ {y : X | furthernessMatrix X x y = 0}.ncard = 1 := by
  rw [isOpen_singleton_iff_row_zero_set_eq_singleton]
  refine ⟨fun h ↦ by rw [h, Set.ncard_singleton], fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h
  have hxz : x ∈ ({z} : Set X) := hz ▸ (furthernessMatrix_diag x : furthernessMatrix X x x = 0)
  rw [Set.mem_singleton_iff] at hxz
  exact hz.trans (by rw [hxz])

/-- In a finite space, `furthernessNat x y = 0` iff row `x` is entrywise `≤` row `y`. -/
theorem furthernessNat_eq_zero_iff_row_le {x y : X} :
    furthernessNat x y = 0 ↔ ∀ a : X, furthernessNat x a ≤ furthernessNat y a := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · have htri := furthernessNat_triangle x a y
    rw [h, zero_add] at htri
    exact htri
  · have hxy := h y
    rw [furthernessNat_self] at hxy
    exact Nat.eq_zero_of_le_zero hxy

/-- Real-valued row-monotonicity characterization of zero furtherness. -/
theorem furtherness_eq_zero_iff_row_le {x y : X} :
    furtherness x y = 0 ↔ ∀ a : X, furtherness x a ≤ furtherness y a := by
  rw [furtherness_eq_zero_iff]
  simp only [furtherness_def, Nat.cast_le]
  exact furthernessNat_eq_zero_iff_row_le

/-- Matrix-entry row-monotonicity characterization of zero entries in `furthernessMatrix X`. -/
theorem furthernessMatrix_eq_zero_iff_row_le {x y : X} :
    furthernessMatrix X x y = 0 ↔ ∀ a : X, furthernessMatrix X x a ≤ furthernessMatrix X y a :=
  furthernessNat_eq_zero_iff_row_le

/-- A finite space `X` is $T_0$ iff all rows of `furthernessMatrix X` are distinct. -/
theorem t0Space_iff_rows_injective :
    T0Space X ↔ Function.Injective (fun x : X ↦ furthernessMatrix X x) := by
  refine ⟨fun _ x y hxy ↦ ?_, fun hinj ↦ (t0Space_iff_inseparable X).mpr fun x y hxy ↦ ?_⟩
  · have h1 : furthernessNat x y = 0 := by
      have := congr_fun hxy y
      simpa using this
    have h2 : furthernessNat y x = 0 := by
      have := congr_fun hxy x
      simpa using this.symm
    exact eq_of_furthernessNat_eq_zero h1 h2
  · have h1 : furthernessNat x y = 0 :=
      mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
        (mem_nhdsKer_singleton.mpr hxy.symm.specializes)
    have h2 : furthernessNat y x = 0 :=
      mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
        (mem_nhdsKer_singleton.mpr hxy.specializes)
    have hrow1 := furthernessNat_eq_zero_iff_row_le.mp h1
    have hrow2 := furthernessNat_eq_zero_iff_row_le.mp h2
    exact hinj (funext fun a ↦ le_antisymm (hrow1 a) (hrow2 a))

/-- A finite space `X` is $T_0$ iff all columns of `furthernessMatrix X` are distinct. -/
theorem t0Space_iff_cols_injective :
    T0Space X ↔ Function.Injective (fun y x : X ↦ furthernessMatrix X x y) := by
  refine ⟨fun _ x y hxy ↦ ?_, fun hinj ↦ (t0Space_iff_inseparable X).mpr fun x y hxy ↦ ?_⟩
  · have h1 : furthernessNat x y = 0 := by
      have := congr_fun hxy x
      simpa using this.symm
    have h2 : furthernessNat y x = 0 := by
      have := congr_fun hxy y
      simpa using this
    exact eq_of_furthernessNat_eq_zero h1 h2
  · have h1 : furthernessNat x y = 0 :=
      mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
        (mem_nhdsKer_singleton.mpr hxy.symm.specializes)
    have h2 : furthernessNat y x = 0 :=
      mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
        (mem_nhdsKer_singleton.mpr hxy.specializes)
    refine hinj (funext fun z ↦ le_antisymm ?_ ?_)
    · have htri := furthernessNat_triangle z x y
      rw [h2, add_zero] at htri
      exact htri
    · have htri := furthernessNat_triangle z y x
      rw [h1, add_zero] at htri
      exact htri

/-- Specialization characterization of a zero row in `furthernessMatrix X`. -/
theorem forall_specializes_iff_row_eq_zero (x : X) :
    (∀ y : X, y ⤳ x) ↔ furthernessMatrix X x = 0 := by
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h y ↦ ?_⟩
  · exact mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp (mem_nhdsKer_singleton.mpr (h y))
  · exact mem_nhdsKer_singleton.mp
      (mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr (congr_fun h y))

/-- Specialization characterization of a zero column in `furthernessMatrix X`. -/
theorem forall_specializes_right_iff_col_eq_zero (x : X) :
    (∀ y : X, x ⤳ y) ↔ (fun y : X ↦ furthernessMatrix X y x) = 0 := by
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h y ↦ ?_⟩
  · exact mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp (mem_nhdsKer_singleton.mpr (h y))
  · exact mem_nhdsKer_singleton.mp
      (mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr (congr_fun h y))

/-- In a finite space (in particular a finite $T_0$ space), `x` is the maximum point under
$y \le x \iff y \in U_x$ (`y ⤳ x` for all `y`) iff row `x` of `furthernessMatrix X` is zero. -/
theorem isGreatest_iff_row_eq_zero (x : X) :
    (∀ y : X, y ⤳ x) ↔ furthernessMatrix X x = 0 :=
  forall_specializes_iff_row_eq_zero x

/-- In a finite space (in particular a finite $T_0$ space), `x` is the minimum point under
$x \le y \iff x \in U_y$ (`x ⤳ y` for all `y`) iff column `x` of `furthernessMatrix X` is zero. -/
theorem isLeast_iff_col_eq_zero (x : X) :
    (∀ y : X, x ⤳ y) ↔ (fun y : X ↦ furthernessMatrix X y x) = 0 :=
  forall_specializes_right_iff_col_eq_zero x

/-- A finite topological space is contractible if its furtherness matrix has a zero row or a zero
column. -/
theorem contractibleSpace_of_zero_row_or_col
    (h : ∃ x : X, furthernessMatrix X x = 0 ∨ (fun y : X ↦ furthernessMatrix X y x) = 0) :
    ContractibleSpace X := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x₀, hrow | hcol⟩ := h
  · have hspec : ∀ y : X, y ⤳ x₀ := (forall_specializes_iff_row_eq_zero x₀).mpr hrow
    let s : Set (unitInterval × X) := Set.Iio (1 : unitInterval) ×ˢ Set.univ
    have hs_open : IsOpen s := isOpen_Iio.prod isOpen_univ
    have hcont : Continuous (s.piecewise Prod.snd (fun _ ↦ x₀)) :=
      hs_open.continuous_piecewise_of_specializes continuous_snd continuous_const
        fun p ↦ hspec p.2
    refine ⟨x₀, ⟨⟨⟨s.piecewise Prod.snd (fun _ ↦ x₀), hcont⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩⟩
    · have h0 : ((0 : unitInterval), y) ∈ s := ⟨show (0 : ℝ) < 1 from zero_lt_one, trivial⟩
      simp [s, h0]
    · have h1 : ((1 : unitInterval), y) ∉ s := fun hmem ↦ (lt_irrefl (1 : unitInterval)) hmem.1
      simp [s, h1]
  · have hspec : ∀ y : X, x₀ ⤳ y := (forall_specializes_right_iff_col_eq_zero x₀).mpr hcol
    let s : Set (unitInterval × X) := ({(0 : unitInterval)} : Set unitInterval) ×ˢ Set.univ
    have hs_closed : IsClosed s := isClosed_singleton.prod isClosed_univ
    have hcont : Continuous (s.piecewise Prod.snd (fun _ ↦ x₀)) :=
      hs_closed.continuous_piecewise_of_specializes continuous_snd continuous_const
        fun p ↦ hspec p.2
    refine ⟨x₀, ⟨⟨⟨s.piecewise Prod.snd (fun _ ↦ x₀), hcont⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩⟩
    · have h0 : ((0 : unitInterval), y) ∈ s := ⟨rfl, trivial⟩
      simp [s, h0]
    · have h1 : ((1 : unitInterval), y) ∉ s :=
        fun hmem ↦ (one_ne_zero : (1 : unitInterval) ≠ 0) hmem.1
      simp [s, h1]

/-- For any points `x, y` in a finite space, `furthernessNat y x` is bounded above by the number of
zeros in row `x` of `furthernessMatrix X`. -/
theorem furthernessNat_le_ncard_row_zeros (x y : X) :
    furthernessNat y x ≤ {a : X | furthernessMatrix X x a = 0}.ncard := by
  obtain ⟨seq, k, hk⟩ := exists_nestedOpenSeq_eq_of_isOpen (x := y)
    (isOpen_nhdsKer.union isOpen_nhdsKer) subset_union_left
  have hx_mem : x ∈ seq.sets k := hk ▸ subset_union_right (subset_nhdsKer (mem_singleton x))
  have hle_k : furthernessNat y x ≤ k.val := furthernessNat_le_of_mem seq hx_mem
  have hstep : ∀ m : ℕ, (hm : m < seq.len + 1) →
      (seq.sets 0).ncard + m ≤ (seq.sets ⟨m, hm⟩).ncard := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have hm_len : m < seq.len := Nat.lt_of_succ_lt_succ hm
      have ihm := ih (Nat.lt_succ_of_lt hm_len)
      have hlt : (seq.sets ⟨m, Nat.lt_succ_of_lt hm_len⟩).ncard < (seq.sets ⟨m + 1, hm⟩).ncard :=
        Set.ncard_lt_ncard (seq.ssubset ⟨m, hm_len⟩) (Set.toFinite _)
      omega
  have hk_card := hstep k.val k.isLt
  have hfin : (⟨k.val, k.isLt⟩ : Fin (seq.len + 1)) = k := Fin.eta k k.isLt
  rw [hfin, hk, seq.zero_eq] at hk_card
  have hunion : (nhdsKer {y} ∪ nhdsKer {x}).ncard ≤
      (nhdsKer {y}).ncard + (nhdsKer {x}).ncard :=
    Set.ncard_union_le (nhdsKer {y}) (nhdsKer {x})
  rw [← ncard_nhdsKer_singleton_eq_row_zeros]
  omega

/-- For any points `x, y` in a finite space, there exists a row of `furthernessMatrix X` whose
zero count is at least `furthernessNat x y`. -/
theorem exists_furthernessNat_le_row_zeros (x y : X) :
    ∃ z : X, furthernessNat x y ≤ {a : X | furthernessMatrix X z a = 0}.ncard :=
  ⟨y, furthernessNat_le_ncard_row_zeros y x⟩

end FurthernessMatrix

section FintypeSup

variable {X : Type*} [TopologicalSpace X] [Fintype X]

/-- In a finite space, the furtherness `furthernessNat x y` cannot exceed the maximum number of
zeros in any row of `furthernessMatrix X`. -/
theorem furthernessNat_le_sup_row_zeros (x y : X) :
    furthernessNat x y ≤
      Finset.univ.sup (fun z : X ↦ {a : X | furthernessMatrix X z a = 0}.ncard) :=
  (furthernessNat_le_ncard_row_zeros y x).trans
    (Finset.le_sup (f := fun z : X ↦ {a : X | furthernessMatrix X z a = 0}.ncard)
      (Finset.mem_univ y))

end FintypeSup

/-! ### Matrix Computations on Benchmark Examples -/

section MatrixExamples

namespace Example1

private lemma nhdsKer_zero_ex1 :
    @nhdsKer (Fin 3) example1Topology {0} = {0, 1} := by
  let _ : TopologicalSpace (Fin 3) := example1Topology
  refine Subset.antisymm (nhdsKer_minimal (by simp) (isOpen_iff.mpr (Or.inr (Or.inr rfl)))) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h0U⟩ ↦ ?_
  rcases isOpen_iff.mp hUo with rfl | rfl | rfl
  · exact absurd (h0U (mem_singleton 0)) id
  · exact subset_univ _
  · exact Subset.rfl

private lemma nhdsKer_one_ex1 :
    @nhdsKer (Fin 3) example1Topology {1} = {0, 1} := by
  let _ : TopologicalSpace (Fin 3) := example1Topology
  refine Subset.antisymm (nhdsKer_minimal (by simp) (isOpen_iff.mpr (Or.inr (Or.inr rfl)))) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  rcases isOpen_iff.mp hUo with rfl | rfl | rfl
  · exact absurd (h1U (mem_singleton 1)) id
  · exact subset_univ _
  · exact Subset.rfl

/-- Furtherness matrix of the three-point space `example1Topology`. -/
theorem furthernessMatrix_eq :
    @furthernessMatrix (Fin 3) example1Topology =
      Matrix.of (fun i j : Fin 3 ↦ if j = 2 ∧ i ≠ 2 then 1 else 0) := by
  let _ : TopologicalSpace (Fin 3) := example1Topology
  have h10 : furthernessNat (1 : Fin 3) 0 = 0 := by
    rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_one_ex1]
    simp
  have h12 : furthernessNat (1 : Fin 3) 2 = 1 := by
    have hle : furthernessNat (1 : Fin 3) 2 ≤ 1 := by
      have htri := furthernessNat_triangle (1 : Fin 3) 2 0
      rw [h10, furthernessNat_zero_two, zero_add] at htri
      exact htri
    have hge : 1 ≤ furthernessNat (1 : Fin 3) 2 := by
      have htri := furthernessNat_triangle (0 : Fin 3) 2 1
      rw [furthernessNat_zero_one, furthernessNat_zero_two, zero_add] at htri
      exact htri
    exact le_antisymm hle hge
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · simp
  · simpa using furthernessNat_zero_one
  · simpa using furthernessNat_zero_two
  · simpa using h10
  · simp
  · simpa using h12
  · simpa using furthernessNat_two_eq_zero 0
  · simpa using furthernessNat_two_eq_zero 1
  · simp

/-- The three-point space `example1Topology` is not $T_0$, as rows `0` and `1` of its furtherness
matrix coincide. -/
theorem not_t0Space : ¬ @T0Space (Fin 3) example1Topology := by
  let _ : TopologicalSpace (Fin 3) := example1Topology
  rw [t0Space_iff_rows_injective]
  intro hinj
  have hrows : furthernessMatrix (Fin 3) 0 = furthernessMatrix (Fin 3) 1 := by
    rw [furthernessMatrix_eq]
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl <;> rfl
  have h01 : (0 : Fin 3) = 1 := hinj hrows
  simp at h01

/-- The three-point space `example1Topology` is contractible because row `2` of its furtherness
matrix is zero. -/
theorem contractibleSpace : @ContractibleSpace (Fin 3) example1Topology := by
  let _ : TopologicalSpace (Fin 3) := example1Topology
  refine contractibleSpace_of_zero_row_or_col ⟨2, Or.inl ?_⟩
  rw [furthernessMatrix_eq]
  ext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> rfl

end Example1

namespace Example2

private lemma nhdsKer_zero_ex2 :
    @nhdsKer (Fin 4) example2Topology {0} = {0} :=
  @IsOpen.nhdsKer_eq (Fin 4) example2Topology _
    (isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))

private lemma nhdsKer_three_ex2 :
    @nhdsKer (Fin 4) example2Topology {3} = {3} :=
  @IsOpen.nhdsKer_eq (Fin 4) example2Topology _
    (isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

private lemma nhdsKer_one_ex2 :
    @nhdsKer (Fin 4) example2Topology {1} = {0, 1} := by
  let _ : TopologicalSpace (Fin 4) := example2Topology
  refine Subset.antisymm
    (nhdsKer_minimal (by simp) (isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  have h1 : (1 : Fin 4) ∈ U := h1U (mem_singleton 1)
  have h0 : (0 : Fin 4) ∈ U := hUo.1 h1
  rintro x (rfl | rfl) <;> assumption

private lemma nhdsKer_two_ex2 :
    @nhdsKer (Fin 4) example2Topology {2} = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example2Topology
  refine Subset.antisymm (subset_univ _) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h2U⟩ ↦ ?_
  have h2 : (2 : Fin 4) ∈ U := h2U (mem_singleton 2)
  obtain ⟨h0, h1, h3⟩ := hUo.2 h2
  intro x _
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- Furtherness matrix of the four-point space `example2Topology`. -/
theorem furthernessMatrix_eq :
    @furthernessMatrix (Fin 4) example2Topology =
      Matrix.of (fun i j : Fin 4 ↦
        match i, j with
        | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 1
        | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 1
        | 2, _ => 0
        | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 0) := by
  let _ : TopologicalSpace (Fin 4) := example2Topology
  have _ : T0Space (Fin 4) := t0Space
  have h30 : furthernessNat (3 : Fin 4) 0 = 1 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_zero_ex2, nhdsKer_three_ex2,
      Set.sdiff_singleton_eq_self (by decide : (3 : Fin 4) ∉ ({0} : Set (Fin 4))),
      Set.ncard_singleton]
  have h31 : furthernessNat (3 : Fin 4) 1 = 2 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_one_ex2, nhdsKer_three_ex2,
      Set.sdiff_singleton_eq_self (by decide : (3 : Fin 4) ∉ ({0, 1} : Set (Fin 4)))]
    have hcard := Set.ncard_insert_of_notMem (by decide : (0 : Fin 4) ∉ ({1} : Set (Fin 4)))
      (Set.finite_singleton 1)
    rw [hcard, Set.ncard_singleton]
  have h32 : furthernessNat (3 : Fin 4) 2 = 3 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_two_ex2, nhdsKer_three_ex2]
    have hcard := Set.ncard_sdiff_singleton_of_mem (a := (3 : Fin 4)) (s := Set.univ) trivial
    rw [hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h12 : furthernessNat (1 : Fin 4) 2 = 2 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_two_ex2, nhdsKer_one_ex2]
    have hEq : (Set.univ \ ({0, 1} : Set (Fin 4))) = {2, 3} := by
      ext x
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    rw [hEq, Set.ncard_insert_of_notMem (by decide : (2 : Fin 4) ∉ ({3} : Set (Fin 4)))
      (Set.finite_singleton 3), Set.ncard_singleton]
  have h13 : furthernessNat (1 : Fin 4) 3 = 1 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_three_ex2, nhdsKer_one_ex2]
    have hEq : ({3} \ ({0, 1} : Set (Fin 4))) = {3} := by
      ext x
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    rw [hEq, Set.ncard_singleton]
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  · simp
  · simpa using furthernessNat_zero_one
  · simpa using furthernessNat_zero_two
  · simpa using furthernessNat_zero_three
  · simpa using furthernessNat_one_zero
  · simp
  · simpa using h12
  · simpa using h13
  · simpa using furthernessNat_two_eq_zero 0
  · simpa using furthernessNat_two_eq_zero 1
  · simp
  · simpa using furthernessNat_two_eq_zero 3
  · simpa using h30
  · simpa using h31
  · simpa using h32
  · simp

/-- The four-point space `example2Topology` is contractible because row `2` of its furtherness
matrix is zero. -/
theorem contractibleSpace : @ContractibleSpace (Fin 4) example2Topology := by
  let _ : TopologicalSpace (Fin 4) := example2Topology
  refine contractibleSpace_of_zero_row_or_col ⟨2, Or.inl ?_⟩
  rw [furthernessMatrix_eq]
  ext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;> rfl

end Example2

end MatrixExamples

end Papers.arxiv_2603_18580
