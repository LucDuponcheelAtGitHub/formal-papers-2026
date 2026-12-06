module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Non-overlapping Subdomain Partitions, Local Neumann Operators, and Weight Matrices

This module formalizes the foundational domain-decomposition operators, algebraic local Neumann
zero-row-sum operators, block-diagonal weighting matrices, and exact local-to-global energy
decompositions of Yingjie Zhou, Shubin Fu, and Eric Tsz Shun Chung, *An algebraic multiscale
preconditioner for large sparse SPD matrices* (`arXiv:2606.04864v1`).

## Main declarations

* `Papers.arxiv_2606_04864.IsSubdomainPartition`,
  `Papers.arxiv_2606_04864.subdomainRestriction`,
  `Papers.arxiv_2606_04864.IsSubdomainPartition.sum_transpose_mul_subdomainRestriction`,
  `Papers.arxiv_2606_04864.IsSubdomainPartition.sum_prolongation_restriction`,
  `Papers.arxiv_2606_04864.IsSubdomainPartition.subdomainRestriction_sum_prolongation`,
  `Papers.arxiv_2606_04864.IsSubdomainPartition.eq_sum_prolongation_iff`.
* `Papers.arxiv_2606_04864.localStiffness`,
  `Papers.arxiv_2606_04864.neumannModifiedMatrix`,
  `Papers.arxiv_2606_04864.localNeumannMatrix`,
  `Papers.arxiv_2606_04864.energyQuad_neumannModifiedMatrix`,
  `Papers.arxiv_2606_04864.posSemidef_neumannModifiedMatrix`,
  `Papers.arxiv_2606_04864.posSemidef_localNeumannMatrix`,
  `Papers.arxiv_2606_04864.localWeightDiag`,
  `Papers.arxiv_2606_04864.localWeightMatrix`,
  `Papers.arxiv_2606_04864.globalWeightMatrix`,
  `Papers.arxiv_2606_04864.posDef_localWeightMatrix_iff`,
  `Papers.arxiv_2606_04864.posDef_globalWeightMatrix`,
  `Papers.arxiv_2606_04864.energyQuad_localNeumannMatrix_le_two_mul_localWeightMatrix`.
* `Papers.arxiv_2606_04864.energyQuad_globalWeightMatrix_sum_prolongation`,
  `Papers.arxiv_2606_04864.weightedNorm_sq_globalWeightMatrix_sum_prolongation`,
  `Papers.arxiv_2606_04864.energyQuad_eq_sum_localNeumann_add_rowSum_add_cut`,
  `Papers.arxiv_2606_04864.sum_energyQuad_localNeumannMatrix_le`,
  `Papers.arxiv_2606_04864.exists_subdomain_decomp_localNeumann_le`,
  `Papers.arxiv_2606_04864.exists_subdomain_decomp_weightedNorm_localNeumann_le`.

## Source correspondence

* `main-text.tex`:
  * Section 3.1 (lines 298–354): `IsSubdomainPartition`, `subdomainRestriction`.
  * Section 3.2 (lines 372–417): `localStiffness`, `neumannModifiedMatrix`,
    `localNeumannMatrix`, `localWeightDiag`, `localWeightMatrix`.
  * Section 4, Lemma 2 (lines 505–538): `globalWeightMatrix`,
    `energyQuad_globalWeightMatrix_sum_prolongation`,
    `weightedNorm_sq_globalWeightMatrix_sum_prolongation`.
  * Section 4, Lemma 3 (lines 540–593): `energyQuad_eq_sum_localNeumann_add_rowSum_add_cut`,
    `sum_energyQuad_localNeumannMatrix_le`, `exists_subdomain_decomp_localNeumann_le`,
    `exists_subdomain_decomp_weightedNorm_localNeumann_le`.

## Formalization Notes

* Section 4, Lemma 3 (`arXiv:2606.04864v1`, `main-text.tex`, lines 540–593): the proof invokes
  nonpositive off-diagonal entries ($-\mathsf{A}_{jk} \ge 0$ for $j \neq k$) and nonnegative row
  sums ($\sum_k \mathsf{A}_{jk} \ge 0$) on lines 575–577 without stating them as hypotheses of
  Lemma 3. `sum_energyQuad_localNeumannMatrix_le` and `exists_subdomain_decomp_localNeumann_le`
  formalize the sharp statement with explicit `hoff` and `hrow` hypotheses; genuine 1D elliptic
  Galerkin counterexamples to the unguarded statement are formalized in
  `Papers/arxiv_2606_04864/Errata.lean`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2606_04864

/-! ### 1. Non-overlapping Subdomain Partitions and Boolean Restriction Operators -/

section SubdomainPartition

/-- `IsSubdomainPartition Ω` states that `Ω : ι → Finset I` is a pairwise disjoint cover of `I`. -/
def IsSubdomainPartition {ι I : Type*} (Ω : ι → Finset I) : Prop :=
  (∀ i j, i ≠ j → Disjoint (Ω i) (Ω j)) ∧ ∀ u : I, ∃ i : ι, u ∈ Ω i

/-- Definitional unfolding of `IsSubdomainPartition`. -/
theorem isSubdomainPartition_def {ι I : Type*} (Ω : ι → Finset I) :
    IsSubdomainPartition Ω =
      ((∀ i j, i ≠ j → Disjoint (Ω i) (Ω j)) ∧ ∀ u : I, ∃ i : ι, u ∈ Ω i) := by rfl

/-- Equivalence characterization of `IsSubdomainPartition`. -/
@[grind =] theorem isSubdomainPartition_iff {ι I : Type*} {Ω : ι → Finset I} :
    IsSubdomainPartition Ω ↔
      (∀ i j, i ≠ j → Disjoint (Ω i) (Ω j)) ∧ ∀ u : I, ∃ i : ι, u ∈ Ω i := by exact Iff.rfl

/-- Pairwise disjointness of distinct subdomains in an `IsSubdomainPartition`. -/
theorem IsSubdomainPartition.disjoint {ι I : Type*} {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) {i j : ι} (hij : i ≠ j) : Disjoint (Ω i) (Ω j) := by
  exact hpart.1 i j hij

/-- Covering property of an `IsSubdomainPartition`. -/
theorem IsSubdomainPartition.exists_mem {ι I : Type*} {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (u : I) : ∃ i : ι, u ∈ Ω i := by exact hpart.2 u

/-- Under `IsSubdomainPartition Ω`, every `u : I` belongs to a unique subdomain `Ω i`. -/
theorem IsSubdomainPartition.existsUnique_mem {ι I : Type*} {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (u : I) : ∃! i : ι, u ∈ Ω i := by
  obtain ⟨i, hi⟩ := hpart.2 u
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji; exact Finset.disjoint_left.mp (hpart.1 j i hji) hj hi

/-- Under `IsSubdomainPartition Ω`, `(Finset.univ : Finset ι).biUnion Ω = Finset.univ`. -/
theorem IsSubdomainPartition.biUnion_univ {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]
    {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω) :
    (Finset.univ : Finset ι).biUnion Ω = Finset.univ := by ext u; simp [hpart.2 u]

/-- The Boolean restriction matrix $\mathsf{R}_s \in M_{s \times I}(\mathbb{R})$ onto $s$. -/
def subdomainRestriction {I : Type*} [DecidableEq I] (s : Finset I) : Matrix s I ℝ :=
  Matrix.of fun (u : s) (j : I) ↦ if (u : I) = j then 1 else 0

/-- Definitional unfolding of `subdomainRestriction`. -/
theorem subdomainRestriction_def {I : Type*} [DecidableEq I] (s : Finset I) :
    subdomainRestriction s = Matrix.of fun (u : s) (j : I) ↦ if (u : I) = j then 1 else 0 := by rfl

/-- Entry formula for `subdomainRestriction`. -/
@[simp, grind =] theorem subdomainRestriction_apply {I : Type*} [DecidableEq I]
    (s : Finset I) (u : s) (j : I) :
    subdomainRestriction s u j = if (u : I) = j then 1 else 0 := by rfl

/-- Applying `subdomainRestriction s` restricts a global vector `x : I → ℝ` to `s`. -/
@[simp] theorem subdomainRestriction_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (x : I → ℝ) (u : s) :
    (subdomainRestriction s *ᵥ x) u = x u := by simp [Matrix.mulVec, dotProduct]

/-- Applying `(subdomainRestriction s)ᵀ` extends a local vector `y : s → ℝ` by zero outside `s`. -/
theorem transpose_subdomainRestriction_mulVec {I : Type*} [DecidableEq I]
    (s : Finset I) (y : s → ℝ) (j : I) :
    ((subdomainRestriction s)ᵀ *ᵥ y) j = if hj : j ∈ s then y ⟨j, hj⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subdomainRestriction_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro u _ hu; simp [show (u : I) ≠ j from fun h ↦ hu (Subtype.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun u _ ↦ by simp [show (u : I) ≠ j from fun h ↦ hj (h ▸ u.2)]

/-- Rows of `subdomainRestriction s` are orthonormal: $\mathsf{R}_s \mathsf{R}_s^{\intercal} = I$.
-/
@[simp] theorem subdomainRestriction_mul_transpose_self {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) : subdomainRestriction s * (subdomainRestriction s)ᵀ = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, subdomainRestriction_apply,
    Matrix.one_apply, Subtype.ext_iff]
  split_ifs with huv
  · rw [Finset.sum_eq_single (u : I)]
    · simp [huv]
    · intro j _ hju; simp [Ne.symm hju]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases huj : (u : I) = j
    · subst huj; simp [Ne.symm huv]
    · simp [huj]

/-- For disjoint subsets $s, t \subseteq I$, $\mathsf{R}_s \mathsf{R}_t^{\intercal} = 0$. -/
theorem subdomainRestriction_mul_transpose_of_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    {s t : Finset I} (h : Disjoint s t) :
    subdomainRestriction s * (subdomainRestriction t)ᵀ = 0 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, subdomainRestriction_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases huj : (u : I) = j
  · subst huj
    simp [show (v : I) ≠ (u : I) from fun hvu ↦ Finset.disjoint_left.mp h u.2 (hvu ▸ v.2)]
  · simp [huj]

/-- Action of `subdomainRestriction s` on `(subdomainRestriction s)ᵀ *ᵥ y` recovers `y`. -/
theorem subdomainRestriction_mulVec_transpose_self {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (y : s → ℝ) :
    subdomainRestriction s *ᵥ ((subdomainRestriction s)ᵀ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, subdomainRestriction_mul_transpose_self, Matrix.one_mulVec]

/-- Action of `subdomainRestriction s` on `(subdomainRestriction t)ᵀ *ᵥ y` vanishes when
`Disjoint s t`. -/
theorem subdomainRestriction_mulVec_transpose_of_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    {s t : Finset I} (h : Disjoint s t) (y : t → ℝ) :
    subdomainRestriction s *ᵥ ((subdomainRestriction t)ᵀ *ᵥ y) = 0 := by
  rw [Matrix.mulVec_mulVec, subdomainRestriction_mul_transpose_of_disjoint h, Matrix.zero_mulVec]

/-- Partition-of-unity matrix identity $\sum_i \mathsf{R}_i^{\intercal} \mathsf{R}_i = I$ for a
non-overlapping subdomain partition. -/
theorem IsSubdomainPartition.sum_transpose_mul_subdomainRestriction {ι I : Type*}
    [Fintype ι] [DecidableEq I] {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω) :
    ∑ i, (subdomainRestriction (Ω i))ᵀ * subdomainRestriction (Ω i) = 1 := by
  ext j k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    subdomainRestriction_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨i₀, hi₀, huniq⟩ := hpart.existsUnique_mem j
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single ⟨j, hi₀⟩]
      · simp
      · intro u _ hu; simp [show (u : I) ≠ j from fun h ↦ hu (Subtype.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      exact Finset.sum_eq_zero fun u _ ↦ by
        simp [show (u : I) ≠ j from fun h ↦ hi (huniq i (h ▸ u.2))]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hjk, ite_false]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases huj : (u : I) = j
    · subst huj; simp [hjk]
    · simp [huj]

/-- Every global vector `x : I → ℝ` satisfies $x = \sum_i \mathsf{R}_i^{\intercal} \mathsf{R}_i x$.
-/
theorem IsSubdomainPartition.sum_prolongation_restriction {ι I : Type*}
    [Fintype ι] [Fintype I] [DecidableEq I] {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (x : I → ℝ) :
    ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ (subdomainRestriction (Ω i) *ᵥ x) = x := by
  calc ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ (subdomainRestriction (Ω i) *ᵥ x)
      = (∑ i, (subdomainRestriction (Ω i))ᵀ * subdomainRestriction (Ω i)) *ᵥ x := by
          simp only [Matrix.mulVec_mulVec, Matrix.sum_mulVec]
    _ = x := by rw [hpart.sum_transpose_mul_subdomainRestriction, Matrix.one_mulVec]

/-- Restricting $\sum_i \mathsf{R}_i^{\intercal} x_i$ to subdomain $\Omega_k$ recovers $x_k$. -/
theorem IsSubdomainPartition.subdomainRestriction_sum_prolongation {ι I : Type*}
    [Fintype ι] [Fintype I] [DecidableEq I] {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (x : ∀ i, Ω i → ℝ) (k : ι) :
    subdomainRestriction (Ω k) *ᵥ (∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x i) = x k := by
  rw [Matrix.mulVec_sum, Finset.sum_eq_single k]
  · exact subdomainRestriction_mulVec_transpose_self (Ω k) (x k)
  · intro i _ hik; exact subdomainRestriction_mulVec_transpose_of_disjoint (hpart.1 k i hik.symm) _
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

/-- Unique local decomposition under `IsSubdomainPartition Ω`:
$x = \sum_i \mathsf{R}_i^{\intercal} x_i \iff \forall i,\, x_i = \mathsf{R}_i x$. -/
theorem IsSubdomainPartition.eq_sum_prolongation_iff {ι I : Type*}
    [Fintype ι] [Fintype I] [DecidableEq I] {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (x : I → ℝ) (x_loc : ∀ i, Ω i → ℝ) :
    (x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i) ↔
      ∀ i, x_loc i = subdomainRestriction (Ω i) *ᵥ x := by
  refine ⟨fun hx i ↦ by rw [hx, hpart.subdomainRestriction_sum_prolongation], fun hloc ↦ ?_⟩
  simp_rw [hloc]; exact (hpart.sum_prolongation_restriction x).symm

end SubdomainPartition

/-! ### 2. Local Stiffness, Neumann Zero-Row-Sum Matrices, and Diagonal Weight Matrices -/

section NeumannModified

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Algebraic Neumann zero-row-sum modification
$\widehat{M} = M - \mathrm{diag}\!\left(\sum_v M_{u, v}\right)$ of a square matrix $M$. -/
def neumannModifiedMatrix (M : Matrix m m ℝ) : Matrix m m ℝ :=
  M - Matrix.diagonal fun u ↦ ∑ v, M u v

/-- Definitional unfolding of `neumannModifiedMatrix`. -/
theorem neumannModifiedMatrix_def (M : Matrix m m ℝ) :
    neumannModifiedMatrix M = M - Matrix.diagonal fun u ↦ ∑ v, M u v := by rfl

/-- Off-diagonal entries of `neumannModifiedMatrix M` coincide with those of `M`. -/
@[simp] theorem neumannModifiedMatrix_apply_of_ne (M : Matrix m m ℝ) {u v : m} (huv : u ≠ v) :
    neumannModifiedMatrix M u v = M u v := by
  simp [neumannModifiedMatrix_def, Matrix.diagonal_apply_ne _ huv]

/-- Diagonal entries of `neumannModifiedMatrix M` equal $-\sum_{v \neq u} M_{u, v}$. -/
theorem neumannModifiedMatrix_apply_diag (M : Matrix m m ℝ) (u : m) :
    neumannModifiedMatrix M u u = -∑ v ∈ Finset.univ.erase u, M u v := by
  rw [neumannModifiedMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; ring

/-- Every row of `neumannModifiedMatrix M` sums to zero. -/
@[simp] theorem sum_neumannModifiedMatrix_row (M : Matrix m m ℝ) (u : m) :
    ∑ v, neumannModifiedMatrix M u v = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), neumannModifiedMatrix_apply_diag]
  have hoff : ∑ v ∈ Finset.univ.erase u, neumannModifiedMatrix M u v =
      ∑ v ∈ Finset.univ.erase u, M u v :=
    Finset.sum_congr rfl fun v hv ↦
      neumannModifiedMatrix_apply_of_ne M (Finset.ne_of_mem_erase hv).symm
  rw [hoff, neg_add_cancel]

/-- The constant-one vector lies in the kernel of `neumannModifiedMatrix M`. -/
@[simp] theorem neumannModifiedMatrix_mulVec_one (M : Matrix m m ℝ) :
    neumannModifiedMatrix M *ᵥ 1 = 0 := by ext u; simp [Matrix.mulVec, dotProduct]

/-- Symmetry of `neumannModifiedMatrix M` when `M` is symmetric. -/
theorem isSymm_neumannModifiedMatrix {M : Matrix m m ℝ} (hM : M.IsSymm) :
    (neumannModifiedMatrix M).IsSymm := hM.sub (Matrix.isSymm_diagonal _)

/-- Edge-sum representation of `Matrix.energyQuad (neumannModifiedMatrix M) y` for symmetric `M`. -/
theorem energyQuad_neumannModifiedMatrix {M : Matrix m m ℝ} (hM : M.IsSymm) (y : m → ℝ) :
    Matrix.energyQuad (neumannModifiedMatrix M) y =
      (1 / 2) * ∑ u : m, ∑ v : m, (if u = v then 0 else -M u v) * (y u - y v) ^ 2 := by
  have hterm : ∀ u v : m, (if u = v then 0 else -M u v) * (y u - y v) ^ 2 =
      (-M u v) * (y u - y v) ^ 2 := fun u v ↦ by split_ifs with huv <;> [subst huv; skip] <;> simp
  simp_rw [hterm]
  have hexp : ∑ u : m, ∑ v : m, (-M u v) * (y u - y v) ^ 2 =
      2 * (∑ u : m, y u * ∑ v : m, M u v * y v) -
        (∑ u : m, (∑ v : m, M u v) * y u ^ 2) - (∑ v : m, (∑ u : m, M u v) * y v ^ 2) := by
    have h1 : ∀ u v : m, (-M u v) * (y u - y v) ^ 2 =
        2 * (y u * (M u v * y v)) - M u v * y u ^ 2 - M u v * y v ^ 2 := fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun u v ↦ M u v * y v ^ 2)]; simp_rw [← Finset.sum_mul]
  have hsym_sum : ∑ v : m, (∑ u : m, M u v) * y v ^ 2 = ∑ u : m, (∑ v : m, M u v) * y u ^ 2 :=
    Finset.sum_congr rfl fun v _ ↦ congrArg (· * y v ^ 2)
      (Finset.sum_congr rfl fun u _ ↦ (hM.apply u v).symm)
  rw [hexp, hsym_sum, Matrix.energyQuad_apply, neumannModifiedMatrix_def,
    Matrix.sub_mulVec, dotProduct_sub]
  have hdiag : dotProduct y (Matrix.diagonal (fun u ↦ ∑ v, M u v) *ᵥ y) =
      ∑ u : m, (∑ v : m, M u v) * y u ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag]
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum]; ring

/-- If `M` is symmetric with nonpositive off-diagonal entries, `neumannModifiedMatrix M` is PSD. -/
theorem posSemidef_neumannModifiedMatrix {M : Matrix m m ℝ} (hM : M.IsSymm)
    (hoff : ∀ u v : m, u ≠ v → M u v ≤ 0) : (neumannModifiedMatrix M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_neumannModifiedMatrix hM)) fun y ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply, energyQuad_neumannModifiedMatrix hM]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs with huv
  · simp
  · exact mul_nonneg (neg_nonneg.mpr (hoff u v huv)) (sq_nonneg _)

end NeumannModified

section LocalNeumannAndWeights

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The local stiffness submatrix $\mathsf{A}_s = \mathsf{R}_s \mathsf{A} \mathsf{R}_s^{\intercal}$.
-/
def localStiffness (A : Matrix I I ℝ) (s : Finset I) : Matrix s s ℝ :=
  subdomainRestriction s * A * (subdomainRestriction s)ᵀ

/-- Definitional unfolding of `localStiffness`. -/
theorem localStiffness_def (A : Matrix I I ℝ) (s : Finset I) :
    localStiffness A s = subdomainRestriction s * A * (subdomainRestriction s)ᵀ := by rfl

/-- Entry formula $(\mathsf{A}_s)_{u, v} = \mathsf{A}_{u, v}$ for `localStiffness`. -/
@[simp, grind =] theorem localStiffness_apply (A : Matrix I I ℝ) (s : Finset I) (u v : s) :
    localStiffness A s u v = A u v := by
  rw [localStiffness_def, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (u : I)]
  · simp only [subdomainRestriction_apply, ite_true, one_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.sum_eq_single (v : I)]
    · simp
    · intro k _ hkv; simp [Ne.symm hkv]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro j _ hju; simp [Ne.symm hju]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Symmetry of `localStiffness A s` when `A` is symmetric. -/
theorem isSymm_localStiffness {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) :
    (localStiffness A s).IsSymm := Matrix.IsSymm.ext fun u v ↦ by simp [hA.apply]

/-- The local Neumann zero-row-sum matrix $\widehat{\mathsf{A}}_s$ on subdomain $s$. -/
abbrev localNeumannMatrix (A : Matrix I I ℝ) (s : Finset I) : Matrix s s ℝ :=
  neumannModifiedMatrix (localStiffness A s)

/-- Symmetry of `localNeumannMatrix A s` when `A` is symmetric. -/
theorem isSymm_localNeumannMatrix {A : Matrix I I ℝ} (hA : A.IsSymm) (s : Finset I) :
    (localNeumannMatrix A s).IsSymm := isSymm_neumannModifiedMatrix (isSymm_localStiffness hA s)

/-- Positive semidefiniteness of `localNeumannMatrix A s` under nonpositive off-diagonals. -/
theorem posSemidef_localNeumannMatrix {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (s : Finset I) :
    (localNeumannMatrix A s).PosSemidef :=
  posSemidef_neumannModifiedMatrix (isSymm_localStiffness hA s) fun u v huv ↦ by
    rw [localStiffness_apply]; exact hoff u v (Subtype.coe_ne_coe.mpr huv)

/-- Diagonal entries $(\mathsf{S}_s)_{u, u} = (\widehat{\mathsf{A}}_s)_{u, u}$ of the local
weighting matrix on subdomain $s$. -/
def localWeightDiag (A : Matrix I I ℝ) (s : Finset I) (u : s) : ℝ := localNeumannMatrix A s u u

/-- Definitional unfolding of `localWeightDiag`. -/
theorem localWeightDiag_def (A : Matrix I I ℝ) (s : Finset I) (u : s) :
    localWeightDiag A s u = localNeumannMatrix A s u u := by rfl

/-- Subtype-erase off-diagonal row-sum formula for `localWeightDiag`. -/
theorem localWeightDiag_eq_neg_sum_erase (A : Matrix I I ℝ) (s : Finset I) (u : s) :
    localWeightDiag A s u = -∑ v ∈ Finset.univ.erase u, A u v := by
  change neumannModifiedMatrix (localStiffness A s) u u = _
  rw [neumannModifiedMatrix_apply_diag]; simp only [localStiffness_apply]

/-- `Finset.erase` off-diagonal row-sum formula
$\mathrm{localWeightDiag}(A, s, u) = -\sum_{v \in s \setminus \{u\}} A_{u, v}$. -/
theorem localWeightDiag_eq_neg_sum_finset_erase (A : Matrix I I ℝ) (s : Finset I) (u : s) :
    localWeightDiag A s u = -∑ v ∈ s.erase (u : I), A u v := by
  rw [localWeightDiag_eq_neg_sum_erase]
  have h1 := Finset.add_sum_erase Finset.univ (fun v : s ↦ A u v) (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase s (fun v : I ↦ A u v) u.2
  rw [← Finset.sum_coe_sort s] at h2; linarith

/-- Nonnegativity of `localWeightDiag A s u` under nonpositive off-diagonal entries. -/
theorem localWeightDiag_nonneg {A : Matrix I I ℝ} (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    (s : Finset I) (u : s) : 0 ≤ localWeightDiag A s u := by
  rw [localWeightDiag_eq_neg_sum_erase, neg_nonneg]
  exact Finset.sum_nonpos fun v hv ↦
    hoff u v (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hv).symm)

/-- The diagonal local weighting matrix $\mathsf{S}_s = \mathrm{diag}(\widehat{\mathsf{A}}_s)$. -/
def localWeightMatrix (A : Matrix I I ℝ) (s : Finset I) : Matrix s s ℝ :=
  Matrix.diagonal (localWeightDiag A s)

/-- Definitional unfolding of `localWeightMatrix`. -/
theorem localWeightMatrix_def (A : Matrix I I ℝ) (s : Finset I) :
    localWeightMatrix A s = Matrix.diagonal (localWeightDiag A s) := by rfl

/-- Symmetry of `localWeightMatrix A s`. -/
@[simp] theorem isSymm_localWeightMatrix (A : Matrix I I ℝ) (s : Finset I) :
    (localWeightMatrix A s).IsSymm := by exact Matrix.isSymm_diagonal _

/-- Quadratic form formula for `localWeightMatrix A s`. -/
theorem energyQuad_localWeightMatrix (A : Matrix I I ℝ) (s : Finset I) (y : s → ℝ) :
    Matrix.energyQuad (localWeightMatrix A s) y = ∑ u : s, localWeightDiag A s u * y u ^ 2 := by
  rw [Matrix.energyQuad_apply, localWeightMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `localWeightMatrix A s` under nonpositive off-diagonals. -/
theorem posSemidef_localWeightMatrix {A : Matrix I I ℝ} (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0)
    (s : Finset I) : (localWeightMatrix A s).PosSemidef := by
  rw [localWeightMatrix_def, Matrix.posSemidef_diagonal_iff]; exact localWeightDiag_nonneg hoff s

/-- Positive definiteness criterion for `localWeightMatrix A s`. -/
theorem posDef_localWeightMatrix_iff (A : Matrix I I ℝ) (s : Finset I) :
    (localWeightMatrix A s).PosDef ↔ ∀ u : s, 0 < localWeightDiag A s u := by
  rw [localWeightMatrix_def, Matrix.posDef_diagonal_iff]

/-- Upper quadratic-form bound
$y^{\intercal} \widehat{\mathsf{A}}_s y \le 2\, y^{\intercal} \mathsf{S}_s y$ for symmetric
matrices with nonpositive off-diagonal entries. -/
theorem energyQuad_localNeumannMatrix_le_two_mul_localWeightMatrix {A : Matrix I I ℝ}
    (hA : A.IsSymm) (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (s : Finset I) (y : s → ℝ) :
    Matrix.energyQuad (localNeumannMatrix A s) y ≤
      2 * Matrix.energyQuad (localWeightMatrix A s) y := by
  rw [energyQuad_neumannModifiedMatrix (isSymm_localStiffness hA s), energyQuad_localWeightMatrix]
  have hstep : ∑ u : s, ∑ v : s,
      (if u = v then 0 else -localStiffness A s u v) * (y u - y v) ^ 2 ≤
      ∑ u : s, ∑ v : s,
        (if u = v then 0 else -localStiffness A s u v) * (2 * (y u ^ 2 + y v ^ 2)) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y u + y v)]) ?_
    split_ifs with huv
    · exact le_rfl
    · rw [localStiffness_apply, neg_nonneg]; exact hoff u v (Subtype.coe_ne_coe.mpr huv)
  have hrow : ∀ u : s,
      ∑ v : s, (if u = v then 0 else -localStiffness A s u v) = localWeightDiag A s u := fun u ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      zero_add, localWeightDiag_eq_neg_sum_erase, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hv),
      localStiffness_apply]
  have hcol : ∀ v : s,
      ∑ u : s, (if u = v then 0 else -localStiffness A s u v) = localWeightDiag A s v := fun v ↦ by
    rw [← hrow v]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv, hA.apply]
  have hrhs : (1 / 2) * ∑ u : s, ∑ v : s,
      (if u = v then 0 else -localStiffness A s u v) * (2 * (y u ^ 2 + y v ^ 2)) =
      2 * ∑ u : s, localWeightDiag A s u * y u ^ 2 := by
    have hsplit : ∀ u v : s,
        (if u = v then 0 else -localStiffness A s u v) * (2 * (y u ^ 2 + y v ^ 2)) =
          2 * ((if u = v then 0 else -localStiffness A s u v) * y u ^ 2) +
          2 * ((if u = v then 0 else -localStiffness A s u v) * y v ^ 2) := fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hrow]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol]; ring
  linarith

/-- The global block-diagonal weighting matrix
$\mathsf{S} = \sum_i \mathsf{R}_i^{\intercal} \mathsf{S}_i \mathsf{R}_i$. -/
def globalWeightMatrix {ι : Type*} [Fintype ι] (A : Matrix I I ℝ) (Ω : ι → Finset I) :
    Matrix I I ℝ :=
  ∑ i, (subdomainRestriction (Ω i))ᵀ * localWeightMatrix A (Ω i) * subdomainRestriction (Ω i)

/-- Definitional unfolding of `globalWeightMatrix`. -/
theorem globalWeightMatrix_def {ι : Type*} [Fintype ι] (A : Matrix I I ℝ) (Ω : ι → Finset I) :
    globalWeightMatrix A Ω =
      ∑ i, (subdomainRestriction (Ω i))ᵀ * localWeightMatrix A (Ω i) *
        subdomainRestriction (Ω i) := by rfl

/-- Symmetry of `globalWeightMatrix A Ω`. -/
theorem isSymm_globalWeightMatrix {ι : Type*} [Fintype ι] (A : Matrix I I ℝ) (Ω : ι → Finset I) :
    (globalWeightMatrix A Ω).IsSymm := by
  rw [globalWeightMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_localWeightMatrix A (Ω i)).eq, Matrix.mul_assoc]

/-- Quadratic form of `globalWeightMatrix A Ω` on any global vector `v : I → ℝ`. -/
theorem energyQuad_globalWeightMatrix {ι : Type*} [Fintype ι]
    (A : Matrix I I ℝ) (Ω : ι → Finset I) (v : I → ℝ) :
    Matrix.energyQuad (globalWeightMatrix A Ω) v =
      ∑ i, Matrix.energyQuad (localWeightMatrix A (Ω i)) (subdomainRestriction (Ω i) *ᵥ v) := by
  rw [Matrix.energyQuad_apply, globalWeightMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.energyQuad_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Positive semidefiniteness of `globalWeightMatrix A Ω` from PSD local weights. -/
theorem posSemidef_globalWeightMatrix_of_local {ι : Type*} [Fintype ι]
    {A : Matrix I I ℝ} {Ω : ι → Finset I} (hs : ∀ i, (localWeightMatrix A (Ω i)).PosSemidef) :
    (globalWeightMatrix A Ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_globalWeightMatrix A Ω)) fun v ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply, energyQuad_globalWeightMatrix]
  exact Finset.sum_nonneg fun i _ ↦ (hs i).energyQuad_nonneg _

/-- Positive semidefiniteness of `globalWeightMatrix A Ω` under nonpositive off-diagonals. -/
theorem posSemidef_globalWeightMatrix {ι : Type*} [Fintype ι]
    {A : Matrix I I ℝ} (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (Ω : ι → Finset I) :
    (globalWeightMatrix A Ω).PosSemidef :=
  posSemidef_globalWeightMatrix_of_local fun i ↦ posSemidef_localWeightMatrix hoff (Ω i)

/-- Positive definiteness of `globalWeightMatrix A Ω` on a subdomain partition with PD local
weights. -/
theorem posDef_globalWeightMatrix {ι : Type*} [Fintype ι] {A : Matrix I I ℝ} {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef) :
    (globalWeightMatrix A Ω).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_globalWeightMatrix A Ω)) fun v hv ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply, energyQuad_globalWeightMatrix]
  have hex : ∃ i, subdomainRestriction (Ω i) *ᵥ v ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hv_eq := hpart.sum_prolongation_restriction v; simp [hzero] at hv_eq; exact hv hv_eq.symm
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ (hs i).energyQuad_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, (hs i₀).energyQuad_pos hi₀⟩

end LocalNeumannAndWeights

/-! ### 3. Block-Diagonal Norm Additivity and Global Energy Decomposition -/

section EnergyDecomposition

variable {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]

private lemma weightedNorm_sq_toLp_eq_energyQuad {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : n → ℝ) :
    Matrix.weightedNorm M (WithLp.toLp 2 v) ^ 2 = Matrix.energyQuad M v := by
  rw [Matrix.weightedNorm_sq_of_posSemidef hM, Matrix.inner_toEuclideanLin_eq_dotProduct,
    Matrix.energyQuad_apply]

/-- Block-diagonal quadratic-form additivity for pairwise disjoint subdomains. -/
theorem energyQuad_globalWeightMatrix_sum_prolongation_of_pairwiseDisjoint
    (A : Matrix I I ℝ) {Ω : ι → Finset I}
    (hdisj : ∀ i j, i ≠ j → Disjoint (Ω i) (Ω j)) (x : ∀ i, Ω i → ℝ) :
    Matrix.energyQuad (globalWeightMatrix A Ω) (∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x i) =
      ∑ i, Matrix.energyQuad (localWeightMatrix A (Ω i)) (x i) := by
  rw [energyQuad_globalWeightMatrix]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hres : subdomainRestriction (Ω k) *ᵥ (∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x i) = x k := by
    rw [Matrix.mulVec_sum, Finset.sum_eq_single k]
    · exact subdomainRestriction_mulVec_transpose_self (Ω k) (x k)
    · intro i _ hik; exact subdomainRestriction_mulVec_transpose_of_disjoint (hdisj k i hik.symm) _
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  rw [hres]

/-- Block-diagonal quadratic-form additivity on a non-overlapping subdomain partition:
$\left\|\sum_i \mathsf{R}_i^{\intercal} x_i\right\|_{\mathsf{S}}^2 =
\sum_i \|x_i\|_{\mathsf{S}_i}^2$. -/
theorem energyQuad_globalWeightMatrix_sum_prolongation (A : Matrix I I ℝ) {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (x : ∀ i, Ω i → ℝ) :
    Matrix.energyQuad (globalWeightMatrix A Ω) (∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x i) =
      ∑ i, Matrix.energyQuad (localWeightMatrix A (Ω i)) (x i) :=
  by exact energyQuad_globalWeightMatrix_sum_prolongation_of_pairwiseDisjoint A hpart.1 x

/-- `Matrix.weightedNorm` formulation of block-diagonal norm additivity when local weights are PSD.
-/
theorem weightedNorm_sq_globalWeightMatrix_sum_prolongation {A : Matrix I I ℝ} {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (hs : ∀ i, (localWeightMatrix A (Ω i)).PosSemidef)
    (x : ∀ i, Ω i → ℝ) :
    Matrix.weightedNorm (globalWeightMatrix A Ω)
      (WithLp.toLp 2 (∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x i)) ^ 2 =
      ∑ i, Matrix.weightedNorm (localWeightMatrix A (Ω i)) (WithLp.toLp 2 (x i)) ^ 2 := by
  rw [weightedNorm_sq_toLp_eq_energyQuad (posSemidef_globalWeightMatrix_of_local hs),
    energyQuad_globalWeightMatrix_sum_prolongation A hpart]
  exact Finset.sum_congr rfl fun i _ ↦ (weightedNorm_sq_toLp_eq_energyQuad (hs i) (x i)).symm

/-- Exact global-to-local quadratic-form decomposition for any symmetric matrix `A` on a
non-overlapping subdomain partition `Ω` into interior Neumann energies, global row-sum diagonal
terms, and inter-subdomain cut-edge terms. -/
theorem energyQuad_eq_sum_localNeumann_add_rowSum_add_cut [DecidableEq ι]
    {A : Matrix I I ℝ} (hA : A.IsSymm) {Ω : ι → Finset I}
    (hpart : IsSubdomainPartition Ω) (x : I → ℝ) :
    Matrix.energyQuad A x =
      (∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (subdomainRestriction (Ω i) *ᵥ x)) +
      (∑ j : I, (∑ k : I, A j k) * x j ^ 2) +
      (1 / 2) * ∑ i : ι, ∑ i' ∈ Finset.univ.erase i, ∑ u ∈ Ω i, ∑ v ∈ Ω i',
        (-A u v) * (x u - x v) ^ 2 := by
  have hglobal : Matrix.energyQuad A x =
      Matrix.energyQuad (neumannModifiedMatrix A) x + ∑ j : I, (∑ k : I, A j k) * x j ^ 2 := by
    rw [Matrix.energyQuad_apply, Matrix.energyQuad_apply, neumannModifiedMatrix_def,
      Matrix.sub_mulVec, dotProduct_sub]
    have hdiag : dotProduct x (Matrix.diagonal (fun u ↦ ∑ v, A u v) *ᵥ x) =
        ∑ j : I, (∑ k : I, A j k) * x j ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag]; ring
  have hmod : Matrix.energyQuad (neumannModifiedMatrix A) x =
      (1 / 2) * ∑ u : I, ∑ v : I, (-A u v) * (x u - x v) ^ 2 := by
    rw [energyQuad_neumannModifiedMatrix hA]; congr 1
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with huv <;> [subst huv; skip] <;> simp
  have hpart_sum : ∀ f : I → ℝ, ∑ u : I, f u = ∑ i : ι, ∑ u ∈ Ω i, f u := fun f ↦ by
    conv_lhs => rw [← hpart.biUnion_univ]
    exact Finset.sum_biUnion fun i _ j _ hij ↦ hpart.1 i j hij
  have hdouble : ∑ u : I, ∑ v : I, (-A u v) * (x u - x v) ^ 2 =
      (∑ i : ι, ∑ u ∈ Ω i, ∑ v ∈ Ω i, (-A u v) * (x u - x v) ^ 2) +
      (∑ i : ι, ∑ i' ∈ Finset.univ.erase i, ∑ u ∈ Ω i, ∑ v ∈ Ω i',
        (-A u v) * (x u - x v) ^ 2) := by
    have hstep1 : ∑ u : I, ∑ v : I, (-A u v) * (x u - x v) ^ 2 =
        ∑ i : ι, ∑ u ∈ Ω i, ∑ i' : ι, ∑ v ∈ Ω i', (-A u v) * (x u - x v) ^ 2 := by
      rw [hpart_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ hpart_sum _
    have hstep2 : ∀ i : ι, (∑ u ∈ Ω i, ∑ i' : ι, ∑ v ∈ Ω i', (-A u v) * (x u - x v) ^ 2) =
        (∑ u ∈ Ω i, ∑ v ∈ Ω i, (-A u v) * (x u - x v) ^ 2) +
          ∑ i' ∈ Finset.univ.erase i, ∑ u ∈ Ω i, ∑ v ∈ Ω i', (-A u v) * (x u - x v) ^ 2 :=
      fun i ↦ by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ
          (fun i' ↦ ∑ u ∈ Ω i, ∑ v ∈ Ω i', (-A u v) * (x u - x v) ^ 2) (Finset.mem_univ i),
          Finset.sum_comm (s := Ω i)]
    rw [hstep1]; simp_rw [hstep2, Finset.sum_add_distrib]
  have hloc : ∀ i : ι,
      Matrix.energyQuad (localNeumannMatrix A (Ω i)) (subdomainRestriction (Ω i) *ᵥ x) =
        (1 / 2) * ∑ u ∈ Ω i, ∑ v ∈ Ω i, (-A u v) * (x u - x v) ^ 2 := fun i ↦ by
    rw [energyQuad_neumannModifiedMatrix (isSymm_localStiffness hA (Ω i)),
      ← Finset.sum_coe_sort (Ω i)]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_coe_sort (Ω i)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [hglobal, hmod, hdouble]; simp_rw [hloc, ← Finset.mul_sum]; ring

omit [Fintype ι] [DecidableEq I] in
/-- Every symmetric matrix `A` with nonpositive off-diagonals and nonnegative row sums is PSD. -/
theorem posSemidef_of_nonpos_offDiag_of_nonneg_rowSum {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k) :
    A.PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hA) fun x ↦ ?_
  rw [star_trivial]
  have hdecomp : dotProduct x (A *ᵥ x) =
      Matrix.energyQuad (neumannModifiedMatrix A) x + ∑ j : I, (∑ k : I, A j k) * x j ^ 2 := by
    rw [Matrix.energyQuad_apply, neumannModifiedMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
    have hdiag : dotProduct x (Matrix.diagonal (fun u ↦ ∑ v, A u v) *ᵥ x) =
        ∑ j : I, (∑ k : I, A j k) * x j ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag]; ring
  rw [hdecomp]
  exact add_nonneg ((posSemidef_neumannModifiedMatrix hA hoff).energyQuad_nonneg x)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hrow j) (sq_nonneg _))

/-- Sum of local Neumann energies is bounded by `Matrix.energyQuad A x` for symmetric `A` with
nonpositive off-diagonals and nonnegative row sums on a non-overlapping partition `Ω`. -/
theorem sum_energyQuad_localNeumannMatrix_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k)
    {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω) (x : I → ℝ) :
    ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (subdomainRestriction (Ω i) *ᵥ x) ≤
      Matrix.energyQuad A x := by
  classical
  rw [energyQuad_eq_sum_localNeumann_add_rowSum_add_cut hA hpart x]
  have hrow_nn : 0 ≤ ∑ j : I, (∑ k : I, A j k) * x j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hrow j) (sq_nonneg _)
  have hcut_nn : 0 ≤ (1 / 2) * ∑ i : ι, ∑ i' ∈ Finset.univ.erase i, ∑ u ∈ Ω i, ∑ v ∈ Ω i',
      (-A u v) * (x u - x v) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' hi' ↦
      Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ ?_)
    have huv : u ≠ v := fun heq ↦
      Finset.disjoint_left.mp (hpart.1 i i' (Finset.ne_of_mem_erase hi').symm) hu (heq ▸ hv)
    exact mul_nonneg (neg_nonneg.mpr (hoff u v huv)) (sq_nonneg _)
  linarith

/-- Subdomain decomposition with local Neumann energy stability under `hoff` and `hrow`. -/
theorem exists_subdomain_decomp_localNeumann_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k)
    {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω) (x : I → ℝ) :
    ∃ x_loc : ∀ i, Ω i → ℝ,
      x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (x_loc i) ≤ Matrix.energyQuad A x :=
  ⟨fun i ↦ subdomainRestriction (Ω i) *ᵥ x, (hpart.sum_prolongation_restriction x).symm,
    sum_energyQuad_localNeumannMatrix_le hA hoff hrow hpart x⟩

/-- `Matrix.weightedNorm` formulation of `exists_subdomain_decomp_localNeumann_le`. -/
theorem exists_subdomain_decomp_weightedNorm_localNeumann_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    (hoff : ∀ j k : I, j ≠ k → A j k ≤ 0) (hrow : ∀ j : I, 0 ≤ ∑ k : I, A j k)
    {Ω : ι → Finset I} (hpart : IsSubdomainPartition Ω) (x : I → ℝ) :
    ∃ x_loc : ∀ i, Ω i → ℝ,
      x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.weightedNorm (localNeumannMatrix A (Ω i)) (WithLp.toLp 2 (x_loc i)) ^ 2 ≤
          Matrix.weightedNorm A (WithLp.toLp 2 x) ^ 2 := by
  refine ⟨fun i ↦ subdomainRestriction (Ω i) *ᵥ x, (hpart.sum_prolongation_restriction x).symm, ?_⟩
  rw [weightedNorm_sq_toLp_eq_energyQuad
        (posSemidef_of_nonpos_offDiag_of_nonneg_rowSum hA hoff hrow),
    show ∑ i, Matrix.weightedNorm (localNeumannMatrix A (Ω i))
        (WithLp.toLp 2 (subdomainRestriction (Ω i) *ᵥ x)) ^ 2 =
      ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (subdomainRestriction (Ω i) *ᵥ x) from
      Finset.sum_congr rfl fun i _ ↦
        weightedNorm_sq_toLp_eq_energyQuad (posSemidef_localNeumannMatrix hA hoff (Ω i)) _]
  exact sum_energyQuad_localNeumannMatrix_le hA hoff hrow hpart x

end EnergyDecomposition

end Papers.arxiv_2606_04864
