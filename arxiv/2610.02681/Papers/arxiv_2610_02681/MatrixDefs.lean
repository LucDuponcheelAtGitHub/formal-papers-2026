module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v2), https://arxiv.org/abs/2610.02681v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.PDE.FullyNonlinear.SpectralTrace
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.SpectralPart
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Matrix Bridges, Ordered Eigenvalues, Spectral Parts, and Subspace Trace Helpers

This module provides paper-specific matrix bridges on top of canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers for `arXiv:2610.02681v2`, proved entirely under standard Lean axioms:

* **Bridges for canonical matrix carriers** (`SimpleGraph.allOnesMatrix`, `Matrix.frobInner`,
  `PaperLib.Matrix.frobNorm`, `Matrix.l2OpNorm`, `Matrix.IsHermitian.posPart`,
  `Matrix.IsHermitian.negPart`, `PaperLib.FullyNonlinearElliptic.subspaceProjMatrix`,
  `PaperLib.FullyNonlinearElliptic.subspaceTrace`):
  `posSemidef_allOnesMatrix`, `frobInner_nonneg_of_posSemidef`, `frobNorm_sub_sq_le_two_mul`,
  `frobNorm_submatrix_le`, `l2OpNorm_le_frobNorm`, `l2OpNorm_le_of_eigenvalues₀_abs_le`,
  `subspaceTrace_nonneg_of_posSemidef`, `subspaceTrace_mono_of_posSemidef`,
  `abs_subspaceTrace_le`, and `subspaceTrace_eq_trace_of_range_le`.
* **Ordered eigenvalues and Rayleigh's principle** (`leastEigenvalue`, `secondEigenvalue`,
  `graphLeastEigenvalue`, `graphSecondEigenvalue`), quadratic-form characterizations, Weyl's
  perturbation inequality for the least eigenvalue, spectral Frobenius/trace/operator-norm bounds,
  and graph-isomorphism invariance.
* **Positive semidefinite Gram realizations**: `abs_apply_le_sqrt_diag_mul_diag`,
  `exists_gram_vectors_of_posSemidef_rank_le`, and `trace_le_rank_mul_l2OpNorm_of_posSemidef`.
-/

public section

namespace Papers.arxiv_2610_02681

open scoped Matrix Real

/-! ### Bridges for All-Ones Matrix, Frobenius Inner Product, Frobenius Norm, and `l2OpNorm` -/

theorem allOnesMatrix_eq_vecMulVec (V : Type*) :
    SimpleGraph.allOnesMatrix V ℝ =
      Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

theorem isHermitian_allOnesMatrix {V : Type*} :
    (SimpleGraph.allOnesMatrix V ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_allOnesMatrix V ℝ)

theorem posSemidef_allOnesMatrix {V : Type*} :
    (SimpleGraph.allOnesMatrix V ℝ).PosSemidef := by
  refine ⟨isHermitian_allOnesMatrix, fun x ↦ ?_⟩
  have h : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * SimpleGraph.allOnesMatrix V ℝ i j * xj) =
      (x.sum fun _ xi ↦ xi) * (x.sum fun _ xj ↦ xj) := by
    simp only [SimpleGraph.allOnesMatrix_apply, star_trivial, mul_one, ← Finsupp.mul_sum,
      ← Finsupp.sum_mul]
  rw [h]
  exact mul_self_nonneg _

theorem frobInner_sum_left {V ι : Type*} [Fintype V] (s : Finset ι)
    (f : ι → Matrix V V ℝ) (M' : Matrix V V ℝ) :
    Matrix.frobInner (∑ a ∈ s, f a) M' = ∑ a ∈ s, Matrix.frobInner (f a) M' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem frobInner_sum_right {V ι : Type*} [Fintype V] (M : Matrix V V ℝ) (s : Finset ι)
    (f : ι → Matrix V V ℝ) :
    Matrix.frobInner M (∑ a ∈ s, f a) = ∑ a ∈ s, Matrix.frobInner M (f a) := by
  rw [Matrix.frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun a _ ↦ Matrix.frobInner_comm _ _

theorem frobInner_eq_trace_transpose_mul {V : Type*} [Fintype V] (M M' : Matrix V V ℝ) :
    Matrix.frobInner M M' = (Mᵀ * M').trace := by
  rw [Matrix.frobInner_def, Matrix.trace_mul_comm M M'ᵀ, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]

theorem frobInner_eq_trace_mul_of_isSymm_left {V : Type*} [Fintype V]
    {M M' : Matrix V V ℝ} (hM : M.IsSymm) :
    Matrix.frobInner M M' = (M * M').trace := by
  rw [frobInner_eq_trace_transpose_mul, hM.eq]

theorem frobInner_eq_trace_mul {V : Type*} [Fintype V]
    {M M' : Matrix V V ℝ} (hM' : M'.IsSymm) :
    Matrix.frobInner M M' = (M * M').trace := by
  rw [Matrix.frobInner_def, hM'.eq]

theorem frobInner_vecMulVec_right {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x y : V → ℝ) :
    Matrix.frobInner M (Matrix.vecMulVec x y) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.frobInner_eq_sum, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem frobInner_nonneg_of_posSemidef {V : Type*} [Fintype V]
    {M M' : Matrix V V ℝ} (hM : M.PosSemidef) (hM' : M'.PosSemidef) :
    0 ≤ Matrix.frobInner M M' := by
  have hM'_symm : M'.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM'.isHermitian
  rw [frobInner_eq_trace_mul hM'_symm]
  exact Matrix.trace_mul_nonneg_of_posSemidef hM hM'

theorem frobNorm_sq_eq_frobInner {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    PaperLib.Matrix.frobNorm M ^ 2 = Matrix.frobInner M M := by
  rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, Matrix.frobInner_eq_sum]
  simp only [sq]

theorem abs_frobInner_le_frobNorm_mul_frobNorm {V : Type*} [Fintype V] (M M' : Matrix V V ℝ) :
    |Matrix.frobInner M M'| ≤ PaperLib.Matrix.frobNorm M * PaperLib.Matrix.frobNorm M' := by
  open scoped Matrix.Norms.Frobenius in
  simpa [← PaperLib.Matrix.frobNorm_eq_frobenius_norm] using
    Matrix.abs_frobInner_le_norm_mul_norm M M'

theorem frobInner_le_frobNorm_mul_frobNorm {V : Type*} [Fintype V] (M M' : Matrix V V ℝ) :
    Matrix.frobInner M M' ≤ PaperLib.Matrix.frobNorm M * PaperLib.Matrix.frobNorm M' :=
  (le_abs_self _).trans (abs_frobInner_le_frobNorm_mul_frobNorm M M')

theorem frobNorm_add_le {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    PaperLib.Matrix.frobNorm (A + B) ≤ PaperLib.Matrix.frobNorm A + PaperLib.Matrix.frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [PaperLib.Matrix.frobNorm_eq_frobenius_norm] using norm_add_le A B

theorem frobNorm_sub_le {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    PaperLib.Matrix.frobNorm (A - B) ≤ PaperLib.Matrix.frobNorm A + PaperLib.Matrix.frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [PaperLib.Matrix.frobNorm_eq_frobenius_norm] using norm_sub_le A B

theorem frobNorm_add_sq_le_two_mul {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    PaperLib.Matrix.frobNorm (A + B) ^ 2 ≤
      2 * PaperLib.Matrix.frobNorm A ^ 2 + 2 * PaperLib.Matrix.frobNorm B ^ 2 := by
  rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, PaperLib.Matrix.frobNorm_sq_eq_sum_sq,
    PaperLib.Matrix.frobNorm_sq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : 0 ≤ (A i j - B i j) ^ 2 := sq_nonneg _
  simp only [Matrix.add_apply]
  nlinarith

theorem frobNorm_sub_sq_le_two_mul {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    PaperLib.Matrix.frobNorm (A - B) ^ 2 ≤
      2 * PaperLib.Matrix.frobNorm A ^ 2 + 2 * PaperLib.Matrix.frobNorm B ^ 2 := by
  have hneg : PaperLib.Matrix.frobNorm (-B) = PaperLib.Matrix.frobNorm B := by
    simp [PaperLib.Matrix.frobNorm_def]
  simpa [sub_eq_add_neg, hneg] using frobNorm_add_sq_le_two_mul A (-B)

theorem frobNorm_submatrix_le {U V : Type*} [Fintype U] [Fintype V]
    (M : Matrix V V ℝ) {f : U → V} (hf : Function.Injective f) :
    PaperLib.Matrix.frobNorm (M.submatrix f f) ≤ PaperLib.Matrix.frobNorm M := by
  classical
  have hsq : PaperLib.Matrix.frobNorm (M.submatrix f f) ^ 2 ≤ PaperLib.Matrix.frobNorm M ^ 2 := by
    rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, PaperLib.Matrix.frobNorm_sq_eq_sum_sq,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let emb : U × U ↪ V × V := ⟨Prod.map f f, hf.prodMap hf⟩
    calc ∑ p : U × U, (M.submatrix f f p.1 p.2) ^ 2
        = ∑ q ∈ Finset.univ.map emb, (M q.1 q.2) ^ 2 := by
          rw [Finset.sum_map]
          rfl
      _ ≤ ∑ q : V × V, (M q.1 q.2) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  simpa [Real.sqrt_sq (PaperLib.Matrix.frobNorm_nonneg _)] using Real.sqrt_le_sqrt hsq

theorem l2OpNorm_eq_norm_toEuclideanCLM {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    Matrix.l2OpNorm M = ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M‖ := by
  rfl

section L2OpNormAPI

open scoped Matrix.Norms.L2Operator

theorem norm_toEuclideanLin_apply_le_l2OpNorm {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    ‖Matrix.toEuclideanLin M x‖ ≤ Matrix.l2OpNorm M * ‖x‖ :=
  (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M).le_opNorm x

theorem abs_dotProduct_mulVec_le_l2OpNorm {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : V → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ Matrix.l2OpNorm M * (x ⬝ᵥ x) := by
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hinner : x ⬝ᵥ (M *ᵥ x) = inner ℝ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M u) :=
    (Matrix.inner_toEuclideanCLM M u u).symm
  have hnorm_sq : ‖u‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, dotProduct, sq]
  calc |x ⬝ᵥ (M *ᵥ x)|
      = |inner ℝ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M u)| := by rw [hinner]
    _ ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (Matrix.l2OpNorm M * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le_l2OpNorm M u) (norm_nonneg u)
    _ = Matrix.l2OpNorm M * ‖u‖ ^ 2 := by ring
    _ = Matrix.l2OpNorm M * (x ⬝ᵥ x) := by rw [hnorm_sq]

theorem l2OpNorm_le_of_forall_norm_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : EuclideanSpace ℝ V, ‖Matrix.toEuclideanLin M x‖ ≤ B * ‖x‖) :
    Matrix.l2OpNorm M ≤ B :=
  (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) M).opNorm_le_bound hB h

theorem l2OpNorm_le_frobNorm {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    Matrix.l2OpNorm M ≤ PaperLib.Matrix.frobNorm M := by
  simpa [PaperLib.Matrix.maxSingularValue_eq_opNorm, Matrix.l2OpNorm_def] using
    PaperLib.Matrix.maxSingularValue_le_frobNorm M

end L2OpNormAPI

/-! ### Ordered Eigenvalues, Rayleigh's Principle, and Spectral Identities -/

/-- The least eigenvalue `λ_n(M)` of a real symmetric matrix on a nonempty finite index type
(defaulting to `0` if `M` is not symmetric or `V` is empty). -/
noncomputable def leastEigenvalue {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ := by
  classical
  exact if hM : M.IsHermitian then
    if hpos : 0 < Fintype.card V then
      hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
    else 0
  else 0

theorem leastEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    leastEigenvalue M =
      if hM : M.IsHermitian then
        if hpos : 0 < Fintype.card V then
          hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
        else 0
      else 0 := by
  unfold leastEigenvalue
  congr!

/-- The second largest eigenvalue `λ_2(M)` of a real symmetric matrix on at least two vertices
(defaulting to `0` if `M` is not symmetric or `Fintype.card V < 2`). -/
noncomputable def secondEigenvalue {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ := by
  classical
  exact if hM : M.IsHermitian then
    if h2 : 2 ≤ Fintype.card V then
      hM.eigenvalues₀ ⟨1, h2⟩
    else 0
  else 0

theorem secondEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    secondEigenvalue M =
      if hM : M.IsHermitian then
        if h2 : 2 ≤ Fintype.card V then
          hM.eigenvalues₀ ⟨1, h2⟩
        else 0
      else 0 := by
  unfold secondEigenvalue
  congr!

/-- The least adjacency eigenvalue `λ_n(G)` of a finite simple graph. -/
noncomputable def graphLeastEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact leastEigenvalue (G.adjMatrix ℝ)

theorem graphLeastEigenvalue_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphLeastEigenvalue G = leastEigenvalue (G.adjMatrix ℝ) := by
  unfold graphLeastEigenvalue
  congr!

/-- The second largest adjacency eigenvalue `λ_2(G)` of a finite simple graph. -/
noncomputable def graphSecondEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact secondEigenvalue (G.adjMatrix ℝ)

theorem graphSecondEigenvalue_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSecondEigenvalue G = secondEigenvalue (G.adjMatrix ℝ) := by
  unfold graphSecondEigenvalue
  congr!

theorem leastEigenvalue_eq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    leastEigenvalue M =
      hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [leastEigenvalue_def]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  split_ifs
  rfl

theorem secondEigenvalue_eq_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (h2 : 2 ≤ Fintype.card V) :
    secondEigenvalue M = hM.eigenvalues₀ ⟨1, h2⟩ := by
  rw [secondEigenvalue_def]
  split_ifs
  rfl

private theorem leastEigenvalue_mul_dotProduct_le {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) :
    leastEigenvalue M * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  classical
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [leastEigenvalue_eq_eigenvalues₀ hH]
  let hS := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hH
  let hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let w := hS.eigenvectorBasis hn
  let kLast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hparseval : ∑ i : Fin (Fintype.card V), ‖w.repr u i‖ ^ 2 = x ⬝ᵥ x := by
    rw [← EuclideanSpace.norm_sq_eq (w.repr u), w.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp [u, dotProduct, sq]
  have hinner : RCLike.re (inner ℝ (Matrix.toEuclideanLin M u) u) = x ⬝ᵥ (M *ᵥ x) := by
    rw [RCLike.re_to_real, real_inner_comm]
    exact Matrix.inner_toEuclideanCLM M u u
  calc hH.eigenvalues₀ kLast * (x ⬝ᵥ x)
      = ∑ i : Fin (Fintype.card V), hH.eigenvalues₀ kLast * ‖w.repr u i‖ ^ 2 := by
        rw [← hparseval, Finset.mul_sum]
    _ ≤ ∑ i : Fin (Fintype.card V), hS.eigenvalues hn i * ‖w.repr u i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt)) (sq_nonneg _)
    _ = RCLike.re (inner ℝ (Matrix.toEuclideanLin M u) u) :=
        (hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn u).symm
    _ = x ⬝ᵥ (M *ᵥ x) := hinner

/-- Rayleigh's principle for the least eigenvalue of a real symmetric matrix. -/
theorem leastEigenvalue_le_rayleigh {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) {x : V → ℝ} (hx : x ≠ 0) :
    leastEigenvalue M ≤ (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x) := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  have hne : Nonempty V := ⟨v⟩
  have hpos : 0 < x ⬝ᵥ x :=
    lt_of_lt_of_le (mul_self_pos.mpr hv)
      (Finset.single_le_sum (fun u _ ↦ mul_self_nonneg (x u)) (Finset.mem_univ v))
  exact (le_div_iff₀ hpos).mpr (leastEigenvalue_mul_dotProduct_le hM x)

theorem le_leastEigenvalue_iff_forall_quadForm {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) {c : ℝ} :
    c ≤ leastEigenvalue M ↔ ∀ x : V → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  constructor
  · intro hc x
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    exact (mul_le_mul_of_nonneg_right hc hxx).trans (leastEigenvalue_mul_dotProduct_le hM x)
  · intro h
    classical
    have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    rw [leastEigenvalue_eq_eigenvalues₀ hH]
    let kLast : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) kLast
    let x : V → ℝ := ⇑(hH.eigenvectorBasis j)
    have hx_norm : x ⬝ᵥ x = 1 := by
      have hsq : ‖hH.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [x, dotProduct, sq] using hsq
    have hx_eig : x ⬝ᵥ (M *ᵥ x) = hH.eigenvalues₀ kLast := by
      rw [← hH.eigenvalues_apply_equivOfCardEq kLast]
      calc x ⬝ᵥ (M *ᵥ x)
          = x ⬝ᵥ (hH.eigenvalues j • x) := by rw [hH.mulVec_eigenvectorBasis j]
        _ = hH.eigenvalues j * (x ⬝ᵥ x) := by rw [dotProduct_smul, smul_eq_mul]
        _ = hH.eigenvalues j := by rw [hx_norm, mul_one]
    have hspec := h x
    rw [hx_norm, mul_one, hx_eig] at hspec
    exact hspec

theorem leastEigenvalue_ge_of_posSemidef_add_smul_one {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsSymm) {c : ℝ}
    (hpsd : (M + c • (1 : Matrix V V ℝ)).PosSemidef) :
    -c ≤ leastEigenvalue M := by
  rw [le_leastEigenvalue_iff_forall_quadForm hM]
  intro x
  have hq : 0 ≤ x ⬝ᵥ ((M + c • (1 : Matrix V V ℝ)) *ᵥ x) := by
    simpa using hpsd.dotProduct_mulVec_nonneg x
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hq
  linarith

/-- Weyl's perturbation lower bound for the least eigenvalue:
`λ_n(M - M') ≥ λ_n(M) - Matrix.l2OpNorm M'`. -/
theorem leastEigenvalue_sub_ge {V : Type*} [Fintype V] [DecidableEq V]
    {M M' : Matrix V V ℝ} (hM : M.IsSymm) (hM' : M'.IsSymm) :
    leastEigenvalue M - Matrix.l2OpNorm M' ≤ leastEigenvalue (M - M') := by
  open scoped Matrix.Norms.L2Operator in
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have hH' : M'.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM'
  have hSub : (M - M').IsHermitian := hH.sub hH'
  by_cases hne : Nonempty V
  · rw [leastEigenvalue_eq_eigenvalues₀ hH, leastEigenvalue_eq_eigenvalues₀ hSub]
    let kLast : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hweyl := hH.abs_eigenvalues₀_sub_le_norm hSub kLast
    rw [sub_sub_cancel] at hweyl
    have hle := (abs_le.mp hweyl).2
    change hH.eigenvalues₀ kLast - hSub.eigenvalues₀ kLast ≤ Matrix.l2OpNorm M' at hle
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hM'0 : M' = 0 := Subsingleton.elim _ _
    rw [leastEigenvalue_def, leastEigenvalue_def, hM'0, Matrix.l2OpNorm_zero]
    simp

/-- Spectral sum expansion `M = ∑ i, λ_i • z_i z_iᵀ` of a real symmetric matrix. -/
theorem spectral_sum_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∑ i : V, hM.eigenvalues i •
      Matrix.vecMulVec ⇑(hM.eigenvectorBasis i) ⇑(hM.eigenvectorBasis i) = M := by
  let U : Matrix V V ℝ := (hM.eigenvectorUnitary : Matrix V V ℝ)
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hstar : ∀ a b : V, (star U) a b = U b a := fun _ _ ↦ rfl
  ext p q
  conv_rhs => rw [hspec]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, hstar, U,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem trace_eq_sum_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    M.trace = ∑ i : Fin (Fintype.card V), hM.eigenvalues₀ i := by
  rw [hM.trace_eq_sum_eigenvalues]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ hM.eigenvalues_apply_equivOfCardEq i

theorem frobNorm_sq_eq_sum_eigenvalues₀_sq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    PaperLib.Matrix.frobNorm M ^ 2 = ∑ i : Fin (Fintype.card V), (hM.eigenvalues₀ i) ^ 2 := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  rw [frobNorm_sq_eq_frobInner, frobInner_eq_trace_mul hsymm]
  let U : Matrix V V ℝ := (hM.eigenvectorUnitary : Matrix V V ℝ)
  have hstarU : star U * U = 1 := (Unitary.mem_iff.mp hM.eigenvectorUnitary.prop).1
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hM2 : (M * M).trace = ∑ j : V, (hM.eigenvalues j) ^ 2 := by
    calc (M * M).trace
        = ((U * Matrix.diagonal hM.eigenvalues * star U) *
            (U * Matrix.diagonal hM.eigenvalues * star U)).trace := by rw [← hspec]
      _ = (U * Matrix.diagonal hM.eigenvalues * (star U * U) *
            Matrix.diagonal hM.eigenvalues * star U).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal hM.eigenvalues * Matrix.diagonal hM.eigenvalues) *
            star U).trace := by
          rw [hstarU, Matrix.mul_one, Matrix.mul_assoc U]
      _ = ((star U * U) *
            (Matrix.diagonal hM.eigenvalues * Matrix.diagonal hM.eigenvalues)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (Matrix.diagonal fun j ↦ (hM.eigenvalues j) ^ 2).trace := by
          rw [hstarU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          simp [sq]
      _ = ∑ j : V, (hM.eigenvalues j) ^ 2 := Matrix.trace_diagonal _
  rw [hM2]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hM.eigenvalues_apply_equivOfCardEq]

theorem abs_eigenvalues₀_le_l2OpNorm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    |hM.eigenvalues₀ i| ≤ Matrix.l2OpNorm M := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let x : V → ℝ := ⇑(hM.eigenvectorBasis j)
  have hx_norm : x ⬝ᵥ x = 1 := by
    have hsq : ‖hM.eigenvectorBasis j‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [x, dotProduct, sq] using hsq
  have hx_eig : x ⬝ᵥ (M *ᵥ x) = hM.eigenvalues₀ i := by
    rw [← hM.eigenvalues_apply_equivOfCardEq i]
    calc x ⬝ᵥ (M *ᵥ x)
        = x ⬝ᵥ (hM.eigenvalues j • x) := by rw [hM.mulVec_eigenvectorBasis j]
      _ = hM.eigenvalues j * (x ⬝ᵥ x) := by rw [dotProduct_smul, smul_eq_mul]
      _ = hM.eigenvalues j := by rw [hx_norm, mul_one]
  simpa [hx_eig, hx_norm] using abs_dotProduct_mulVec_le_l2OpNorm M x

theorem l2OpNorm_le_of_eigenvalues₀_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {B : ℝ}
    (heig : ∀ i : Fin (Fintype.card V), |hM.eigenvalues₀ i| ≤ B) (hB : 0 ≤ B) :
    Matrix.l2OpNorm M ≤ B := by
  refine l2OpNorm_le_of_forall_norm_mulVec_le hB fun x ↦ ?_
  let hS := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM
  let hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let w := hS.eigenvectorBasis hn
  have hw : ∀ i : Fin (Fintype.card V), Matrix.toEuclideanLin M (w i) = hM.eigenvalues₀ i • w i :=
    fun i ↦ hS.apply_eigenvectorBasis hn i
  have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (Matrix.toEuclideanLin M) w hw x]
    have hparseval : ∑ i : Fin (Fintype.card V), ‖w.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq (w.repr x), w.repr.norm_map]
    calc ∑ i : Fin (Fintype.card V), ‖hM.eigenvalues₀ i‖ ^ 2 * ‖w.repr x i‖ ^ 2
        ≤ ∑ i : Fin (Fintype.card V), B ^ 2 * ‖w.repr x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using heig i)
      _ = B ^ 2 * ∑ i : Fin (Fintype.card V), ‖w.repr x i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (B * ‖x‖) ^ 2 := by rw [hparseval, mul_pow]
  have hnn : 0 ≤ B * ‖x‖ := mul_nonneg hB (norm_nonneg x)
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

private theorem eigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB
  rfl

private theorem eigenvalues₀_reindex_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {M : Matrix V V ℝ} (e : V ≃ W)
    (hM : M.IsHermitian) (hRe : (M.reindex e e).IsHermitian)
    (i : Fin (Fintype.card V)) :
    hRe.eigenvalues₀ (Fin.cast (Fintype.card_congr e) i) = hM.eigenvalues₀ i := by
  have hlist : List.ofFn hRe.eigenvalues₀ = List.ofFn hM.eigenvalues₀ := by
    rw [← hRe.sort_roots_charpoly_eq_eigenvalues₀, ← hM.sort_roots_charpoly_eq_eigenvalues₀,
      Matrix.charpoly_reindex]
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  have hiW : i.1 < Fintype.card W := by rw [← Fintype.card_congr e]; exact i.isLt
  simp only [List.getElem?_ofFn, hiW, i.isLt, ↓reduceDIte] at hget
  exact Option.some.inj hget

theorem Iso.graphLeastEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphLeastEigenvalue G = graphLeastEigenvalue H := by
  classical
  rw [graphLeastEigenvalue_def, graphLeastEigenvalue_def]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hG : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hH : (H.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr H.isSymm_adjMatrix
  by_cases hne : Nonempty V
  · have hneW : Nonempty W := hne.map e
    rw [leastEigenvalue_eq_eigenvalues₀ hG, leastEigenvalue_eq_eigenvalues₀ hH]
    have hre : (G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℝ :=
      e.reindex_adjMatrix ℝ
    have hReH : ((G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv).IsHermitian := hre ▸ hH
    let iV : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have key := eigenvalues₀_reindex_eq e.toEquiv hG hReH iV
    rw [eigenvalues₀_congr hre hReH hH] at key
    convert key.symm using 2
    ext
    simp [iV, hcard]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcardW0 : ¬ 0 < Fintype.card W := by rw [← hcard]; simp
    rw [leastEigenvalue_def, leastEigenvalue_def]
    simp [hcardW0]

theorem Iso.graphSecondEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphSecondEigenvalue G = graphSecondEigenvalue H := by
  classical
  rw [graphSecondEigenvalue_def, graphSecondEigenvalue_def]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hG : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hH : (H.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr H.isSymm_adjMatrix
  by_cases h2 : 2 ≤ Fintype.card V
  · have h2W : 2 ≤ Fintype.card W := hcard ▸ h2
    rw [secondEigenvalue_eq_eigenvalues₀ hG h2, secondEigenvalue_eq_eigenvalues₀ hH h2W]
    have hre : (G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℝ :=
      e.reindex_adjMatrix ℝ
    have hReH : ((G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv).IsHermitian := hre ▸ hH
    have key := eigenvalues₀_reindex_eq e.toEquiv hG hReH ⟨1, h2⟩
    rw [eigenvalues₀_congr hre hReH hH] at key
    simpa using key.symm
  · have h2W : ¬ 2 ≤ Fintype.card W := hcard ▸ h2
    rw [secondEigenvalue_def, secondEigenvalue_def]
    simp [h2, h2W]

/-! ### Spectral Part Bridges -/

theorem frobInner_posPart_negPart {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    Matrix.frobInner hM.posPart hM.negPart = 0 := by
  rw [frobInner_eq_trace_mul (Matrix.isHermitian_iff_isSymm.mp hM.negPart_isHermitian),
    hM.posPart_mul_negPart, Matrix.trace_zero]

theorem posSquareEnergy_eq_frobNorm_sq_posPart {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    hM.posSquareEnergy = PaperLib.Matrix.frobNorm hM.posPart ^ 2 := by
  rw [hM.posSquareEnergy_eq_trace_posPart_sq, frobNorm_sq_eq_frobInner,
    frobInner_eq_trace_transpose_mul]

theorem frobInner_posPart_self {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    Matrix.frobInner M hM.posPart = PaperLib.Matrix.frobNorm hM.posPart ^ 2 := by
  rw [← posSquareEnergy_eq_frobNorm_sq_posPart hM, hM.posSquareEnergy_eq_trace_mul_posPart,
    frobInner_eq_trace_transpose_mul, Matrix.isHermitian_iff_isSymm.mp hM |>.eq]

/-! ### PSD Gram Vectors and Subspace Trace Bridges -/

theorem diag_nonneg_of_posSemidef {V : Type*} {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (i : V) :
    0 ≤ M i i :=
  hM.diag_nonneg

theorem abs_apply_le_sqrt_diag_mul_diag {V : Type*} {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (i j : V) :
    |M i j| ≤ √(M i i * M j j) := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hdet : 0 ≤ (M.submatrix ![i, j] ![i, j]).det := (hM.submatrix ![i, j]).det_nonneg
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
  rw [hsymm.apply i j, ← sq] at hdet
  have hsq : (M i j) ^ 2 ≤ M i i * M j j := by linarith
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- Any positive semidefinite matrix of rank at most `r` is the Gram matrix of vectors in
`EuclideanSpace ℝ (Fin r)` whose squared norms sum to `M.trace`. -/
theorem exists_gram_vectors_of_posSemidef_rank_le {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) {r : ℕ} (hr : M.rank ≤ r) :
    ∃ z : V → EuclideanSpace ℝ (Fin r),
      (∀ i j : V, M i j = inner ℝ (z i) (z j)) ∧ ∑ i : V, ‖z i‖ ^ 2 = M.trace := by
  classical
  let n := Fintype.card V
  let hH := hM.isHermitian
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
  let z : V → EuclideanSpace ℝ (Fin r) := fun i ↦
    WithLp.toLp 2 fun t : Fin r ↦
      if ht : t.1 < n then
        √(hH.eigenvalues₀ ⟨t.1, ht⟩) * ⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) i
      else 0
  have hgram : ∀ i j : V, M i j = inner ℝ (z i) (z j) := by
    intro i j
    have hMij : M i j = ∑ k : Fin n, hH.eigenvalues₀ k *
        (⇑(hH.eigenvectorBasis (e k)) i * ⇑(hH.eigenvectorBasis (e k)) j) := by
      conv_lhs => rw [← spectral_sum_vecMulVec hH]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hH.eigenvalues_apply_equivOfCardEq k]
    have hinner : inner ℝ (z i) (z j) = ∑ t : Fin r, (z i).ofLp t * (z j).ofLp t := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hMij, hinner]
    let term : ℕ → ℝ := fun m ↦
      if hm : m < n then
        hH.eigenvalues₀ ⟨m, hm⟩ *
          (⇑(hH.eigenvectorBasis (e ⟨m, hm⟩)) i * ⇑(hH.eigenvectorBasis (e ⟨m, hm⟩)) j)
      else 0
    have hterm_fin : ∀ k : Fin n, hH.eigenvalues₀ k *
        (⇑(hH.eigenvectorBasis (e k)) i * ⇑(hH.eigenvectorBasis (e k)) j) = term k.1 := by
      intro k
      simp only [term, k.isLt, ↓reduceDIte]
      rfl
    have hlhs : ∑ k : Fin n, hH.eigenvalues₀ k *
        (⇑(hH.eigenvectorBasis (e k)) i * ⇑(hH.eigenvectorBasis (e k)) j) =
        ∑ m ∈ Finset.range r, term m := by
      simp_rw [hterm_fin, Fin.sum_univ_eq_sum_range]
      rcases le_total r n with hrn | hnr
      · symm
        refine Finset.sum_subset (Finset.range_mono hrn) fun m hmn hmr ↦ ?_
        rw [Finset.mem_range] at hmn
        have hge : r ≤ m := Nat.not_lt.mp (Finset.mem_range.not.mp hmr)
        simp only [term, hmn, ↓reduceDIte]
        rw [hM.eigenvalues₀_eq_zero_of_rank_le hr ⟨m, hmn⟩ hge, zero_mul]
      · refine Finset.sum_subset (Finset.range_mono hnr) fun m hmr hmn ↦ ?_
        have hnot : ¬ m < n := Finset.mem_range.not.mp hmn
        simp [term, hnot]
    have hrhs : ∑ t : Fin r, (z i).ofLp t * (z j).ofLp t = ∑ m ∈ Finset.range r, term m := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [z, term]
      split_ifs with ht
      · have hnn : 0 ≤ hH.eigenvalues₀ ⟨t.1, ht⟩ := hM.eigenvalues₀_nonneg ⟨t.1, ht⟩
        calc (√(hH.eigenvalues₀ ⟨t.1, ht⟩) * ⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) i) *
              (√(hH.eigenvalues₀ ⟨t.1, ht⟩) * ⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) j)
            = (√(hH.eigenvalues₀ ⟨t.1, ht⟩) ^ 2) *
              (⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) i * ⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) j) :=
              by ring
          _ = hH.eigenvalues₀ ⟨t.1, ht⟩ *
              (⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) i * ⇑(hH.eigenvectorBasis (e ⟨t.1, ht⟩)) j) :=
              by rw [Real.sq_sqrt hnn]
      · ring
    rw [hlhs, hrhs]
  refine ⟨z, hgram, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hgram i i, real_inner_self_eq_norm_sq]

theorem trace_le_rank_mul_l2OpNorm_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    M.trace ≤ (M.rank : ℝ) * Matrix.l2OpNorm M := by
  let hH := hM.isHermitian
  rw [trace_eq_sum_eigenvalues₀ hH]
  let S : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < M.rank
  have hsum_eq : ∑ i : Fin (Fintype.card V), hH.eigenvalues₀ i = ∑ i ∈ S, hH.eigenvalues₀ i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_).symm
    have hge : M.rank ≤ i.1 := by simpa [S] using hiS
    exact hM.eigenvalues₀_eq_zero_of_rank_le (le_refl M.rank) i hge
  have hcard_le : S.card ≤ M.rank := by
    calc S.card
        = ((Finset.range (Fintype.card V)).filter (· < M.rank)).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi, i.isLt]
          · simp only [Finset.mem_filter, Finset.mem_range] at hm
            exact ⟨⟨m, hm.1⟩, by simp [S, hm.2], rfl⟩
      _ ≤ (Finset.range M.rank).card := by
          refine Finset.card_le_card fun m hm ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          exact hm.2
      _ = M.rank := Finset.card_range M.rank
  rw [hsum_eq]
  calc ∑ i ∈ S, hH.eigenvalues₀ i
      ≤ ∑ _ ∈ S, Matrix.l2OpNorm M := Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (abs_eigenvalues₀_le_l2OpNorm hH i)
    _ = (S.card : ℝ) * Matrix.l2OpNorm M := by simp
    _ ≤ (M.rank : ℝ) * Matrix.l2OpNorm M :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Matrix.l2OpNorm_nonneg M)

theorem frobNorm_subspaceProjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) :
    PaperLib.Matrix.frobNorm (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W) =
      √(Module.finrank ℝ W : ℝ) := by
  have hsymm := PaperLib.FullyNonlinearElliptic.subspaceProjMatrix_isSymm W
  have hsq : PaperLib.Matrix.frobNorm (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W) ^ 2 =
      (Module.finrank ℝ W : ℝ) := by
    rw [frobNorm_sq_eq_frobInner, frobInner_eq_trace_mul hsymm,
      PaperLib.FullyNonlinearElliptic.subspaceProjMatrix_mul_self,
      PaperLib.FullyNonlinearElliptic.trace_subspaceProjMatrix]
  rw [← Real.sqrt_sq (PaperLib.Matrix.frobNorm_nonneg _), hsq]

theorem subspaceTrace_eq_frobInner {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) (M : Matrix V V ℝ) :
    PaperLib.FullyNonlinearElliptic.subspaceTrace W M =
      Matrix.frobInner (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W) M := by
  rw [PaperLib.FullyNonlinearElliptic.subspaceTrace_def, frobInner_eq_trace_mul_of_isSymm_left
    (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix_isSymm W)]

theorem subspaceTrace_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) (z : V → ℝ) :
    PaperLib.FullyNonlinearElliptic.subspaceTrace W (Matrix.vecMulVec z z) =
      ‖W.starProjection (WithLp.toLp 2 z)‖ ^ 2 := by
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 z
  rw [subspaceTrace_eq_frobInner, frobInner_vecMulVec_right]
  have hmul :
      PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W *ᵥ z = (W.starProjection u).ofLp :=
    PaperLib.FullyNonlinearElliptic.subspaceProjMatrix_mulVec W u
  rw [hmul]
  have hinner : z ⬝ᵥ (W.starProjection u).ofLp = inner ℝ u (W.starProjection u) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, u]
  calc z ⬝ᵥ (W.starProjection u).ofLp
      = inner ℝ u (W.starProjection u) := hinner
    _ = inner ℝ (W.starProjection u) u := by rw [real_inner_comm]
    _ = ‖W.orthogonalProjectionOnto u‖ ^ 2 := by
        simpa using Submodule.re_inner_starProjection_eq_normSq (K := W) u
    _ = ‖W.starProjection u‖ ^ 2 := rfl

theorem subspaceTrace_nonneg_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    0 ≤ PaperLib.FullyNonlinearElliptic.subspaceTrace W M := by
  rw [subspaceTrace_eq_frobInner]
  exact frobInner_nonneg_of_posSemidef
    (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix_posSemidef W) hM

theorem subspaceTrace_mono_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) {A B : Matrix V V ℝ}
    (hAB : (B - A).PosSemidef) :
    PaperLib.FullyNonlinearElliptic.subspaceTrace W A ≤
      PaperLib.FullyNonlinearElliptic.subspaceTrace W B := by
  have h := subspaceTrace_nonneg_of_posSemidef W hAB
  rw [PaperLib.FullyNonlinearElliptic.subspaceTrace_sub] at h
  linarith

theorem abs_subspaceTrace_le {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (EuclideanSpace ℝ V)) (M : Matrix V V ℝ) :
    |PaperLib.FullyNonlinearElliptic.subspaceTrace W M| ≤
      √(Module.finrank ℝ W : ℝ) * PaperLib.Matrix.frobNorm M := by
  simpa [subspaceTrace_eq_frobInner, frobNorm_subspaceProjMatrix] using
    abs_frobInner_le_frobNorm_mul_frobNorm (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W) M

theorem subspaceTrace_eq_trace_of_range_le {V : Type*} [Fintype V] [DecidableEq V]
    {W : Submodule ℝ (EuclideanSpace ℝ V)} {M : Matrix V V ℝ}
    (hrange : LinearMap.range (Matrix.toEuclideanLin M) ≤ W) :
    PaperLib.FullyNonlinearElliptic.subspaceTrace W M = M.trace := by
  have hmul : PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W * M = M := by
    ext i j
    have hcol : (PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W * M) *ᵥ Pi.single j (1 : ℝ) =
        M *ᵥ Pi.single j (1 : ℝ) := by
      rw [← Matrix.mulVec_mulVec]
      let x : EuclideanSpace ℝ V := WithLp.toLp 2 (M *ᵥ Pi.single j (1 : ℝ))
      have hx_range : x ∈ LinearMap.range (Matrix.toEuclideanLin M) := by
        refine ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), ?_⟩
        ext k
        rfl
      have hproj :
          PaperLib.FullyNonlinearElliptic.subspaceProjMatrix W *ᵥ x.ofLp =
            (W.starProjection x).ofLp :=
        PaperLib.FullyNonlinearElliptic.subspaceProjMatrix_mulVec W x
      have hself : W.starProjection x = x :=
        Submodule.starProjection_eq_self_iff.mpr (hrange hx_range)
      rw [hself] at hproj
      exact hproj
    simpa [Matrix.mulVec_single_one] using congrFun hcol i
  rw [PaperLib.FullyNonlinearElliptic.subspaceTrace_def, hmul]

end Papers.arxiv_2610_02681
