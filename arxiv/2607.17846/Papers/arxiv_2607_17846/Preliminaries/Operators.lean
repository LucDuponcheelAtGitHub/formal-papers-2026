module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.PNat.Basic
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Infinite Upper-Triangular Matrices and Diagonal Operator/Trace Norms

This module defines the complex sequence Hilbert space $\ell_2(\mathbb{N}^+)$, matrix entries and
representation of bounded operators on $\ell_2(\mathbb{N}^+)$, infinite upper-triangular matrices
`UpperTriMatrix`, superdiagonals `diagEntry`/`diagMat`, Schur multiplication `schurMul`, row and
column sequences `rowSeq`/`colSeq`, and the operator and trace-class norms `diagOpENorm` and
`diagTraceENorm` on diagonals.

## Main declarations

* `Papers.«arxiv-2607.17846».ell2`, `ell2HilbertBasis`, `ell2Basis`, `opEntry`, `RepresentsOp`,
  `opENorm`: $\ell_2(\mathbb{N}^+)$, matrix entries of bounded operators, and operator gauge.
* `UpperTriMatrix`, `shiftIndex`, `diagEntry`, `diagMat`, `schurMul`, `rowSeq`, `colSeq`:
  infinite upper-triangular matrices, diagonals, rows, columns, and Schur product.
* `diagOpENorm`, `diagTraceENorm`, `diagOpENorm_eq_iSup_enorm`, `diagTraceENorm_eq_tsum_enorm`,
  `diagTraceENorm_eq_tsum_colSeq`, `isCompactOperator_representsOp_diagMat_iff`: canonical
  operator/trace-class norms of diagonals and compactness characterization.

## Source correspondence

* `main-v3__2_.tex` (Section 2, Preliminaries):
  * Notation (Section 2): `ell2`, `UpperTriMatrix`, `diagEntry`, `diagMat`, `rowSeq`,
    `colSeq`, `schurMul`, `diagOpENorm`, `diagTraceENorm`.
-/

public section

namespace Papers.arxiv_2607_17846

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real lp

/-! ### Hilbert space $\ell_2(\mathbb{N}^+)$ and operator matrix representation -/

section Ell2AndOperators

/-- The complex sequence Hilbert space $\ell_2(\mathbb{N}^+)$. -/
abbrev ell2 : Type := lp (fun _ : ℕ+ ↦ ℂ) 2

/-- Standard Hilbert basis of $\ell_2(\mathbb{N}^+)$. -/
@[expose] noncomputable def ell2HilbertBasis : HilbertBasis ℕ+ ℂ ell2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ell2)

/-- The `j`-th standard basis vector $e_j$ in $\ell_2(\mathbb{N}^+)$. -/
@[expose] noncomputable def ell2Basis (j : ℕ+) : ell2 := ell2HilbertBasis j

/-- Definitional unfolding of `ell2Basis` in terms of `lp.single`. -/
lemma ell2Basis_def (j : ℕ+) : ell2Basis j = lp.single 2 j (1 : ℂ) := by
  rw [ell2Basis, ell2HilbertBasis, ← HilbertBasis.repr_symm_single]
  rfl

/-- Coordinate evaluation of the basis vector `ell2Basis j`. -/
@[simp, grind =]
lemma ell2Basis_apply (j m : ℕ+) : ell2Basis j m = if m = j then 1 else 0 := by
  rw [ell2Basis_def, lp.single_apply, Pi.single_apply]

/-- Orthonormality of the standard basis `(ell2Basis j)`. -/
lemma orthonormal_ell2Basis : Orthonormal ℂ ell2Basis :=
  ell2HilbertBasis.orthonormal

/-- Inner product of two standard basis vectors. -/
lemma inner_ell2Basis (i j : ℕ+) : ⟪ell2Basis i, ell2Basis j⟫_ℂ = if i = j then 1 else 0 := by
  simpa using orthonormal_iff_ite.mp orthonormal_ell2Basis i j

/-- Inner product on the left with `ell2Basis j` extracts the `j`-th coordinate. -/
@[simp, grind =]
lemma inner_ell2Basis_left (j : ℕ+) (x : ell2) : ⟪ell2Basis j, x⟫_ℂ = x j := by
  rw [ell2Basis_def, lp.inner_single_left]
  simp

/-- Inner product on the right with `ell2Basis j` extracts the conjugate of the `j`-th
coordinate. -/
@[simp, grind =]
lemma inner_ell2Basis_right (x : ell2) (j : ℕ+) : ⟪x, ell2Basis j⟫_ℂ = star (x j) := by
  rw [ell2Basis_def, lp.inner_single_right]
  simp

/-- Two bounded operators on `ell2` agree if all inner products against `ell2Basis` agree. -/
lemma ext_inner_ell2Basis {M N : ell2 →L[ℂ] ell2}
    (h : ∀ j m : ℕ+, ⟪ell2Basis j, M (ell2Basis m)⟫_ℂ = ⟪ell2Basis j, N (ell2Basis m)⟫_ℂ) :
    M = N :=
  HilbertBasis.ext_inner_apply ell2HilbertBasis ell2HilbertBasis h

/-- Matrix entry `(j, m)` of a bounded linear operator on `ell2`. -/
@[expose] noncomputable def opEntry (M : ell2 →L[ℂ] ell2) (j m : ℕ+) : ℂ :=
  ⟪ell2Basis j, M (ell2Basis m)⟫_ℂ

lemma opEntry_def (M : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry M j m = ⟪ell2Basis j, M (ell2Basis m)⟫_ℂ := rfl

@[grind =]
lemma opEntry_eq_apply (M : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry M j m = M (ell2Basis m) j := by
  rw [opEntry_def, inner_ell2Basis_left]

@[simp] lemma opEntry_zero (j m : ℕ+) : opEntry 0 j m = 0 := by
  rw [opEntry_eq_apply]; simp
@[simp] lemma opEntry_id (j m : ℕ+) :
    opEntry (ContinuousLinearMap.id ℂ ell2) j m = if j = m then 1 else 0 := by
  rw [opEntry_eq_apply]; simp
@[simp] lemma opEntry_add (M N : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry (M + N) j m = opEntry M j m + opEntry N j m := by
  simp only [opEntry_eq_apply]; simp
@[simp] lemma opEntry_neg (M : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry (-M) j m = -opEntry M j m := by
  simp only [opEntry_eq_apply]; simp
@[simp] lemma opEntry_sub (M N : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry (M - N) j m = opEntry M j m - opEntry N j m := by
  simp only [opEntry_eq_apply]; simp
@[simp] lemma opEntry_smul (c : ℂ) (M : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry (c • M) j m = c * opEntry M j m := by
  simp only [opEntry_eq_apply]; simp

@[simp]
lemma opEntry_adjoint (M : ell2 →L[ℂ] ell2) (j m : ℕ+) :
    opEntry (ContinuousLinearMap.adjoint M) j m = star (opEntry M m j) := by
  rw [opEntry_def, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, opEntry_def]
  rfl

lemma opEntry_ext {M N : ell2 →L[ℂ] ell2} (h : ∀ j m : ℕ+, opEntry M j m = opEntry N j m) :
    M = N :=
  ext_inner_ell2Basis h

/-- Predicate asserting that `M : ell2 →L[ℂ] ell2` represents the infinite matrix `A`. -/
@[expose] def RepresentsOp (A : ℕ+ → ℕ+ → ℂ) (M : ell2 →L[ℂ] ell2) : Prop :=
  ∀ j m : ℕ+, opEntry M j m = A j m

@[simp, grind =]
lemma representsOp_iff {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2} :
    RepresentsOp A M ↔ ∀ j m : ℕ+, opEntry M j m = A j m := Iff.rfl

lemma RepresentsOp.unique {A : ℕ+ → ℕ+ → ℂ} {M N : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) (hN : RepresentsOp A N) : M = N :=
  opEntry_ext fun j m ↦ (hM j m).trans (hN j m).symm

lemma representsOp_zero : RepresentsOp (fun _ _ ↦ 0) 0 := fun _ _ ↦ opEntry_zero _ _

lemma RepresentsOp.add {A B : ℕ+ → ℕ+ → ℂ} {M N : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) (hN : RepresentsOp B N) :
    RepresentsOp (fun j m ↦ A j m + B j m) (M + N) := fun j m ↦ by
  rw [opEntry_add, hM j m, hN j m]

lemma RepresentsOp.neg {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) :
    RepresentsOp (fun j m ↦ -A j m) (-M) := fun j m ↦ by
  rw [opEntry_neg, hM j m]

lemma RepresentsOp.sub {A B : ℕ+ → ℕ+ → ℂ} {M N : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) (hN : RepresentsOp B N) :
    RepresentsOp (fun j m ↦ A j m - B j m) (M - N) := fun j m ↦ by
  rw [opEntry_sub, hM j m, hN j m]

lemma RepresentsOp.smul (c : ℂ) {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) :
    RepresentsOp (fun j m ↦ c * A j m) (c • M) := fun j m ↦ by
  rw [opEntry_smul, hM j m]

lemma RepresentsOp.norm_entry_le {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) (j m : ℕ+) : ‖A j m‖ ≤ ‖M‖ := by
  rw [← hM j m, opEntry_def]
  calc ‖⟪ell2Basis j, M (ell2Basis m)⟫_ℂ‖
      ≤ ‖ell2Basis j‖ * ‖M (ell2Basis m)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖M‖ * ‖ell2Basis m‖) := by
        gcongr
        · exact (orthonormal_ell2Basis.1 j).le
        · exact M.le_opNorm _
    _ = ‖M‖ := by rw [orthonormal_ell2Basis.1 m, mul_one, one_mul]

lemma RepresentsOp.tsum_col_norm_sq {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) (m : ℕ+) :
    (∑' j : ℕ+, ‖A j m‖ ^ 2) = ‖M (ell2Basis m)‖ ^ 2 ∧
      ∑' j : ℕ+, ‖A j m‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hsq : (∑' j : ℕ+, ‖A j m‖ ^ 2) = ‖M (ell2Basis m)‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (M (ell2Basis m))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]; congr 1; ext j; rw [← hM j m, opEntry_eq_apply]
  refine ⟨hsq, hsq.symm ▸ ?_⟩
  have hle : ‖M (ell2Basis m)‖ ≤ ‖M‖ := by
    simpa [orthonormal_ell2Basis.1 m] using M.le_opNorm (ell2Basis m)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma RepresentsOp.tsum_row_norm_sq {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) (j : ℕ+) :
    (∑' m : ℕ+, ‖A j m‖ ^ 2) = ‖(ContinuousLinearMap.adjoint M) (ell2Basis j)‖ ^ 2 ∧
      ∑' m : ℕ+, ‖A j m‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have hsq : (∑' m : ℕ+, ‖A j m‖ ^ 2) =
      ‖(ContinuousLinearMap.adjoint M) (ell2Basis j)‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      ((ContinuousLinearMap.adjoint M) (ell2Basis j))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h]; congr 1; ext m; rw [← opEntry_eq_apply, opEntry_adjoint, hM j m, norm_star]
  refine ⟨hsq, hsq.symm ▸ ?_⟩
  have hle : ‖(ContinuousLinearMap.adjoint M) (ell2Basis j)‖ ≤ ‖M‖ := by
    calc ‖(ContinuousLinearMap.adjoint M) (ell2Basis j)‖
        ≤ ‖ContinuousLinearMap.adjoint M‖ * ‖ell2Basis j‖ :=
          (ContinuousLinearMap.adjoint M).le_opNorm _
      _ = ‖M‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, orthonormal_ell2Basis.1 j, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Extended operator norm of an infinite matrix `A : ℕ+ → ℕ+ → ℂ`: equals `‖M‖ₑ` if `A` is
represented by `M : ell2 →L[ℂ] ell2`, and `⊤` otherwise. -/
@[expose] noncomputable def opENorm (A : ℕ+ → ℕ+ → ℂ) : ℝ≥0∞ :=
  ⨅ (M : ell2 →L[ℂ] ell2) (_ : RepresentsOp A M), ‖M‖ₑ

lemma opENorm_def (A : ℕ+ → ℕ+ → ℂ) :
    opENorm A = ⨅ (M : ell2 →L[ℂ] ell2) (_ : RepresentsOp A M), ‖M‖ₑ := rfl

lemma opENorm_eq_enorm_of_representsOp {A : ℕ+ → ℕ+ → ℂ} {M : ell2 →L[ℂ] ell2}
    (hM : RepresentsOp A M) : opENorm A = ‖M‖ₑ := by
  refine le_antisymm (iInf₂_le M hM) (le_iInf₂ fun N hN ↦ ?_)
  rw [hM.unique hN]

lemma opENorm_lt_top_iff {A : ℕ+ → ℕ+ → ℂ} :
    opENorm A < ⊤ ↔ ∃ M : ell2 →L[ℂ] ell2, RepresentsOp A M := by
  constructor
  · intro h; by_contra hnone
    have : opENorm A = ⊤ := by
      rw [opENorm_def]
      exact iInf_eq_top.mpr fun M ↦ iInf_eq_top.mpr fun hM ↦ False.elim (hnone ⟨M, hM⟩)
    exact h.ne this
  · rintro ⟨M, hM⟩; rw [opENorm_eq_enorm_of_representsOp hM]; exact eNorm_lt_top

@[simp]
lemma opENorm_zero : opENorm (fun _ _ ↦ 0) = 0 := by
  rw [opENorm_eq_enorm_of_representsOp representsOp_zero, eNorm_zero]

lemma opENorm_add_le (A B : ℕ+ → ℕ+ → ℂ) :
    opENorm (fun j m ↦ A j m + B j m) ≤ opENorm A + opENorm B := by
  by_cases hA : opENorm A < ⊤
  · by_cases hB : opENorm B < ⊤
    · obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hA
      obtain ⟨N, hN⟩ := opENorm_lt_top_iff.mp hB
      rw [opENorm_eq_enorm_of_representsOp hM, opENorm_eq_enorm_of_representsOp hN,
        opENorm_eq_enorm_of_representsOp (hM.add hN)]
      exact eNorm_add_le M N
    · simp only [not_lt, top_le_iff] at hB; simp [hB]
  · simp only [not_lt, top_le_iff] at hA; simp [hA]

@[simp]
lemma opENorm_neg (A : ℕ+ → ℕ+ → ℂ) :
    opENorm (fun j m ↦ -A j m) = opENorm A := by
  by_cases hA : opENorm A < ⊤
  · obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hA
    rw [opENorm_eq_enorm_of_representsOp hM, opENorm_eq_enorm_of_representsOp hM.neg, eNorm_neg]
  · simp only [not_lt, top_le_iff] at hA; rw [hA]; by_contra hneg
    obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hneg)
    have hM' : RepresentsOp A (-M) := fun j m ↦ by simpa using hM.neg j m
    exact (opENorm_lt_top_iff.mpr ⟨-M, hM'⟩).ne hA

@[simp]
lemma opENorm_smul (c : ℂ) (A : ℕ+ → ℕ+ → ℂ) :
    opENorm (fun j m ↦ c * A j m) = ‖c‖ₑ * opENorm A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [opENorm_zero]
  by_cases hA : opENorm A < ⊤
  · obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hA
    rw [opENorm_eq_enorm_of_representsOp hM, opENorm_eq_enorm_of_representsOp (hM.smul c),
      eNorm_smul]
  · simp only [not_lt, top_le_iff] at hA; rw [hA, ENNReal.mul_top (eNorm_pos.mpr hc).ne']
    by_contra hsmul
    obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hsmul)
    have hM' : RepresentsOp A (c⁻¹ • M) := fun j m ↦ by
      rw [opEntry_smul, hM j m, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact (opENorm_lt_top_iff.mpr ⟨c⁻¹ • M, hM'⟩).ne hA

lemma enorm_entry_le_opENorm (A : ℕ+ → ℕ+ → ℂ) (j m : ℕ+) :
    ‖A j m‖ₑ ≤ opENorm A := by
  by_cases hA : opENorm A < ⊤
  · obtain ⟨M, hM⟩ := opENorm_lt_top_iff.mp hA
    rw [opENorm_eq_enorm_of_representsOp hM, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM.norm_entry_le j m)
  · simp only [not_lt, top_le_iff] at hA; simp [hA]

end Ell2AndOperators

/-! ### Upper-triangular infinite matrices, diagonals, rows, columns, and Schur product -/

section UpperTriMatrix

/-- An infinite complex matrix `(j, m) ↦ A j m` is upper triangular if `A j m = 0` for
`m < j`. -/
@[expose] def IsUpperTriangular (A : ℕ+ → ℕ+ → ℂ) : Prop :=
  ∀ j m : ℕ+, m < j → A j m = 0

/-- Infinite upper-triangular matrices `(a_{j,m})_{j,m ≥ 1}` with complex entries. -/
@[ext]
structure UpperTriMatrix where
  /-- Underlying entry function `ℕ+ → ℕ+ → ℂ`. -/
  toFun : ℕ+ → ℕ+ → ℂ
  /-- Strict lower-triangular vanishing condition: `toFun j m = 0` for `m < j`. -/
  upper_tri' : ∀ j m : ℕ+, m < j → toFun j m = 0

namespace UpperTriMatrix

instance instFunLike : FunLike UpperTriMatrix ℕ+ (ℕ+ → ℂ) where
  coe A := A.toFun
  coe_injective A B h := by cases A; cases B; cases h; rfl

@[simp, grind =] lemma toFun_eq_coe (A : UpperTriMatrix) : A.toFun = (A : ℕ+ → ℕ+ → ℂ) := rfl
lemma upper_tri (A : UpperTriMatrix) {j m : ℕ+} (h : m < j) : A j m = 0 := A.upper_tri' j m h
lemma isUpperTriangular (A : UpperTriMatrix) : IsUpperTriangular A := A.upper_tri'

instance instZero : Zero UpperTriMatrix where zero := ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl⟩
instance instAdd : Add UpperTriMatrix where
  add A B := ⟨fun j m ↦ A j m + B j m, fun j m h ↦ by simp [A.upper_tri h, B.upper_tri h]⟩
instance instNeg : Neg UpperTriMatrix where
  neg A := ⟨fun j m ↦ -A j m, fun j m h ↦ by simp [A.upper_tri h]⟩
instance instSub : Sub UpperTriMatrix where
  sub A B := ⟨fun j m ↦ A j m - B j m, fun j m h ↦ by simp [A.upper_tri h, B.upper_tri h]⟩
instance instSMulComplex : SMul ℂ UpperTriMatrix where
  smul c A := ⟨fun j m ↦ c * A j m, fun j m h ↦ by simp [A.upper_tri h]⟩
instance instSMulReal : SMul ℝ UpperTriMatrix where smul r A := (r : ℂ) • A

@[simp, grind =] lemma zero_apply (j m : ℕ+) : (0 : UpperTriMatrix) j m = 0 := rfl
@[simp, grind =] lemma add_apply (A B : UpperTriMatrix) (j m : ℕ+) :
    (A + B) j m = A j m + B j m := rfl
@[simp, grind =] lemma neg_apply (A : UpperTriMatrix) (j m : ℕ+) : (-A) j m = -A j m := rfl
@[simp, grind =] lemma sub_apply (A B : UpperTriMatrix) (j m : ℕ+) :
    (A - B) j m = A j m - B j m := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (A : UpperTriMatrix) (j m : ℕ+) :
    (c • A) j m = c * A j m := rfl
@[simp, grind =] lemma real_smul_apply (r : ℝ) (A : UpperTriMatrix) (j m : ℕ+) :
    (r • A) j m = (r : ℂ) * A j m := rfl

instance instAddCommGroup : AddCommGroup UpperTriMatrix where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

instance instModuleComplex : Module ℂ UpperTriMatrix where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

instance instModuleReal : Module ℝ UpperTriMatrix where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ UpperTriMatrix where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_assoc]

/-- Restrict an arbitrary `ℕ+ → ℕ+ → ℂ` entry function to an upper-triangular matrix. -/
@[expose] def ofMatrix (f : ℕ+ → ℕ+ → ℂ) : UpperTriMatrix where
  toFun j m := if j ≤ m then f j m else 0
  upper_tri' _ _ h := ite_eq_right (not_le_of_gt h)

lemma ofMatrix_def (f : ℕ+ → ℕ+ → ℂ) (j m : ℕ+) :
    ofMatrix f j m = if j ≤ m then f j m else 0 := rfl

@[simp, grind =]
lemma ofMatrix_apply_of_le (f : ℕ+ → ℕ+ → ℂ) {j m : ℕ+} (h : j ≤ m) :
    ofMatrix f j m = f j m := ite_eq_left h

/-- The matrix unit $E_{j,m}$ for `j ≤ m`, having `1` at `(j, m)` and `0` elsewhere. -/
@[expose] def matrixUnit (j m : ℕ+) (h : j ≤ m) : UpperTriMatrix where
  toFun r c := if r = j ∧ c = m then 1 else 0
  upper_tri' _ _ hrc := ite_eq_right fun ⟨hr, hc⟩ ↦ by
    subst hr hc; exact not_lt_of_ge h hrc

@[simp, grind =]
lemma matrixUnit_apply (j m : ℕ+) (h : j ≤ m) (r c : ℕ+) :
    matrixUnit j m h r c = if r = j ∧ c = m then 1 else 0 := rfl

end UpperTriMatrix

/-- Shift a positive integer row index `l ≥ 1` by a nonnegative offset `k ≥ 0` to column
`l + k`. -/
@[expose] def shiftIndex (l : ℕ+) (k : ℕ) : ℕ+ := ⟨(l : ℕ) + k, Nat.add_pos_left l.pos k⟩

@[simp, grind =] lemma shiftIndex_coe (l : ℕ+) (k : ℕ) : (shiftIndex l k : ℕ) = (l : ℕ) + k := rfl
@[simp] lemma shiftIndex_zero (l : ℕ+) : shiftIndex l 0 = l :=
  PNat.coe_inj.mp (Nat.add_zero (l : ℕ))
lemma le_shiftIndex (l : ℕ+) (k : ℕ) : l ≤ shiftIndex l k := Nat.le_add_right (l : ℕ) k
lemma lt_shiftIndex_of_pos (l : ℕ+) {k : ℕ} (hk : 0 < k) : l < shiftIndex l k :=
  Nat.lt_add_of_pos_right hk

lemma shiftIndex_injective_right (l : ℕ+) : Function.Injective (shiftIndex l) := by
  intro k₁ k₂ h
  have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
  simp only [shiftIndex_coe] at hcoe; omega

lemma shiftIndex_injective_left (k : ℕ) : Function.Injective (fun l ↦ shiftIndex l k) := by
  intro l₁ l₂ h
  apply PNat.coe_inj.mp
  have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
  simp only [shiftIndex_coe] at hcoe; omega

lemma shiftIndex_eq_iff (l : ℕ+) (k : ℕ) (m : ℕ+) :
    shiftIndex l k = m ↔ (l : ℕ) + k = (m : ℕ) := by
  rw [← PNat.coe_inj, shiftIndex_coe]

/-- Positive subtraction `m - k` on `ℕ+` when `k < (m : ℕ)`. -/
@[expose] def pnatSub (m : ℕ+) {k : ℕ} (h : k < (m : ℕ)) : ℕ+ :=
  ⟨(m : ℕ) - k, Nat.sub_pos_of_lt h⟩

@[simp, grind =] lemma pnatSub_coe (m : ℕ+) {k : ℕ} (h : k < (m : ℕ)) :
    (pnatSub m h : ℕ) = (m : ℕ) - k := rfl

@[simp] lemma shiftIndex_pnatSub (m : ℕ+) {k : ℕ} (h : k < (m : ℕ)) :
    shiftIndex (pnatSub m h) k = m :=
  PNat.coe_inj.mp (Nat.sub_add_cancel h.le)

@[simp] lemma pnatSub_shiftIndex (l : ℕ+) (k : ℕ) (h : k < (shiftIndex l k : ℕ)) :
    pnatSub (shiftIndex l k) h = l :=
  PNat.coe_inj.mp (by simp)

lemma pnatSub_eq_iff (m : ℕ+) {k : ℕ} (h : k < (m : ℕ)) (j : ℕ+) :
    pnatSub m h = j ↔ m = shiftIndex j k := by
  rw [← PNat.coe_inj, ← PNat.coe_inj, pnatSub_coe, shiftIndex_coe]; omega

/-- The `l`-th entry $a_k^{\,l} := a_{l,\,l+k}$ on the `k`-th superdiagonal of `A`. -/
@[expose] def diagEntry (A : UpperTriMatrix) (k : ℕ) (l : ℕ+) : ℂ :=
  A l (shiftIndex l k)

lemma diagEntry_def (A : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry A k l = A l (shiftIndex l k) := rfl

@[simp] lemma diagEntry_zero_mat (k : ℕ) (l : ℕ+) : diagEntry 0 k l = 0 := rfl
@[simp] lemma diagEntry_add (A B : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry (A + B) k l = diagEntry A k l + diagEntry B k l := rfl
@[simp] lemma diagEntry_neg (A : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry (-A) k l = -diagEntry A k l := rfl
@[simp] lemma diagEntry_sub (A B : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry (A - B) k l = diagEntry A k l - diagEntry B k l := rfl
@[simp] lemma diagEntry_smul (c : ℂ) (A : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry (c • A) k l = c * diagEntry A k l := rfl

lemma apply_eq_diagEntry_of_le (A : UpperTriMatrix) {j m : ℕ+} (h : j ≤ m) :
    A j m = diagEntry A ((m : ℕ) - (j : ℕ)) j := by
  have hm : shiftIndex j ((m : ℕ) - (j : ℕ)) = m :=
    PNat.coe_inj.mp (by rw [shiftIndex_coe]; exact Nat.add_sub_of_le h)
  rw [diagEntry_def, hm]

/-- The `k`-th diagonal matrix `A_k`, matching `A` on `(j, j + k)` and vanishing elsewhere. -/
@[expose] def diagMat (A : UpperTriMatrix) (k : ℕ) : UpperTriMatrix where
  toFun j m := if m = shiftIndex j k then A j m else 0
  upper_tri' j m h := ite_eq_right fun hm ↦ by subst hm; exact not_lt_of_ge (le_shiftIndex j k) h

lemma diagMat_def (A : UpperTriMatrix) (k : ℕ) (j m : ℕ+) :
    diagMat A k j m = if m = shiftIndex j k then A j m else 0 := rfl

@[simp, grind =] lemma diagMat_apply (A : UpperTriMatrix) (k : ℕ) (j m : ℕ+) :
    diagMat A k j m = if m = shiftIndex j k then A j m else 0 := rfl

@[simp] lemma diagEntry_diagMat (A : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry (diagMat A k) k l = diagEntry A k l := by simp [diagEntry_def]

lemma diagMat_add (A B : UpperTriMatrix) (k : ℕ) :
    diagMat (A + B) k = diagMat A k + diagMat B k := by
  ext j m; change diagMat (A + B) k j m = (diagMat A k + diagMat B k) j m
  simp only [diagMat_apply, UpperTriMatrix.add_apply]; split_ifs
  · rfl
  · simp

lemma diagMat_smul (c : ℂ) (A : UpperTriMatrix) (k : ℕ) :
    diagMat (c • A) k = c • diagMat A k := by
  ext j m; change diagMat (c • A) k j m = (c • diagMat A k) j m
  simp only [diagMat_apply, UpperTriMatrix.smul_apply]; split_ifs with h
  · rfl
  · simp

lemma diagMat_zero (k : ℕ) : diagMat 0 k = 0 := by ext j m; simp

/-- Entrywise Schur (Hadamard) product `A * B = (a_{j,m} b_{j,m})` of upper-triangular matrices. -/
@[expose] def schurMul (A B : UpperTriMatrix) : UpperTriMatrix where
  toFun j m := A j m * B j m
  upper_tri' j m h := by simp [A.upper_tri h]

lemma schurMul_def (A B : UpperTriMatrix) (j m : ℕ+) : schurMul A B j m = A j m * B j m := rfl
@[simp, grind =] lemma schurMul_apply (A B : UpperTriMatrix) (j m : ℕ+) :
    schurMul A B j m = A j m * B j m := rfl
lemma schurMul_comm (A B : UpperTriMatrix) : schurMul A B = schurMul B A := by
  ext j m; exact mul_comm _ _
lemma schurMul_assoc (A B C : UpperTriMatrix) :
    schurMul (schurMul A B) C = schurMul A (schurMul B C) := by ext j m; exact mul_assoc _ _ _
@[simp] lemma zero_schurMul (A : UpperTriMatrix) : schurMul 0 A = 0 := by ext j m; simp
@[simp] lemma schurMul_zero (A : UpperTriMatrix) : schurMul A 0 = 0 := by ext j m; simp
@[simp] lemma add_schurMul (A B C : UpperTriMatrix) :
    schurMul (A + B) C = schurMul A C + schurMul B C := by ext j m; simp [add_mul]
@[simp] lemma schurMul_add (A B C : UpperTriMatrix) :
    schurMul A (B + C) = schurMul A B + schurMul A C := by ext j m; simp [mul_add]
@[simp] lemma smul_schurMul (c : ℂ) (A B : UpperTriMatrix) :
    schurMul (c • A) B = c • schurMul A B := by ext j m; simp [mul_assoc]
@[simp] lemma schurMul_smul (c : ℂ) (A B : UpperTriMatrix) :
    schurMul A (c • B) = c • schurMul A B := by ext j m; simp [mul_left_comm]
@[simp] lemma diagEntry_schurMul (A B : UpperTriMatrix) (k : ℕ) (l : ℕ+) :
    diagEntry (schurMul A B) k l = diagEntry A k l * diagEntry B k l := rfl

/-- The `j`-th row sequence $R_j(A) = (a_k^{\,j})_{k \ge 0}$. -/
@[expose] def rowSeq (A : UpperTriMatrix) (j : ℕ+) (k : ℕ) : ℂ := diagEntry A k j

lemma rowSeq_def (A : UpperTriMatrix) (j : ℕ+) (k : ℕ) : rowSeq A j k = diagEntry A k j := rfl
@[simp, grind =] lemma rowSeq_apply (A : UpperTriMatrix) (j : ℕ+) (k : ℕ) :
    rowSeq A j k = A j (shiftIndex j k) := rfl
@[simp] lemma rowSeq_zero (j : ℕ+) (k : ℕ) : rowSeq 0 j k = 0 := rfl
@[simp] lemma rowSeq_add (A B : UpperTriMatrix) (j : ℕ+) (k : ℕ) :
    rowSeq (A + B) j k = rowSeq A j k + rowSeq B j k := rfl
@[simp] lemma rowSeq_smul (c : ℂ) (A : UpperTriMatrix) (j : ℕ+) (k : ℕ) :
    rowSeq (c • A) j k = c * rowSeq A j k := rfl

/-- The `m`-th column sequence $C_m(A) = (a_k^{\,m-k})_{0 \le k < m}$, extended by `0` for
`k ≥ m`. -/
@[expose] def colSeq (A : UpperTriMatrix) (m : ℕ+) (k : ℕ) : ℂ :=
  if h : k < (m : ℕ) then A (pnatSub m h) m else 0

lemma colSeq_def (A : UpperTriMatrix) (m : ℕ+) (k : ℕ) :
    colSeq A m k = if h : k < (m : ℕ) then A (pnatSub m h) m else 0 := rfl

@[simp, grind =]
lemma colSeq_apply_of_lt (A : UpperTriMatrix) (m : ℕ+) {k : ℕ} (h : k < (m : ℕ)) :
    colSeq A m k = diagEntry A k (pnatSub m h) := by
  rw [colSeq_def, dite_eq_left h, diagEntry_def, shiftIndex_pnatSub]

@[simp, grind =]
lemma colSeq_apply_of_le (A : UpperTriMatrix) (m : ℕ+) {k : ℕ} (h : (m : ℕ) ≤ k) :
    colSeq A m k = 0 := by
  rw [colSeq_def, dite_eq_right (not_lt_of_ge h)]

@[simp] lemma colSeq_zero (m : ℕ+) (k : ℕ) : colSeq 0 m k = 0 := by simp [colSeq_def]
@[simp] lemma colSeq_add (A B : UpperTriMatrix) (m : ℕ+) (k : ℕ) :
    colSeq (A + B) m k = colSeq A m k + colSeq B m k := by
  by_cases h : k < (m : ℕ)
  · simp [h]
  · simp [not_lt.mp h]
@[simp] lemma colSeq_smul (c : ℂ) (A : UpperTriMatrix) (m : ℕ+) (k : ℕ) :
    colSeq (c • A) m k = c * colSeq A m k := by
  by_cases h : k < (m : ℕ)
  · simp [h]
  · simp [not_lt.mp h]

end UpperTriMatrix

/-! ### Shift operators, diagonal operator norm, and trace norm -/

section DiagonalNorms

private noncomputable def shiftLeftLM (k : ℕ) : ell2 →ₗ[ℂ] ell2 where
  toFun x := ⟨fun j ↦ x (shiftIndex j k), by
    have hmem : Summable fun m : ℕ+ ↦ ‖x m‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp x).summable (by simp)
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] using
      hmem.comp_injective (shiftIndex_injective_left k)⟩
  map_add' _ _ := by apply lp.ext; funext _; rfl
  map_smul' _ _ := by apply lp.ext; funext _; rfl

private lemma shiftLeftLM_apply (k : ℕ) (x : ell2) (j : ℕ+) :
    shiftLeftLM k x j = x (shiftIndex j k) := rfl

/-- Backward shift by `k` on $\ell_2(\mathbb{N}^+)$: `(shiftLeft k x) j = x (j + k)`. -/
noncomputable def shiftLeft (k : ℕ) : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous (shiftLeftLM k) 1 fun x ↦ by
    rw [one_mul]
    have hx := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    have hy := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (shiftLeftLM k x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, shiftLeftLM_apply] at hx hy
    have hmem : Summable fun m : ℕ+ ↦ ‖x m‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable (by simp)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hx, hy]
    exact tsum_comp_le_tsum_of_inj hmem (fun _ ↦ sq_nonneg _) (shiftIndex_injective_left k)

@[simp]
lemma shiftLeft_apply (k : ℕ) (x : ell2) (j : ℕ+) :
    shiftLeft k x j = x (shiftIndex j k) := by
  change (LinearMap.mkContinuous (shiftLeftLM k) 1 _) x j = _
  rw [LinearMap.mkContinuous_apply]
  rfl

lemma norm_shiftLeft_le (k : ℕ) : ‖shiftLeft k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
lemma shiftLeft_ell2Basis (k : ℕ) (m : ℕ+) :
    shiftLeft k (ell2Basis m) =
      if h : k < (m : ℕ) then ell2Basis (pnatSub m h) else 0 := by
  apply lp.ext; funext j; rw [shiftLeft_apply, ell2Basis_apply]
  by_cases h : k < (m : ℕ)
  · rw [dite_eq_left h, ell2Basis_apply]
    by_cases h2 : j = pnatSub m h
    · have h3 : shiftIndex j k = m := ((pnatSub_eq_iff m h j).mp h2.symm).symm
      rw [ite_eq_left h3, ite_eq_left h2]
    · have h3 : shiftIndex j k ≠ m := fun heq ↦ h2 ((pnatSub_eq_iff m h j).mpr heq.symm).symm
      rw [ite_eq_right h3, ite_eq_right h2]
  · rw [dite_eq_right h, lp.coeFn_zero, Pi.zero_apply]
    have h3 : shiftIndex j k ≠ m := fun heq ↦
      h (by rw [← heq, shiftIndex_coe]; have := j.pos; omega)
    rw [ite_eq_right h3]

/-- Forward isometric shift by `k` on $\ell_2(\mathbb{N}^+)$, defined as `(shiftLeft k).adjoint`. -/
@[expose] noncomputable def shiftRight (k : ℕ) : ell2 →L[ℂ] ell2 :=
  ContinuousLinearMap.adjoint (shiftLeft k)

lemma norm_shiftRight_le (k : ℕ) : ‖shiftRight k‖ ≤ 1 := by
  rw [shiftRight, ContinuousLinearMap.adjoint.norm_map]; exact norm_shiftLeft_le k

@[simp]
lemma shiftRight_ell2Basis (k : ℕ) (m : ℕ+) :
    shiftRight k (ell2Basis m) = ell2Basis (shiftIndex m k) := by
  apply ell2HilbertBasis.repr.injective; apply lp.ext; funext j
  rw [HilbertBasis.repr_apply_apply, shiftRight, ContinuousLinearMap.adjoint_inner_right,
    show ell2HilbertBasis j = ell2Basis j from rfl, shiftLeft_ell2Basis]
  change _ = ell2Basis (shiftIndex m k) j; rw [ell2Basis_apply]
  by_cases h₁ : k < (j : ℕ)
  · rw [dite_eq_left h₁, inner_ell2Basis]
    by_cases h₂ : j = shiftIndex m k
    · have h3 : pnatSub j h₁ = m := (pnatSub_eq_iff j h₁ m).mpr h₂
      rw [ite_eq_left h3, ite_eq_left h₂]
    · have h3 : pnatSub j h₁ ≠ m := fun heq ↦ h₂ ((pnatSub_eq_iff j h₁ m).mp heq)
      rw [ite_eq_right h3, ite_eq_right h₂]
  · rw [dite_eq_right h₁, inner_zero_left]
    have hne : j ≠ shiftIndex m k := fun heq ↦
      h₁ (by rw [heq, shiftIndex_coe]; have := m.pos; omega)
    rw [ite_eq_right hne]

/-- Extended operator norm $\|A_k\|_{B(\ell_2)}$ of the `k`-th diagonal matrix `diagMat A k`. -/
@[expose] noncomputable def diagOpENorm (A : UpperTriMatrix) (k : ℕ) : ℝ≥0∞ :=
  opENorm (diagMat A k)

lemma diagOpENorm_def (A : UpperTriMatrix) (k : ℕ) :
    diagOpENorm A k = opENorm (diagMat A k) := rfl

/-- Canonical extended trace-class gauge $\|A_k\|_{S_1}$ of the `k`-th diagonal matrix
`diagMat A k`, defined via `ContinuousLinearMap.nuclearENorm` on `ell2`. -/
@[expose] noncomputable def diagTraceENorm (A : UpperTriMatrix) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (M : ell2 →L[ℂ] ell2) (_ : RepresentsOp (diagMat A k) M), M.nuclearENorm

lemma diagTraceENorm_def (A : UpperTriMatrix) (k : ℕ) :
    diagTraceENorm A k =
      ⨅ (M : ell2 →L[ℂ] ell2) (_ : RepresentsOp (diagMat A k) M), M.nuclearENorm := rfl

lemma diagOpENorm_le_diagTraceENorm (A : UpperTriMatrix) (k : ℕ) :
    diagOpENorm A k ≤ diagTraceENorm A k := by
  rw [diagOpENorm_def, diagTraceENorm_def, opENorm_def]
  exact iInf_mono fun M ↦ iInf_mono fun _ ↦ M.enorm_le_nuclearENorm

private noncomputable def diagMatCLM (A : UpperTriMatrix) (k : ℕ)
    (hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖)) : ell2 →L[ℂ] ell2 :=
  lp.diagonalCLM (p := 2) (⟨fun l ↦ diagEntry A k l, memℓp_infty hbdd⟩ : ℓ^∞(ℕ+, ℂ)) ∘L
    shiftLeft k

private lemma diagMatCLM_ell2Basis (A : UpperTriMatrix) (k : ℕ)
    (hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖)) (m : ℕ+) :
    diagMatCLM A k hbdd (ell2Basis m) =
      if h : k < (m : ℕ) then
        diagEntry A k (pnatSub m h) • ell2Basis (pnatSub m h)
      else 0 := by
  apply lp.ext; funext j
  rw [diagMatCLM, ContinuousLinearMap.comp_apply, shiftLeft_ell2Basis]
  by_cases h : k < (m : ℕ)
  · rw [dite_eq_left h, dite_eq_left h, lp.diagonalCLM_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, ell2Basis_apply]
    split_ifs with hj
    · subst hj; rfl
    · simp
  · rw [dite_eq_right h, dite_eq_right h, map_zero]

private lemma representsOp_diagMatCLM (A : UpperTriMatrix) (k : ℕ)
    (hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖)) :
    RepresentsOp (diagMat A k) (diagMatCLM A k hbdd) := by
  intro j m
  rw [opEntry_eq_apply, diagMatCLM_ell2Basis, diagMat_apply]
  by_cases hk : k < (m : ℕ)
  · rw [dite_eq_left hk, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ell2Basis_apply]
    by_cases hm : m = shiftIndex j k
    · have hj : j = pnatSub m hk := ((pnatSub_eq_iff m hk j).mpr hm).symm
      rw [ite_eq_left hj, ite_eq_left hm, mul_one, ← hj, diagEntry_def, ← hm]
    · have hj : j ≠ pnatSub m hk := fun heq ↦ hm ((pnatSub_eq_iff m hk j).mp heq.symm)
      rw [ite_eq_right hj, ite_eq_right hm, mul_zero]
  · rw [dite_eq_right hk, lp.coeFn_zero, Pi.zero_apply]
    have hm : m ≠ shiftIndex j k := fun heq ↦ hk (by rw [heq, shiftIndex_coe]; have := j.pos; omega)
    rw [ite_eq_right hm]

private lemma norm_diagMatCLM_le (A : UpperTriMatrix) (k : ℕ)
    (hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖)) :
    ‖diagMatCLM A k hbdd‖ ≤ ⨆ l : ℕ+, ‖diagEntry A k l‖ := by
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (lp.diagonalCLM (p := 2) (⟨fun l ↦ diagEntry A k l, memℓp_infty hbdd⟩ : ℓ^∞(ℕ+, ℂ)))
    (shiftLeft k)
  have h2 : ‖(⟨fun l ↦ diagEntry A k l, memℓp_infty hbdd⟩ : ℓ^∞(ℕ+, ℂ))‖ ≤
      ⨆ l : ℕ+, ‖diagEntry A k l‖ :=
    lp.norm_le_of_forall_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ le_ciSup hbdd l)
  rw [lp.norm_diagonalCLM] at h1
  calc ‖diagMatCLM A k hbdd‖
      ≤ (⨆ l : ℕ+, ‖diagEntry A k l‖) * 1 :=
        h1.trans (mul_le_mul h2 (norm_shiftLeft_le k) (norm_nonneg _)
          (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    _ = ⨆ l : ℕ+, ‖diagEntry A k l‖ := mul_one _

/-- A diagonal matrix `diagMat A k` represents a bounded operator on `ell2` iff its diagonal
entries are uniformly bounded. -/
lemma representsOp_diagMat_iff (A : UpperTriMatrix) (k : ℕ) :
    (∃ M : ell2 →L[ℂ] ell2, RepresentsOp (diagMat A k) M) ↔
      BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖) := by
  constructor
  · rintro ⟨M, hM⟩; refine ⟨‖M‖, ?_⟩; rintro _ ⟨l, rfl⟩
    simpa [diagEntry_def, diagMat_apply] using hM.norm_entry_le l (shiftIndex l k)
  · intro hbdd; exact ⟨diagMatCLM A k hbdd, representsOp_diagMatCLM A k hbdd⟩

/-- The extended operator norm of `diagMat A k` is the supremum of its entry magnitudes. -/
theorem diagOpENorm_eq_iSup_enorm (A : UpperTriMatrix) (k : ℕ) :
    diagOpENorm A k = ⨆ l : ℕ+, ‖diagEntry A k l‖ₑ := by
  by_cases hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖)
  · have hM := representsOp_diagMatCLM A k hbdd
    rw [diagOpENorm_def, opENorm_eq_enorm_of_representsOp hM]
    refine le_antisymm ?_ (iSup_le fun l ↦ ?_)
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have hne : (⨆ l : ℕ+, ‖diagEntry A k l‖ₑ) ≠ ⊤ := by
        obtain ⟨C, hC⟩ := hbdd
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun l ↦ ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC ⟨l, rfl⟩)
      refine (norm_diagMatCLM_le A k hbdd).trans (Real.iSup_le (fun l ↦ ?_) ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm]
      exact le_iSup (fun l : ℕ+ ↦ ‖diagEntry A k l‖ₑ) l
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (by simpa [diagEntry_def, diagMat_apply] using hM.norm_entry_le l (shiftIndex l k))
  · have htop : diagOpENorm A k = ⊤ := by
      by_contra hne
      exact hbdd ((representsOp_diagMat_iff A k).mp
        (opENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)))
    rw [htop]; symm; rw [iSup_eq_top]; intro r hr; by_contra! hall; apply hbdd
    refine ⟨r.toReal, ?_⟩; rintro _ ⟨l, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hr.ne).mp (by simpa [ofReal_norm] using hall l)

private lemma cavalieri_tsum_of_nonneg {ι : Type*} [Countable ι] (r : ι → ℝ) :
    ∑' i : ι, ENNReal.ofReal (r i) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑' i : ι, {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i
        ∂volume := by
  have hind (i : ι) : ENNReal.ofReal (r i) =
      ∫⁻ t in Set.Ioi (0 : ℝ), {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i ∂volume := by
    have heq : (fun t : ℝ ↦ {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i) =
        (Set.Iio (r i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext t; by_cases h : t < r i <;> simp [h]
    rw [heq, setLIntegral_indicator measurableSet_Iio, Set.inter_comm,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio (r i) = Set.Ioo 0 (r i) from rfl]
    simp [Real.volume_Ioo, sub_zero]
  simp_rw [hind]
  rw [lintegral_tsum]
  intro i
  exact Measurable.aemeasurable (by
    have heq : (fun t : ℝ ↦ {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i) =
        (Set.Iio (r i)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext t; by_cases h : t < r i <;> simp [h]
    rw [heq]; exact measurable_const.indicator measurableSet_Iio)

private lemma tsum_indicator_one_decreasingRearrangement {ι : Type*} (r : ι → ℝ)
    (hr : BddAbove (Set.range r)) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, {m : ℕ | t < TauCeti.decreasingRearrangement r m}.indicator (fun _ ↦ (1 : ℝ≥0∞)) n) =
      ∑' i : ι, {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i := by
  by_cases hfin : {x : ι | t < r x}.Finite
  · rw [TauCeti.setOf_lt_decreasingRearrangement ht.le hfin]
    have hL : (∑' n : ℕ, (Set.Iio hfin.toFinset.card).indicator (fun _ ↦ (1 : ℝ≥0∞)) n) =
        (hfin.toFinset.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range hfin.toFinset.card)]
      · simp_rw [Finset.sum_congr rfl fun n hn ↦
          Set.indicator_of_mem (Set.mem_Iio.mpr (Finset.mem_range.mp hn)) _]
        simp
      · intro n hn; simp only [Finset.mem_range, not_lt] at hn
        exact Set.indicator_of_notMem (by simpa using hn) _
    have hR : (∑' i : ι, {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i) =
        (hfin.toFinset.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := hfin.toFinset)]
      · simp_rw [Finset.sum_congr rfl fun i hi ↦
          Set.indicator_of_mem (hfin.mem_toFinset.mp hi) _]
        simp
      · intro i hi; rw [hfin.mem_toFinset] at hi; exact Set.indicator_of_notMem hi _
    exact hL.trans hR.symm
  · have hA : {m : ℕ | t < TauCeti.decreasingRearrangement r m} = Set.univ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨s, hs, hscard⟩ := Set.Infinite.exists_subset_card_eq hfin (n + 1)
      exact (TauCeti.lt_decreasingRearrangement_iff hr ht.le n).mpr ⟨s, hscard, fun i hi ↦ hs hi⟩
    rw [hA]
    have hL : (∑' n : ℕ, (Set.univ : Set ℕ).indicator (fun _ ↦ (1 : ℝ≥0∞)) n) = ⊤ := by
      simp_rw [Set.indicator_univ]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    have hR : (∑' i : ι, {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i) = ⊤ := by
      rw [eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ha.ne
      obtain ⟨s, hs, hscard⟩ := Set.Infinite.exists_subset_card_eq hfin N
      refine hN.trans_le ?_
      calc (N : ℝ≥0∞) = ∑ i ∈ s, {x : ι | t < r x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) i := by
            rw [Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (hs hi) _]; simp [hscard]
        _ ≤ _ := CompleteLattice.summable.sum_le_tsum s (fun _ _ ↦ by simp)
    exact hL.trans hR.symm

private lemma tsum_ofReal_decreasingRearrangement {ι : Type*} [Countable ι] (r : ι → ℝ)
    (hr : BddAbove (Set.range r)) :
    ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement r n) =
      ∑' i : ι, ENNReal.ofReal (r i) := by
  rw [cavalieri_tsum_of_nonneg _, cavalieri_tsum_of_nonneg r]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
    tsum_indicator_one_decreasingRearrangement r hr ht

/-- The canonical trace-class norm $\|A_k\|_{S_1}$ of the `k`-th diagonal equals
`∑' l : ℕ+, ‖diagEntry A k l‖ₑ`. -/
theorem diagTraceENorm_eq_tsum_enorm (A : UpperTriMatrix) (k : ℕ) :
    diagTraceENorm A k = ∑' l : ℕ+, ‖diagEntry A k l‖ₑ := by
  by_cases hbdd : BddAbove (Set.range fun l : ℕ+ ↦ ‖diagEntry A k l‖)
  · have hM := representsOp_diagMatCLM A k hbdd
    rw [diagTraceENorm_def]
    have hEq : (⨅ (M : ell2 →L[ℂ] ell2) (_ : RepresentsOp (diagMat A k) M), M.nuclearENorm) =
        (diagMatCLM A k hbdd).nuclearENorm := by
      refine le_antisymm (iInf₂_le (diagMatCLM A k hbdd) hM) (le_iInf₂ fun N hN ↦ ?_)
      rw [hM.unique hN]
    rw [hEq, ContinuousLinearMap.nuclearENorm_def]
    have hpair : Pairwise fun m₁ m₂ : ℕ+ ↦
        ⟪diagMatCLM A k hbdd (ell2Basis m₁), diagMatCLM A k hbdd (ell2Basis m₂)⟫_ℂ = 0 := by
      intro m₁ m₂ hm
      rw [diagMatCLM_ell2Basis, diagMatCLM_ell2Basis]
      split_ifs with h₁ h₂
      · rw [inner_smul_left, inner_smul_right]
        have hne : pnatSub m₁ h₁ ≠ pnatSub m₂ h₂ := fun heq ↦ hm (by
          apply PNat.coe_inj.mp
          have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
          simp only [pnatSub_coe] at hcoe; omega)
        rw [inner_ell2Basis, ite_eq_right hne, mul_zero, mul_zero]
      all_goals simp
    have hsing (n : ℕ) : ((diagMatCLM A k hbdd).singularValue n : ℝ≥0∞) =
        ENNReal.ofReal (TauCeti.decreasingRearrangement
          (fun l : ℕ+ ↦ ‖diagEntry A k l‖) n) := by
      have h1 := ell2HilbertBasis.singularValue_eq_decreasingRearrangement hpair n
      let r₁ : ℕ+ → ℝ := fun m ↦ ‖diagMatCLM A k hbdd (ell2HilbertBasis m)‖
      let r₂ : ℕ+ → ℝ := fun l ↦ ‖diagEntry A k l‖
      have hr₁_bdd : BddAbove (Set.range r₁) := by
        have ⟨C, hC⟩ := hbdd
        refine ⟨max C 0, ?_⟩; rintro _ ⟨m, rfl⟩
        change ‖diagMatCLM A k hbdd (ell2Basis m)‖ ≤ max C 0
        rw [diagMatCLM_ell2Basis]; split_ifs with hm
        · rw [norm_smul, (orthonormal_ell2Basis.1 (pnatSub m hm)), mul_one]
          exact (hC ⟨pnatSub m hm, rfl⟩).trans (le_max_left _ _)
        · simp
      have hkey : ∀ t : ℝ, 0 ≤ t → (t < TauCeti.decreasingRearrangement r₁ n ↔
          t < TauCeti.decreasingRearrangement r₂ n) := by
        intro t ht
        rw [TauCeti.lt_decreasingRearrangement_iff hr₁_bdd ht,
          TauCeti.lt_decreasingRearrangement_iff hbdd ht]
        constructor
        · rintro ⟨s, hcard, hs⟩
          have hs_gt : ∀ m ∈ s, k < (m : ℕ) := fun m hm ↦ by
            have hlt := ht.trans_lt (hs m hm); by_contra hle
            have hz : r₁ m = 0 := by
              change ‖diagMatCLM A k hbdd (ell2Basis m)‖ = 0
              rw [diagMatCLM_ell2Basis, dite_eq_right hle, norm_zero]
            linarith
          let f : ℕ+ → ℕ+ := fun m ↦ if h : k < (m : ℕ) then pnatSub m h else 1
          have hinj : Set.InjOn f s := fun m₁ hm₁ m₂ hm₂ heq ↦ by
            dsimp [f] at heq
            rw [dite_eq_left (hs_gt m₁ hm₁), dite_eq_left (hs_gt m₂ hm₂)] at heq
            apply PNat.coe_inj.mp
            have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
            simp only [pnatSub_coe] at hcoe
            have h1' := hs_gt m₁ hm₁; have h2' := hs_gt m₂ hm₂; omega
          refine ⟨s.image f, (Finset.card_image_of_injOn hinj).trans hcard, fun l hl ↦ ?_⟩
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
          have hkm := hs_gt m hm
          have hrm : r₁ m = ‖diagEntry A k (f m)‖ := by
            dsimp [r₁, f]; change ‖diagMatCLM A k hbdd (ell2Basis m)‖ = _
            rw [diagMatCLM_ell2Basis, dite_eq_left hkm, dite_eq_left hkm, norm_smul,
              orthonormal_ell2Basis.1 (pnatSub m hkm), mul_one]
          rw [← hrm]; exact hs m hm
        · rintro ⟨s, hcard, hs⟩
          refine ⟨s.image (fun l ↦ shiftIndex l k),
            (Finset.card_image_of_injective s (shiftIndex_injective_left k)).trans hcard,
            fun m hm ↦ ?_⟩
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
          have hkm : k < (shiftIndex l k : ℕ) := by simp [shiftIndex_coe]
          have hrm : r₁ (shiftIndex l k) = ‖diagEntry A k l‖ := by
            dsimp [r₁]
            change ‖diagMatCLM A k hbdd (ell2Basis (shiftIndex l k))‖ = ‖diagEntry A k l‖
            rw [diagMatCLM_ell2Basis, dite_eq_left hkm, norm_smul,
              orthonormal_ell2Basis.1 (pnatSub (shiftIndex l k) hkm), mul_one, pnatSub_shiftIndex]
          rw [hrm]; exact hs l hl
      have h0₁ : 0 ≤ TauCeti.decreasingRearrangement r₁ n :=
        TauCeti.decreasingRearrangement_nonneg n
      have h0₂ : 0 ≤ TauCeti.decreasingRearrangement r₂ n :=
        TauCeti.decreasingRearrangement_nonneg n
      have h2 : TauCeti.decreasingRearrangement r₁ n = TauCeti.decreasingRearrangement r₂ n := by
        rcases lt_trichotomy (TauCeti.decreasingRearrangement r₁ n)
            (TauCeti.decreasingRearrangement r₂ n) with hlt | heq | hgt
        · exact absurd ((hkey _ h0₁).mpr hlt) (lt_irrefl _)
        · exact heq
        · exact absurd ((hkey _ h0₂).mp hgt) (lt_irrefl _)
      rw [← ENNReal.ofReal_coe_nnreal, h1, h2]
    simp_rw [hsing]
    convert tsum_ofReal_decreasingRearrangement (fun l : ℕ+ ↦ ‖diagEntry A k l‖) hbdd using 2
    ext l; rw [ofReal_norm]
  · have htopL : diagTraceENorm A k = ⊤ := by
      rw [diagTraceENorm_def]; refine iInf_eq_top.mpr fun M ↦ iInf_eq_top.mpr fun hM ↦ ?_
      exact False.elim (hbdd ((representsOp_diagMat_iff A k).mp ⟨M, hM⟩))
    have htopR : (∑' l : ℕ+, ‖diagEntry A k l‖ₑ) = ⊤ := by
      by_contra hne
      have hnn : Summable fun l : ℕ+ ↦ ‖diagEntry A k l‖₊ := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable]; simpa [eNorm_eq_nnNorm] using hne
      have hsum : Summable fun l : ℕ+ ↦ ‖diagEntry A k l‖ := NNReal.summable_coe.mpr hnn
      apply hbdd; refine ⟨∑' l : ℕ+, ‖diagEntry A k l‖, ?_⟩
      rintro _ ⟨l, rfl⟩; exact hsum.le_tsum l fun _ _ ↦ norm_nonneg _
    exact htopL.trans htopR.symm

lemma diagTraceENorm_eq_tsum_colSeq (A : UpperTriMatrix) (k : ℕ) :
    diagTraceENorm A k = ∑' m : ℕ+, ‖colSeq A m k‖ₑ := by
  rw [diagTraceENorm_eq_tsum_enorm]
  refine (tsum_eq_tsum_of_ne_zero_bij (fun l ↦ shiftIndex l.1 k) ?_ ?_ ?_).symm
  · rintro ⟨l₁, _⟩ ⟨l₂, _⟩ h; exact Subtype.ext (shiftIndex_injective_left k h)
  · intro m hm
    simp only [Function.mem_support, ne_eq, eNorm_eq_zero] at hm
    have hk : k < (m : ℕ) := by by_contra hle; exact hm (colSeq_apply_of_le A m (not_lt.mp hle))
    refine ⟨⟨pnatSub m hk, ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq, eNorm_eq_zero]
      rwa [← colSeq_apply_of_lt A m hk]
    · simp [shiftIndex_pnatSub]
  · intro l
    have hk : k < (shiftIndex l.1 k : ℕ) := by simp [shiftIndex_coe]
    rw [colSeq_apply_of_lt _ _ hk, pnatSub_shiftIndex]

@[simp] lemma diagTraceENorm_zero (k : ℕ) : diagTraceENorm 0 k = 0 := by
  simp [diagTraceENorm_eq_tsum_enorm]

lemma diagTraceENorm_add_le (A B : UpperTriMatrix) (k : ℕ) :
    diagTraceENorm (A + B) k ≤ diagTraceENorm A k + diagTraceENorm B k := by
  simp only [diagTraceENorm_eq_tsum_enorm, diagEntry_add,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum (fun l ↦ eNorm_add_le _ _) CompleteLattice.summable

@[simp] lemma diagTraceENorm_neg (A : UpperTriMatrix) (k : ℕ) :
    diagTraceENorm (-A) k = diagTraceENorm A k := by simp [diagTraceENorm_eq_tsum_enorm]

@[simp] lemma diagTraceENorm_smul (c : ℂ) (A : UpperTriMatrix) (k : ℕ) :
    diagTraceENorm (c • A) k = ‖c‖ₑ * diagTraceENorm A k := by
  simp [diagTraceENorm_eq_tsum_enorm, eNorm_mul, ENNReal.tsum_mul_left]

@[simp] lemma diagOpENorm_zero (k : ℕ) : diagOpENorm 0 k = 0 := by
  simp [diagOpENorm_eq_iSup_enorm]

lemma diagOpENorm_add_le (A B : UpperTriMatrix) (k : ℕ) :
    diagOpENorm (A + B) k ≤ diagOpENorm A k + diagOpENorm B k := by
  rw [diagOpENorm_def, diagOpENorm_def, diagOpENorm_def, diagMat_add]; exact opENorm_add_le _ _

@[simp] lemma diagOpENorm_neg (A : UpperTriMatrix) (k : ℕ) :
    diagOpENorm (-A) k = diagOpENorm A k := by simp [diagOpENorm_eq_iSup_enorm]

@[simp] lemma diagOpENorm_smul (c : ℂ) (A : UpperTriMatrix) (k : ℕ) :
    diagOpENorm (c • A) k = ‖c‖ₑ * diagOpENorm A k := by
  rw [diagOpENorm_def, diagOpENorm_def, diagMat_smul]; exact opENorm_smul _ _

/-- A bounded operator representing the `k`-th diagonal `diagMat A k` is compact iff its
diagonal entries tend to `0` along `cofinite`. -/
theorem isCompactOperator_representsOp_diagMat_iff {A : UpperTriMatrix} {k : ℕ}
    {M : ell2 →L[ℂ] ell2} (hM : RepresentsOp (diagMat A k) M) :
    IsCompactOperator M ↔ Tendsto (fun l : ℕ+ ↦ ‖diagEntry A k l‖) cofinite (𝓝 0) := by
  have hbdd := (representsOp_diagMat_iff A k).mp ⟨M, hM⟩
  have hMeq : M = diagMatCLM A k hbdd := hM.unique (representsOp_diagMatCLM A k hbdd)
  let d : ℓ^∞(ℕ+, ℂ) := ⟨fun l ↦ diagEntry A k l, memℓp_infty hbdd⟩
  have hd_eq : lp.diagonalCLM (p := 2) d = M ∘L shiftRight k := by
    apply opEntry_ext; intro j m
    rw [opEntry_def (M ∘L shiftRight k), ContinuousLinearMap.comp_apply, shiftRight_ell2Basis,
      ← opEntry_def, hM, diagMat_apply, opEntry_eq_apply]
    change lp.diagonalCLM (p := 2) d (ell2Basis m) j = _
    rw [lp.diagonalCLM_apply, ell2Basis_apply]
    have hshift : shiftIndex m k = shiftIndex j k ↔ j = m :=
      ⟨fun h ↦ (shiftIndex_injective_left k h).symm, fun h ↦ by subst h; rfl⟩
    by_cases hm : j = m
    · rw [ite_eq_left hm, ite_eq_left (hshift.mpr hm), mul_one, ← hm]; rfl
    · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm (hshift.mp h)), mul_zero]
  constructor
  · intro hcomp
    have hdcomp : IsCompactOperator (lp.diagonalCLM (p := 2) d) := by
      rw [hd_eq]; exact hcomp.comp_clm (shiftRight k)
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_cofinite]; by_contra hinf
    have htb : TotallyBounded (lp.diagonalCLM (p := 2) d '' closedBall (0 : ell2) 1) :=
      (IsCompactOperator.isCompact_closure_image_closedBall
        (f := (lp.diagonalCLM (p := 2) d).toLinearMap) hdcomp 1).totallyBounded.subset
        subset_closure
    obtain ⟨s, hs_fin, hs⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    have hinf' : {l : ℕ+ | ε ≤ ‖d l‖}.Infinite := fun hfin ↦ hinf (hfin.subset fun l hl ↦ by
      simpa [Real.dist_eq, sub_zero, not_lt] using hl)
    obtain ⟨t, ht, htcard⟩ := hinf'.exists_subset_card_eq (hs_fin.toFinset.card + 1)
    let f : ℕ+ → ell2 := fun l ↦ lp.diagonalCLM (p := 2) d (ell2Basis l)
    have hmem_im : ∀ l ∈ t, f l ∈ ⋃ y ∈ hs_fin.toFinset, ball y (ε / 2) := fun l _ ↦ by
      have hsub := hs ⟨ell2Basis l,
        by rw [mem_closedBall_zero_iff, orthonormal_ell2Basis.1 l], rfl⟩
      simpa [hs_fin.mem_toFinset] using hsub
    have hne_s : hs_fin.toFinset.Nonempty := by
      have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨l₀, hl₀⟩ := ht_ne
      obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.mp (hmem_im l₀ hl₀)
      exact ⟨y₀, hy₀⟩
    have hchoice : ∃ y ∈ hs_fin.toFinset, ∃ l₁ ∈ t, ∃ l₂ ∈ t, l₁ ≠ l₂ ∧
        f l₁ ∈ ball y (ε / 2) ∧ f l₂ ∈ ball y (ε / 2) := by
      by_contra hno; push Not at hno
      have hex : ∀ l : ℕ+, ∃ y ∈ hs_fin.toFinset, l ∈ t → f l ∈ ball y (ε / 2) := by
        intro l
        by_cases hl : l ∈ t
        · obtain ⟨y, hy, hfy⟩ := Set.mem_iUnion₂.mp (hmem_im l hl)
          exact ⟨y, hy, fun _ ↦ hfy⟩
        · obtain ⟨y₀, hy₀⟩ := hne_s
          exact ⟨y₀, hy₀, fun h' ↦ False.elim (hl h')⟩
      choose g hg using hex
      have hinj : Set.InjOn g t := fun l₁ hl₁ l₂ hl₂ heq ↦ by
        by_contra hne
        exact hno (g l₁) (hg l₁).1 l₁ hl₁ l₂ hl₂ hne ((hg l₁).2 hl₁)
          (heq.symm ▸ (hg l₂).2 hl₂)
      have := Finset.card_le_card_of_injOn g (fun l _ ↦ (hg l).1) hinj; omega
    obtain ⟨y, _, l₁, hl₁, l₂, hl₂, hne, hball₁, hball₂⟩ := hchoice
    have hdist_lt : dist (f l₁) (f l₂) < ε := by
      calc dist (f l₁) (f l₂) ≤ dist (f l₁) y + dist y (f l₂) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hball₁ (by simpa [dist_comm] using hball₂)
        _ = ε := add_halves ε
    have hnorm_ge : ε ≤ ‖f l₁ - f l₂‖ := by
      have hfl (l : ℕ+) : f l = d l • ell2Basis l := by
        apply lp.ext; funext j
        change lp.diagonalCLM (p := 2) d (ell2Basis l) j = _
        rw [lp.diagonalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ell2Basis_apply]
        by_cases hj : j = l
        · rw [hj, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hj, mul_zero, mul_zero]
      have hsq : ‖f l₁ - f l₂‖ ^ 2 = ‖d l₁‖ ^ 2 + ‖d l₂‖ ^ 2 := by
        rw [hfl l₁, hfl l₂, norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
          inner_ell2Basis, ite_eq_right hne, mul_zero, mul_zero,
          RCLike.re_to_complex, Complex.zero_re, mul_zero, sub_zero, norm_smul, norm_smul,
          orthonormal_ell2Basis.1 l₁, orthonormal_ell2Basis.1 l₂, mul_one, mul_one]
      have hsq_ge : ε ^ 2 ≤ ‖f l₁ - f l₂‖ ^ 2 := by
        rw [hsq]; have : ε ≤ ‖d l₁‖ := ht hl₁; nlinarith [sq_nonneg (‖d l₂‖)]
      exact (pow_le_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero).mp hsq_ge
    rw [dist_eq_norm] at hdist_lt; linarith
  · intro htend; rw [hMeq, diagMatCLM]
    exact (lp.isCompactOperator_diagonalCLM (p := 2) d htend).comp_clm (shiftLeft k)

end DiagonalNorms

end Papers.arxiv_2607_17846
