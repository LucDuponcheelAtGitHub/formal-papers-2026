/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garreth Kemp, Sanjaye Ramgoolam,
   "Gauge-string duality, monomial bases and graph determinants", arXiv:2603.05259 (v2),
   https://arxiv.org/abs/2603.05259v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.BrauerAlgebra.Basic
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Wedderburn Matrix Units, Maximal Commutative Subalgebras, and Centralizer Algebras

Formalizes Section 8.3 (`\label{sec:MUandMultMat}`, lines 1978--2027) of Garreth Kemp and Sanjaye
Ramgoolam, *Gauge-string duality, monomial bases and graph determinants* (`arXiv:2603.05259v2`).

## Main declarations

* `blockRep`, `matrixUnit`, `matrixUnit_mul_matrixUnit`, `matrixUnitBasis`,
  `finrank_eq_sum_sq_degree`: Wedderburn block representations `D^R`, matrix units `Q^R_{ij}`,
  multiplication law `Q^R_{ij} Q^S_{kl} = δ^{RS} δ_{jk} Q^R_{il}` (L1992), and `dim A = ∑ d_R^2`
  (L1994).
* `weightedTracePairing`, `weightedTracePairing_nondegenerate`, `matrixUnit_eq_dual_basis_sum`,
  `trace_mulLeft_eq_sum_degree_mul_trace`, `trace_mulLeft_monoidAlgebra`,
  `matrixUnit_groupAlgebra_eq`, `sum_sq_degree_eq_card`: dual-basis expansion `QsandDsGenA` (L1999)
  and its finite group-algebra specialization `QsandDs` (L1988, L1994).
* `diagSubalgebra`, `diagSubalgebraAlgEquiv`, `diagSubalgebra_comm`, `diagMatrixUnitBasis`,
  `diagMatrixUnit_completeOrthogonalIdempotents`, `finrank_diagSubalgebra`,
  `centralizer_diagSubalgebra_eq_self`, `diagMatrixUnit_mul_matrixUnit`,
  `matrixUnit_mul_diagMatrixUnit`, `diagMatrixUnit_mul_mul_diagMatrixUnit`,
  `joint_unit_eigenstate_iff`: maximal commutative diagonal subalgebra of dimension `∑ d_R`
  (L1981--1985, L2021) and joint left/right unit-eigenstate characterization of `Q^R_{ij}`
  (L2021--2023).
* `blockPermSubgroup`, `blockPermSubgroupMulEquiv`, `twoMatrixCentralizerAlg`,
  `mem_twoMatrixCentralizerAlg_iff`, `diagPermHom`, `tensorCentralizerAlg`,
  `mem_tensorCentralizerAlg_iff`: permutation centralizer algebras `A(m, n)` (L2010--2011) and
  `K(n)` (L2015), with concrete membership and non-membership witnesses.
* `wallCharge`, `IsWalledBrauerDiagram`, `isWalledBrauerDiagram_permToBrauer_iff`,
  `isWalledBrauerDiagram_capCup_iff`, `isWalledBrauerDiagram_composeDiagram`, `walledBrauerAlg`,
  `walledBrauerCentralizerAlg`, `mem_walledBrauerCentralizerAlg_iff`: walled Brauer algebra
  `B_N(m, n)` and its centralizer `A(B_N(m, n))` on `TauCeti.BrauerAlgebra` (L2013, L2019--2020,
  L2026), with concrete membership, non-membership, and non-semisimple nilpotent witnesses.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2603_05259

/-! ### 1. Wedderburn Matrix Units and Dual-Basis / Group-Algebra Formulas -/

section WedderburnMatrixUnits

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable (P : TauCeti.SplitWedderburnAlgebraPresentation K A)

/-- The `R`-th block representation `D^R : A →ₐ[K] M_{d_R}(K)` attached to `P`
(Section 8.3, lines 1988, 1999). -/
def blockRep (R : Fin P.blockCount) :
    A →ₐ[K] Matrix (Fin (P.degree R)) (Fin (P.degree R)) K :=
  (Pi.evalAlgHom K (fun S ↦ Matrix (Fin (P.degree S)) (Fin (P.degree S)) K) R).comp
    P.equiv.toAlgHom

/-- Evaluation of `blockRep P R` on `a : A`. -/
theorem blockRep_apply (R : Fin P.blockCount) (a : A) :
    blockRep P R a = P.equiv a R := by
  rfl

/-- The Wedderburn matrix unit `Q^R_{ij} ∈ A` corresponding to `E_{ij}` in block `R`
(Section 8.3, lines 1986--1994). -/
def matrixUnit (R : Fin P.blockCount) (i j : Fin (P.degree R)) : A :=
  P.equiv.symm (Pi.single R (Matrix.single i j (1 : K)))

/-- In its own block `R`, `matrixUnit P R i j` maps to `Matrix.single i j 1`. -/
@[simp]
theorem blockRep_matrixUnit_same (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    blockRep P R (matrixUnit P R i j) = Matrix.single i j (1 : K) := by
  simp [blockRep, matrixUnit]

/-- In any block `S ≠ R`, `matrixUnit P R i j` maps to zero. -/
theorem blockRep_matrixUnit_of_ne {R S : Fin P.blockCount} (hSR : S ≠ R)
    (i j : Fin (P.degree R)) :
    blockRep P S (matrixUnit P R i j) = 0 := by
  simp [blockRep, matrixUnit, Pi.single_eq_of_ne hSR]

/-- Same-block multiplication of matrix units: `Q^R_{ij} Q^R_{kl} = δ_{jk} Q^R_{il}`
(Section 8.3, line 1992). -/
theorem matrixUnit_mul_matrixUnit_same (R : Fin P.blockCount) (i j k l : Fin (P.degree R)) :
    matrixUnit P R i j * matrixUnit P R k l = if j = k then matrixUnit P R i l else 0 := by
  apply P.equiv.injective; funext S
  change blockRep P S (matrixUnit P R i j * matrixUnit P R k l) =
    blockRep P S (if j = k then matrixUnit P R i l else 0)
  rw [map_mul]
  by_cases hSR : S = R
  · subst hSR
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  · rw [blockRep_matrixUnit_of_ne P hSR, zero_mul]
    split_ifs
    · exact (blockRep_matrixUnit_of_ne P hSR i l).symm
    · simp

/-- Distinct-block multiplication of matrix units vanishes: `Q^R_{ij} Q^S_{kl} = 0` for `R ≠ S`
(Section 8.3, line 1992). -/
theorem matrixUnit_mul_matrixUnit_of_ne {R S : Fin P.blockCount} (hRS : R ≠ S)
    (i j : Fin (P.degree R)) (k l : Fin (P.degree S)) :
    matrixUnit P R i j * matrixUnit P S k l = 0 := by
  apply P.equiv.injective; funext T
  change blockRep P T (matrixUnit P R i j * matrixUnit P S k l) = blockRep P T 0
  rw [map_mul, map_zero]
  by_cases hTR : T = R
  · subst hTR; rw [blockRep_matrixUnit_of_ne P hRS, mul_zero]
  · rw [blockRep_matrixUnit_of_ne P hTR, zero_mul]

/-- Full matrix-unit multiplication law `Q^R_{ij} Q^S_{kl} = δ^{RS} δ_{jk} Q^R_{il}`
(Section 8.3, line 1992). -/
theorem matrixUnit_mul_matrixUnit (R S : Fin P.blockCount)
    (i j : Fin (P.degree R)) (k l : Fin (P.degree S)) :
    matrixUnit P R i j * matrixUnit P S k l =
      if h : R = S then
        if j = h ▸ k then matrixUnit P R i (h ▸ l) else 0
      else 0 := by
  by_cases h : R = S
  · subst h; simp only [↓reduceDIte]; exact matrixUnit_mul_matrixUnit_same P R i j k l
  · simp only [h, ↓reduceDIte]; exact matrixUnit_mul_matrixUnit_of_ne P h i j k l

private def matrixCoordLinearEquiv :
    A ≃ₗ[K] ((Σ R : Fin P.blockCount, Fin (P.degree R) × Fin (P.degree R)) → K) where
  toFun a p := blockRep P p.1 a p.2.1 p.2.2
  map_add' _ _ := funext fun _ ↦ by simp [map_add]
  map_smul' _ _ := funext fun _ ↦ by simp [map_smul]
  invFun f := P.equiv.symm fun R ↦ Matrix.of fun i j ↦ f ⟨R, i, j⟩
  left_inv _ := P.equiv.injective <| funext fun _ ↦ Matrix.ext fun _ _ ↦ by simp [blockRep_apply]
  right_inv _ := funext fun ⟨_, _, _⟩ ↦ by simp [blockRep_apply]

/-- The Wedderburn matrix units `{Q^R_{ij}}` form a `K`-basis of `A` (Section 8.3, line 1994). -/
noncomputable def matrixUnitBasis :
    Module.Basis (Σ R : Fin P.blockCount, Fin (P.degree R) × Fin (P.degree R)) K A :=
  Module.Basis.ofEquivFun (matrixCoordLinearEquiv P)

/-- The `⟨R, i, j⟩`-th vector of `matrixUnitBasis P` is `matrixUnit P R i j`. -/
@[simp]
theorem matrixUnitBasis_apply (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    matrixUnitBasis P ⟨R, i, j⟩ = matrixUnit P R i j := by
  rw [matrixUnitBasis, Module.Basis.coe_ofEquivFun]
  apply P.equiv.injective; funext S; ext k l
  change P.equiv ((matrixCoordLinearEquiv P).symm
      (Pi.single (M := fun _ ↦ K)
        (⟨R, i, j⟩ : Σ T : Fin P.blockCount, Fin (P.degree T) × Fin (P.degree T)) (1 : K)))
      S k l = blockRep P S (matrixUnit P R i j) k l
  simp only [matrixCoordLinearEquiv, LinearEquiv.coe_symm_mk, AlgEquiv.apply_symm_apply,
    Matrix.of_apply]
  by_cases hSR : S = R
  · subst hSR; rw [blockRep_matrixUnit_same, Matrix.single_apply]
    by_cases hki : i = k <;> by_cases hlj : j = l
    · subst hki; subst hlj; simp
    · simp [hlj, Ne.symm hlj]
    · simp [hki, Ne.symm hki]
    · simp [hki, Ne.symm hki]
  · rw [blockRep_matrixUnit_of_ne P hSR, Matrix.zero_apply]
    exact Pi.single_eq_of_ne (fun heq ↦ hSR (congrArg Sigma.fst heq)) _

/-- Coordinates of `a : A` in `matrixUnitBasis P` are the matrix entries `D^R(a)_{ij}`. -/
@[simp]
theorem matrixUnitBasis_repr_apply (a : A) (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    (matrixUnitBasis P).repr a ⟨R, i, j⟩ = blockRep P R a i j := by
  rfl

/-- Dimension formula for a split Wedderburn algebra: `dim_K A = ∑_R d_R^2`
(Section 8.3, line 1994). -/
theorem finrank_eq_sum_sq_degree :
    Module.finrank K A = ∑ R : Fin P.blockCount, (P.degree R) ^ 2 := by
  rw [Module.finrank_eq_card_basis (matrixUnitBasis P), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- Weighted trace pairing `⟨a, b⟩_w = ∑_R w_R Tr(D^R(a) D^R(b))` on `A`
(Section 8.3, lines 1999--2001). -/
def weightedTracePairing (w : Fin P.blockCount → K) : LinearMap.BilinForm K A :=
  LinearMap.mk₂ K
    (fun a b ↦ ∑ R : Fin P.blockCount, w R * Matrix.trace (blockRep P R a * blockRep P R b))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_left_comm,
        Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, Matrix.trace_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm,
        Finset.mul_sum])

/-- Evaluation formula for `weightedTracePairing`. -/
@[simp]
theorem weightedTracePairing_apply (w : Fin P.blockCount → K) (a b : A) :
    weightedTracePairing P w a b =
      ∑ R : Fin P.blockCount, w R * Matrix.trace (blockRep P R a * blockRep P R b) := by
  rfl

/-- `weightedTracePairing` is symmetric. -/
theorem weightedTracePairing_symm (w : Fin P.blockCount → K) (a b : A) :
    weightedTracePairing P w a b = weightedTracePairing P w b a := by
  simp only [weightedTracePairing_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.trace_mul_comm]

/-- Pairing a matrix unit `Q^R_{ij}` on the left with `a : A` extracts `w_R D^R(a)_{ji}`. -/
theorem weightedTracePairing_matrixUnit_left (w : Fin P.blockCount → K)
    (R : Fin P.blockCount) (i j : Fin (P.degree R)) (a : A) :
    weightedTracePairing P w (matrixUnit P R i j) a = w R * blockRep P R a j i := by
  rw [weightedTracePairing_apply, Finset.sum_eq_single R]
  · rw [blockRep_matrixUnit_same, Matrix.trace]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diag]
    · intro k _ hki; exact Matrix.single_mul_apply_of_ne (1 : K) i j k k hki (blockRep P R a)
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro S _ hSR; rw [blockRep_matrixUnit_of_ne P hSR, zero_mul, Matrix.trace_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ R) h

/-- Pairing `a : A` with a matrix unit `Q^R_{ij}` on the right extracts `w_R D^R(a)_{ji}`. -/
theorem weightedTracePairing_matrixUnit_right (w : Fin P.blockCount → K) (a : A)
    (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    weightedTracePairing P w a (matrixUnit P R i j) = w R * blockRep P R a j i := by
  rw [weightedTracePairing_symm, weightedTracePairing_matrixUnit_left]

/-- `weightedTracePairing P w` is non-degenerate whenever every block weight `w R` is nonzero
(Section 8.3, line 2001). -/
theorem weightedTracePairing_nondegenerate (w : Fin P.blockCount → K) (hw : ∀ R, w R ≠ 0) :
    (weightedTracePairing P w).Nondegenerate := by
  have hleft : (weightedTracePairing P w).SeparatingLeft := by
    intro a ha
    apply P.equiv.injective; funext R; ext i j
    rw [map_zero]
    change blockRep P R a i j = 0
    have h0 := ha (matrixUnit P R j i)
    rw [weightedTracePairing_matrixUnit_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hw R)
  exact ⟨hleft, fun b hb ↦ hleft b fun a ↦ (weightedTracePairing_symm P w b a).trans (hb a)⟩

/-- Dual-basis matrix-unit formula (`QsandDsGenA`, Section 8.3, line 1999):
for a finite basis `b` of `A` and dual family `bDual` under `weightedTracePairing P w`,
`Q^R_{ij} = w_R ∑_u D^R(b_u^*)_{ji} b_u`. -/
theorem matrixUnit_eq_dual_basis_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Fin P.blockCount → K) (b : Module.Basis ι K A) (bDual : ι → A)
    (hdual : ∀ u v, weightedTracePairing P w (b u) (bDual v) = if u = v then 1 else 0)
    (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    matrixUnit P R i j = w R • ∑ u : ι, (blockRep P R (bDual u) j i) • b u := by
  have hcoeff : ∀ v : ι, b.repr (matrixUnit P R i j) v = w R * blockRep P R (bDual v) j i := by
    intro v
    have h1 := weightedTracePairing_matrixUnit_left P w R i j (bDual v)
    conv_lhs at h1 => rw [← b.sum_repr (matrixUnit P R i j)]
    rw [map_sum, LinearMap.sum_apply] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  conv_lhs => rw [← b.sum_repr (matrixUnit P R i j)]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hcoeff u, mul_smul]

/-- Trace of left multiplication on `A`: `Tr(L_x) = ∑_R d_R Tr(D^R(x))`. -/
theorem trace_mulLeft_eq_sum_degree_mul_trace (x : A) :
    LinearMap.trace K A (LinearMap.mulLeft K x) =
      ∑ R : Fin P.blockCount, (P.degree R : K) * Matrix.trace (blockRep P R x) := by
  rw [LinearMap.trace_eq_matrix_trace K (matrixUnitBasis P) (LinearMap.mulLeft K x)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin (P.degree R),
      (matrixUnitBasis P).repr (x * matrixUnitBasis P ⟨R, i, j⟩) ⟨R, i, j⟩ =
        blockRep P R x i i := fun i j ↦ by
    rw [matrixUnitBasis_apply, matrixUnitBasis_repr_apply, map_mul, blockRep_matrixUnit_same,
      Matrix.mul_single_apply_same, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

end WedderburnMatrixUnits

section GroupAlgebraMatrixUnits

/-- Trace of left multiplication on a finite group algebra: `Tr(L_x) = |G| · coeff_1(x)`. -/
theorem trace_mulLeft_monoidAlgebra {R G : Type*} [CommSemiring R] [Group G] [Fintype G]
    (x : MonoidAlgebra R G) :
    LinearMap.trace R (MonoidAlgebra R G) (LinearMap.mulLeft R x) =
      (Fintype.card G : R) * x.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (MonoidAlgebra.basis G R) (LinearMap.mulLeft R x)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  have hterm : ∀ g : G,
      (MonoidAlgebra.basis G R).repr (x * MonoidAlgebra.single g 1) g = x.coeff 1 := fun g ↦ by
    change (x * MonoidAlgebra.single g 1).coeff g = x.coeff 1
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_inv_cancel, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Group-algebra matrix-unit formula (`QsandDs`, Section 8.3, line 1988):
`Q^R_{ij} = (d_R / |G|) ∑_{g ∈ G} D^R(g⁻¹)_{ji} g`. -/
theorem matrixUnit_groupAlgebra_eq {K G : Type*} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0)
    (P : TauCeti.SplitWedderburnAlgebraPresentation K (MonoidAlgebra K G))
    (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    matrixUnit P R i j =
      ((P.degree R : K) / (Fintype.card G : K)) •
        ∑ g : G, (blockRep P R (MonoidAlgebra.single g⁻¹ 1) j i) •
          MonoidAlgebra.single g (1 : K) := by
  classical
  let w : Fin P.blockCount → K := fun S ↦ (P.degree S : K) / (Fintype.card G : K)
  have hdual : ∀ u v : G,
      weightedTracePairing P w (MonoidAlgebra.basis G K u) (MonoidAlgebra.single v⁻¹ 1) =
        if u = v then 1 else 0 := by
    intro u v
    rw [MonoidAlgebra.basis_apply, weightedTracePairing_apply]
    have hsum :
        ∑ S : Fin P.blockCount, w S * Matrix.trace (blockRep P S (MonoidAlgebra.single u 1) *
            blockRep P S (MonoidAlgebra.single v⁻¹ 1)) =
          (∑ S : Fin P.blockCount, (P.degree S : K) * Matrix.trace
            (blockRep P S (MonoidAlgebra.single u 1 * MonoidAlgebra.single v⁻¹ 1))) /
              (Fintype.card G : K) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [w]
      rw [map_mul, div_eq_mul_inv, mul_right_comm]
    rw [hsum, ← trace_mulLeft_eq_sum_degree_mul_trace P, trace_mulLeft_monoidAlgebra,
      mul_div_cancel_left₀ _ hcard, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [mul_inv_eq_one]
  simpa [w, MonoidAlgebra.basis_apply] using
    matrixUnit_eq_dual_basis_sum P w (MonoidAlgebra.basis G K)
      (fun g ↦ MonoidAlgebra.single g⁻¹ (1 : K)) hdual R i j

/-- Sum of squared irreducible degrees equals the group order: `∑_R d_R^2 = |G|`
(Section 8.3, line 1994). -/
theorem sum_sq_degree_eq_card {K G : Type*} [Field K] [Group G] [Fintype G]
    (P : TauCeti.SplitWedderburnAlgebraPresentation K (MonoidAlgebra K G)) :
    ∑ R : Fin P.blockCount, (P.degree R) ^ 2 = Fintype.card G := by
  rw [← finrank_eq_sum_sq_degree P, Module.finrank_eq_card_basis (MonoidAlgebra.basis G K)]

end GroupAlgebraMatrixUnits

/-! ### 2. Maximal Commutative Diagonal Subalgebra and Off-Diagonal Eigenstate Characterization -/

section DiagonalSubalgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable (P : TauCeti.SplitWedderburnAlgebraPresentation K A)

/-- The diagonal subalgebra of `A` attached to `P`: elements whose image in every block `R` is
diagonal (Section 8.3, lines 1981--1985, 2021). -/
def diagSubalgebra : Subalgebra K A where
  carrier := { a : A | ∀ (R : Fin P.blockCount) (i j : Fin (P.degree R)), i ≠ j →
    blockRep P R a i j = 0 }
  mul_mem' {a b} ha hb R i j hij := by
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hb R i j hij, mul_zero]
    · rw [ha R i k hik, zero_mul]
  one_mem' R i j hij := by rw [map_one, Matrix.one_apply_ne hij]
  add_mem' ha hb R i j hij := by
    rw [map_add, Matrix.add_apply, ha R i j hij, hb R i j hij, add_zero]
  zero_mem' R i j _ := by rw [map_zero, Matrix.zero_apply]
  algebraMap_mem' c R i j hij := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_zero]

/-- Membership criterion for `diagSubalgebra P`. -/
@[simp]
theorem mem_diagSubalgebra {a : A} :
    a ∈ diagSubalgebra P ↔
      ∀ (R : Fin P.blockCount) (i j : Fin (P.degree R)), i ≠ j → blockRep P R a i j = 0 :=
  Iff.rfl

/-- Every diagonal matrix unit `Q^R_{ii}` belongs to `diagSubalgebra P`. -/
theorem matrixUnit_diag_mem_diagSubalgebra (R : Fin P.blockCount) (i : Fin (P.degree R)) :
    matrixUnit P R i i ∈ diagSubalgebra P := by
  intro S k l hkl
  by_cases hSR : S = R
  · subst hSR; rw [blockRep_matrixUnit_same, Matrix.single_apply]
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hkl
    · rfl
  · rw [blockRep_matrixUnit_of_ne P hSR, Matrix.zero_apply]

/-- Canonical algebra isomorphism `diagSubalgebra P ≃ₐ[K] ((Σ R, Fin (P.degree R)) → K)`. -/
def diagSubalgebraAlgEquiv :
    diagSubalgebra P ≃ₐ[K] ((Σ R : Fin P.blockCount, Fin (P.degree R)) → K) where
  toFun x p := blockRep P p.1 x.1 p.2 p.2
  invFun f :=
    ⟨P.equiv.symm fun R ↦ Matrix.diagonal fun i ↦ f ⟨R, i⟩, fun R i j hij ↦ by
      simp [blockRep_apply, Matrix.diagonal_apply_ne _ hij]⟩
  left_inv x := by
    apply Subtype.ext; apply P.equiv.injective; funext R; ext i j
    simp only [AlgEquiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij; simp [blockRep_apply]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact (x.2 R i j hij).symm
  right_inv _ := funext fun ⟨_, _⟩ ↦ by simp [blockRep_apply]
  map_mul' x y := funext fun ⟨R, i⟩ ↦ by
    change blockRep P R (x.1 * y.1) i i = blockRep P R x.1 i i * blockRep P R y.1 i i
    rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki; rw [x.2 R i k hki.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  map_add' x y := funext fun ⟨R, i⟩ ↦ by
    change blockRep P R (x.1 + y.1) i i = blockRep P R x.1 i i + blockRep P R y.1 i i
    rw [map_add, Matrix.add_apply]
  commutes' c := funext fun ⟨R, i⟩ ↦ by
    change blockRep P R (algebraMap K A c) i i = c
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]

/-- Evaluation formula for `diagSubalgebraAlgEquiv P`. -/
@[simp]
theorem diagSubalgebraAlgEquiv_apply (x : diagSubalgebra P)
    (R : Fin P.blockCount) (i : Fin (P.degree R)) :
    diagSubalgebraAlgEquiv P x ⟨R, i⟩ = blockRep P R x.1 i i := by
  rfl

/-- `diagSubalgebra P` is commutative (Section 8.3, lines 1981, 2021). -/
theorem diagSubalgebra_comm {a b : A} (ha : a ∈ diagSubalgebra P) (hb : b ∈ diagSubalgebra P) :
    a * b = b * a :=
  congrArg Subtype.val <| (diagSubalgebraAlgEquiv P).injective
    (a₁ := (⟨a, ha⟩ : diagSubalgebra P) * ⟨b, hb⟩)
    (a₂ := (⟨b, hb⟩ : diagSubalgebra P) * ⟨a, ha⟩) <| by
    rw [map_mul, map_mul, mul_comm]

/-- Under `(diagSubalgebraAlgEquiv P).symm`, `e_{⟨R, i⟩}` maps to `Q^R_{ii}`. -/
@[simp]
theorem diagSubalgebraAlgEquiv_symm_single (R : Fin P.blockCount) (i : Fin (P.degree R)) :
    (diagSubalgebraAlgEquiv P).symm (Pi.single ⟨R, i⟩ (1 : K)) =
      ⟨matrixUnit P R i i, matrixUnit_diag_mem_diagSubalgebra P R i⟩ := by
  apply (diagSubalgebraAlgEquiv P).injective; funext ⟨S, k⟩
  rw [AlgEquiv.apply_symm_apply, diagSubalgebraAlgEquiv_apply]
  by_cases hSR : S = R
  · subst hSR; rw [blockRep_matrixUnit_same, Matrix.single_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  · rw [blockRep_matrixUnit_of_ne P hSR, Matrix.zero_apply]
    exact Pi.single_eq_of_ne (fun heq ↦ hSR (congrArg Sigma.fst heq)) _

/-- The diagonal matrix units `{Q^R_{ii}}` form a `K`-basis of `diagSubalgebra P`. -/
noncomputable def diagMatrixUnitBasis :
    Module.Basis (Σ R : Fin P.blockCount, Fin (P.degree R)) K (diagSubalgebra P) :=
  Module.Basis.ofEquivFun (diagSubalgebraAlgEquiv P).toLinearEquiv

/-- The `⟨R, i⟩`-th vector of `diagMatrixUnitBasis P` is `⟨Q^R_{ii}, _⟩`. -/
@[simp]
theorem diagMatrixUnitBasis_apply (R : Fin P.blockCount) (i : Fin (P.degree R)) :
    diagMatrixUnitBasis P ⟨R, i⟩ =
      ⟨matrixUnit P R i i, matrixUnit_diag_mem_diagSubalgebra P R i⟩ := by
  rw [diagMatrixUnitBasis, Module.Basis.coe_ofEquivFun]
  exact diagSubalgebraAlgEquiv_symm_single P R i

/-- The diagonal matrix units form a complete orthogonal idempotent family in `A`
(Section 8.3, lines 1994, 2021). -/
theorem diagMatrixUnit_completeOrthogonalIdempotents :
    CompleteOrthogonalIdempotents
      (fun idx : Σ R : Fin P.blockCount, Fin (P.degree R) ↦ matrixUnit P idx.1 idx.2 idx.2) where
  idem idx := by simp [IsIdempotentElem, matrixUnit_mul_matrixUnit_same]
  ortho := fun ⟨R, i⟩ ⟨S, j⟩ hpq ↦ by
    by_cases hRS : R = S
    · subst hRS
      simp [matrixUnit_mul_matrixUnit_same, show i ≠ j from fun h ↦ hpq (by rw [h])]
    · exact matrixUnit_mul_matrixUnit_of_ne P hRS i i j j
  complete := by
    have hsub : ∑ p : Σ R : Fin P.blockCount, Fin (P.degree R), diagMatrixUnitBasis P p = 1 := by
      apply (diagSubalgebraAlgEquiv P).injective; funext q
      rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply]
      have hterm : ∀ p : Σ R : Fin P.blockCount, Fin (P.degree R),
          diagSubalgebraAlgEquiv P (diagMatrixUnitBasis P p) q =
            Pi.single (M := fun _ ↦ K) p (1 : K) q := fun ⟨R, i⟩ ↦ by
        rw [diagMatrixUnitBasis_apply, ← diagSubalgebraAlgEquiv_symm_single,
          AlgEquiv.apply_symm_apply]
      simp_rw [hterm]; simp [Pi.single_apply]
    have hcoe := congrArg (diagSubalgebra P).val hsub
    have hval : ∀ x : Σ R : Fin P.blockCount, Fin (P.degree R),
        ((diagMatrixUnitBasis P x : diagSubalgebra P) : A) = matrixUnit P x.1 x.2 x.2 :=
      fun ⟨R, i⟩ ↦ by simp
    simpa [map_sum, hval] using hcoe

/-- Dimension of the maximal commutative diagonal subalgebra: `dim_K(diagSubalgebra P) = ∑_R d_R`
(Section 8.3, line 1984). -/
theorem finrank_diagSubalgebra :
    Module.finrank K (diagSubalgebra P) = ∑ R : Fin P.blockCount, P.degree R := by
  rw [Module.finrank_eq_card_basis (diagMatrixUnitBasis P), Fintype.card_sigma]; simp

/-- Maximal commutativity of `diagSubalgebra P`: its centralizer in `A` equals itself
(Section 8.3, lines 1981, 2021). -/
theorem centralizer_diagSubalgebra_eq_self :
    Subalgebra.centralizer K (diagSubalgebra P : Set A) = diagSubalgebra P := by
  apply le_antisymm
  · intro x hx R i j hij
    rw [Subalgebra.mem_centralizer_iff] at hx
    have hcomm := hx (matrixUnit P R i i) (matrixUnit_diag_mem_diagSubalgebra P R i)
    have hmat := congrArg (fun a ↦ blockRep P R a i j) hcomm
    rw [map_mul, map_mul, blockRep_matrixUnit_same, Matrix.single_mul_apply_same, one_mul,
      Matrix.mul_single_apply_of_ne (1 : K) i i i j hij.symm] at hmat
    exact hmat
  · intro x hx; rw [Subalgebra.mem_centralizer_iff]
    exact fun y hy ↦ diagSubalgebra_comm P hy hx

/-- Left unit-eigenstate equation `Q^R_{ii} Q^R_{ij} = Q^R_{ij}` (Section 8.3, lines 2021--2023).
-/
theorem diagMatrixUnit_mul_matrixUnit (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    matrixUnit P R i i * matrixUnit P R i j = matrixUnit P R i j := by
  simp [matrixUnit_mul_matrixUnit_same]

/-- Right unit-eigenstate equation `Q^R_{ij} Q^R_{jj} = Q^R_{ij}` (Section 8.3, lines 2021--2023).
-/
theorem matrixUnit_mul_diagMatrixUnit (R : Fin P.blockCount) (i j : Fin (P.degree R)) :
    matrixUnit P R i j * matrixUnit P R j j = matrixUnit P R i j := by
  simp [matrixUnit_mul_matrixUnit_same]

/-- Compression by diagonal matrix units: `Q^R_{ii} x Q^R_{jj} = D^R(x)_{ij} Q^R_{ij}`
(Section 8.3, lines 2021--2023). -/
theorem diagMatrixUnit_mul_mul_diagMatrixUnit (R : Fin P.blockCount) (i j : Fin (P.degree R))
    (x : A) :
    matrixUnit P R i i * x * matrixUnit P R j j = (blockRep P R x i j) • matrixUnit P R i j := by
  apply P.equiv.injective; funext S
  change blockRep P S (matrixUnit P R i i * x * matrixUnit P R j j) =
    blockRep P S ((blockRep P R x i j) • matrixUnit P R i j)
  by_cases hSR : S = R
  · subst hSR
    rw [map_mul, map_mul, map_smul, blockRep_matrixUnit_same, blockRep_matrixUnit_same,
      blockRep_matrixUnit_same, Matrix.single_mul_mul_single, one_mul, mul_one,
      Matrix.smul_single, smul_eq_mul, mul_one]
  · rw [map_mul, map_mul, map_smul, blockRep_matrixUnit_of_ne P hSR i i,
      blockRep_matrixUnit_of_ne P hSR i j, zero_mul, zero_mul, smul_zero]

/-- Exact characterization of off-diagonal matrix units (Section 8.3, lines 2021--2023):
`x ∈ A` is simultaneously a left unit-eigenstate of `Q^R_{ii}` and a right unit-eigenstate of
`Q^R_{jj}` if and only if `x` is a scalar multiple of `Q^R_{ij}`. -/
theorem joint_unit_eigenstate_iff (R : Fin P.blockCount) (i j : Fin (P.degree R)) (x : A) :
    (matrixUnit P R i i * x = x ∧ x * matrixUnit P R j j = x) ↔
      ∃ c : K, x = c • matrixUnit P R i j := by
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨blockRep P R x i j, by rw [← diagMatrixUnit_mul_mul_diagMatrixUnit, hl, hr]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨by rw [mul_smul_comm, diagMatrixUnit_mul_matrixUnit],
      by rw [smul_mul_assoc, matrixUnit_mul_diagMatrixUnit]⟩

end DiagonalSubalgebra

/-! ### 3. Permutation Centralizer Algebras `A(m, n)` and `K(n)` -/

section PermutationCentralizers

/-- Commuting with `single g 1` in `MonoidAlgebra K G` is equivalent to conjugation invariance of
coefficients under `g`. -/
theorem commute_single_one_iff_coeff_conj {K G : Type*} [CommSemiring K] [Group G]
    (x : MonoidAlgebra K G) (g : G) :
    MonoidAlgebra.single g (1 : K) * x = x * MonoidAlgebra.single g (1 : K) ↔
      ∀ τ : G, x.coeff (g * τ * g⁻¹) = x.coeff τ := by
  constructor
  · intro h τ
    have hcoeff := congrArg (fun y : MonoidAlgebra K G ↦ y.coeff (g * τ)) h
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, inv_mul_cancel_left] at hcoeff
    exact hcoeff.symm
  · intro h; ext k
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one]
    simpa [mul_assoc] using (h (g⁻¹ * k)).symm

/-- The block-preserving subgroup `S_m × S_n ↪ S_{m+n}` consisting of permutations preserving
`{k : Fin (m + n) | k.val < m}` (Section 8.3, lines 2010--2011). -/
def blockPermSubgroup (m n : ℕ) : Subgroup (Equiv.Perm (Fin (m + n))) where
  carrier := { σ | ∀ k : Fin (m + n), (σ k).val < m ↔ k.val < m }
  mul_mem' hσ hτ k := (hσ _).trans (hτ k)
  one_mem' _ := Iff.rfl
  inv_mem' {σ} hσ k := by simpa using (hσ (σ⁻¹ k)).symm

/-- Membership criterion for `blockPermSubgroup m n`. -/
@[simp]
theorem mem_blockPermSubgroup (m n : ℕ) {σ : Equiv.Perm (Fin (m + n))} :
    σ ∈ blockPermSubgroup m n ↔ ∀ k : Fin (m + n), (σ k).val < m ↔ k.val < m :=
  Iff.rfl

private def blockPermEmb (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* blockPermSubgroup m n :=
  ((Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin m) (Fin n))).codRestrict (blockPermSubgroup m n) fun p k ↦ by
      rcases hx : finSumFinEquiv.symm k with a | b
      · have hk : k = Fin.castAdd n a := by simpa using congrArg finSumFinEquiv hx
        subst hk; simp [Equiv.permCongr_apply]
      · have hk : k = Fin.natAdd m b := by simpa using congrArg finSumFinEquiv hx
        subst hk; simp [Equiv.permCongr_apply]

/-- Canonical group isomorphism `blockPermSubgroup m n ≃* S_m × S_n` constructed via
`finSumFinEquiv` and `Equiv.Perm.sumCongrHom` (Section 8.3, lines 2010--2011). -/
noncomputable def blockPermSubgroupMulEquiv (m n : ℕ) :
    blockPermSubgroup m n ≃* Equiv.Perm (Fin m) × Equiv.Perm (Fin n) :=
  (MulEquiv.ofBijective (blockPermEmb m n) ⟨fun _ _ h ↦ Equiv.Perm.sumCongrHom_injective <|
    (Equiv.permCongrHom finSumFinEquiv).injective (congrArg Subtype.val h), by
    rintro ⟨σ, hσ⟩
    let τ : Equiv.Perm (Fin m ⊕ Fin n) := finSumFinEquiv.symm.permCongr σ
    have hmaps : Set.MapsTo τ (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      refine ⟨⟨(σ (Fin.castAdd n a)).val, (hσ (Fin.castAdd n a)).mpr a.isLt⟩, ?_⟩
      apply finSumFinEquiv.injective; simp [τ, Equiv.permCongr_apply]
    obtain ⟨p, hp⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    refine ⟨p, Subtype.ext ?_⟩
    change finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin m) (Fin n) p) = σ
    rw [hp]; exact finSumFinEquiv.permCongr.apply_symm_apply σ⟩).symm

/-- Cardinality of `blockPermSubgroup m n` is `m! * n!`. -/
theorem card_blockPermSubgroup (m n : ℕ) [Fintype (blockPermSubgroup m n)] :
    Fintype.card (blockPermSubgroup m n) = m.factorial * n.factorial := by
  rw [Fintype.card_congr (blockPermSubgroupMulEquiv m n).toEquiv, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- The permutation centralizer algebra `A(m, n)` for 2-matrix invariants: the centralizer of
`K[S_m × S_n]` inside `K[S_{m+n}]` (Section 8.3, lines 2010--2011). -/
noncomputable def twoMatrixCentralizerAlg (K : Type*) [CommSemiring K] (m n : ℕ) :
    Subalgebra K (MonoidAlgebra K (Equiv.Perm (Fin (m + n)))) :=
  Subalgebra.centralizer K
    (Set.range fun σ : blockPermSubgroup m n ↦
      MonoidAlgebra.single (σ : Equiv.Perm (Fin (m + n))) (1 : K))

/-- Conjugation-invariance characterization of `twoMatrixCentralizerAlg K m n`
(Section 8.3, lines 2010--2011). -/
theorem mem_twoMatrixCentralizerAlg_iff {K : Type*} [CommSemiring K] {m n : ℕ}
    {x : MonoidAlgebra K (Equiv.Perm (Fin (m + n)))} :
    x ∈ twoMatrixCentralizerAlg K m n ↔
      ∀ σ ∈ blockPermSubgroup m n, ∀ τ : Equiv.Perm (Fin (m + n)),
        x.coeff (σ * τ * σ⁻¹) = x.coeff τ := by
  rw [twoMatrixCentralizerAlg, Subalgebra.mem_centralizer_iff]
  exact ⟨fun hx σ hσ τ ↦ (commute_single_one_iff_coeff_conj x σ).mp (hx _ ⟨⟨σ, hσ⟩, rfl⟩) τ,
    fun hx _ ⟨⟨σ, hσ⟩, h⟩ ↦ h ▸ (commute_single_one_iff_coeff_conj x σ).mpr (hx σ hσ)⟩

/-- The diagonal embedding `S_n →* S_n × S_n × S_n` sending `σ ↦ (σ, σ, σ)`
(Section 8.3, line 2015). -/
def diagPermHom (n : ℕ) :
    Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) where
  toFun σ := (σ, σ, σ)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `diagPermHom n`. -/
@[simp]
theorem diagPermHom_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    diagPermHom n σ = (σ, σ, σ) := by
  rfl

/-- The permutation centralizer algebra `K(n)` for 3-index tensor invariants: the centralizer of
diagonally embedded `K[S_n]` inside `K[S_n × S_n × S_n]` (Section 8.3, line 2015). -/
noncomputable def tensorCentralizerAlg (K : Type*) [CommSemiring K] (n : ℕ) :
    Subalgebra K
      (MonoidAlgebra K (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) :=
  Subalgebra.centralizer K
    (Set.range fun σ : Equiv.Perm (Fin n) ↦ MonoidAlgebra.single (diagPermHom n σ) (1 : K))

/-- Conjugation-invariance characterization of `tensorCentralizerAlg K n`
(Section 8.3, line 2015). -/
theorem mem_tensorCentralizerAlg_iff {K : Type*} [CommSemiring K] {n : ℕ}
    {x : MonoidAlgebra K (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))} :
    x ∈ tensorCentralizerAlg K n ↔
      ∀ σ : Equiv.Perm (Fin n),
        ∀ τ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          x.coeff (diagPermHom n σ * τ * (diagPermHom n σ)⁻¹) = x.coeff τ := by
  rw [tensorCentralizerAlg, Subalgebra.mem_centralizer_iff]
  exact ⟨fun hx σ τ ↦ (commute_single_one_iff_coeff_conj x (diagPermHom n σ)).mp (hx _ ⟨σ, rfl⟩) τ,
    fun hx _ ⟨σ, h⟩ ↦ h ▸ (commute_single_one_iff_coeff_conj x (diagPermHom n σ)).mpr (hx σ)⟩

/-! ### 4. Concrete Witnesses on `A(2, 1)` and `K(3)` -/

private theorem eq_one_or_swap01_of_mem_blockPermSubgroup_2_1 {σ : Equiv.Perm (Fin (2 + 1))}
    (hσ : σ ∈ blockPermSubgroup 2 1) : σ = 1 ∨ σ = Equiv.swap (0 : Fin 3) 1 := by
  obtain ⟨⟨σ₁, σ₂⟩, hEq⟩ := (blockPermSubgroupMulEquiv 2 1).symm.surjective ⟨σ, hσ⟩
  have hσ2 : σ₂ = 1 := Subsingleton.elim _ _
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hσ1 : σ₁ = 1 ∨ σ₁ = Equiv.swap (0 : Fin 2) 1 := by
    rcases hfin2 (σ₁ 0) with h0 | h0
    · left; ext x; fin_cases x
      · simp [h0]
      · rcases hfin2 (σ₁ 1) with h1 | h1
        · exact absurd (σ₁.injective (h1.trans h0.symm)) (by decide)
        · simp [h1]
    · right; ext x; fin_cases x
      · simp [h0]
      · rcases hfin2 (σ₁ 1) with h1 | h1
        · simp [h1]
        · exact absurd (σ₁.injective (h1.trans h0.symm)) (by decide)
  have hval : σ = ↑((blockPermSubgroupMulEquiv 2 1).symm (σ₁, σ₂)) := congrArg Subtype.val hEq.symm
  subst hσ2
  rcases hσ1 with rfl | rfl
  · left; rw [hval]; simp
  · right; rw [hval]; ext x
    change (finSumFinEquiv
        (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) 1 (finSumFinEquiv.symm x))).val =
      (Equiv.swap (0 : Fin 3) 1 x).val
    fin_cases x <;> decide

private theorem conj_eq_iff {G : Type*} [Group G] (g a b τ : G) (h : g⁻¹ * a * g = b) :
    a = g * τ * g⁻¹ ↔ b = τ :=
  ⟨fun heq ↦ by rw [← h, heq]; simp [mul_assoc],
    fun heq ↦ by rw [← heq, ← h]; simp [mul_assoc]⟩

/-- Witness in `A(2, 1)`: `single (swap 0 1) 1 ∈ twoMatrixCentralizerAlg ℚ 2 1`. -/
theorem swap01_mem_twoMatrixCentralizerAlg_2_1 :
    MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) ∈
      twoMatrixCentralizerAlg ℚ 2 1 := by
  rw [mem_twoMatrixCentralizerAlg_iff]
  intro σ hσ τ
  rcases eq_one_or_swap01_of_mem_blockPermSubgroup_2_1 hσ with rfl | rfl
  · simp
  · have hiff := conj_eq_iff (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 0 1) (Equiv.swap 0 1) τ
      (by decide)
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]

/-- Non-central orbit-sum witness in `A(2, 1)`:
`single (swap 0 2) 1 + single (swap 1 2) 1 ∈ twoMatrixCentralizerAlg ℚ 2 1`. -/
theorem swap02_add_swap12_mem_twoMatrixCentralizerAlg_2_1 :
    MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 2) (1 : ℚ) +
      MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ) ∈
      twoMatrixCentralizerAlg ℚ 2 1 := by
  rw [mem_twoMatrixCentralizerAlg_iff]
  intro σ hσ τ
  rcases eq_one_or_swap01_of_mem_blockPermSubgroup_2_1 hσ with rfl | rfl
  · simp
  · have h1 := conj_eq_iff (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 0 2) (Equiv.swap 1 2) τ
      (by decide)
    have h2 := conj_eq_iff (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) (Equiv.swap 0 2) τ
      (by decide)
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, h1, h2]
    exact add_comm _ _

/-- Sharpness witness in `A(2, 1)`: `single (swap 0 2) 1 ∉ twoMatrixCentralizerAlg ℚ 2 1`. -/
theorem swap02_not_mem_twoMatrixCentralizerAlg_2_1 :
    MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 2) (1 : ℚ) ∉
      twoMatrixCentralizerAlg ℚ 2 1 := by
  rw [mem_twoMatrixCentralizerAlg_iff]
  intro h
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ blockPermSubgroup 2 1 := by
    rw [mem_blockPermSubgroup]; decide
  have hEq := h (Equiv.swap (0 : Fin 3) 1) hmem (Equiv.swap (0 : Fin 3) 2)
  have hconj : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2 *
      (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap (1 : Fin 3) 2 := by decide
  rw [hconj, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply] at hEq
  have hne : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap (1 : Fin 3) 2 := by decide
  simp [hne] at hEq

/-- Sharpness witness in `K(3)`: `single (swap 0 1, 1, 1) 1 ∉ tensorCentralizerAlg ℚ 3`. -/
theorem swap01_fst_not_mem_tensorCentralizerAlg_3 :
    MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3)), 1) (1 : ℚ) ∉
      tensorCentralizerAlg ℚ 3 := by
  rw [mem_tensorCentralizerAlg_iff]
  intro h
  have hEq := h (Equiv.swap (0 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1, 1, 1)
  have hconj : diagPermHom 3 (Equiv.swap (0 : Fin 3) 2) * (Equiv.swap (0 : Fin 3) 1, 1, 1) *
      (diagPermHom 3 (Equiv.swap (0 : Fin 3) 2))⁻¹ = (Equiv.swap (2 : Fin 3) 1, 1, 1) := by decide
  rw [hconj, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply] at hEq
  have hne : (Equiv.swap (0 : Fin 3) 1, (1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) ≠
      (Equiv.swap (2 : Fin 3) 1, 1, 1) := by decide
  simp [hne] at hEq

end PermutationCentralizers

/-! ### 5. The Walled Brauer Algebra `B_N(m, n)` and its Centralizer `A(B_N(m, n))` -/

section WalledBrauerCentralizer

/-- Wall-charge of a boundary point in an `(m, n)` walled Brauer diagram: bottom points
`Sum.inl i` carry `decide (i.val < m)` and top points `Sum.inr j` carry `!decide (j.val < m)`.
A Brauer diagram is walled iff every arc pairs two points of opposite wall-charge. -/
def wallCharge (m n : ℕ) : Fin (m + n) ⊕ Fin (m + n) → Bool
  | Sum.inl i => decide (i.val < m)
  | Sum.inr j => !decide (j.val < m)

/-- Wall-charge of a bottom boundary point. -/
@[simp]
theorem wallCharge_inl (m n : ℕ) (i : Fin (m + n)) :
    wallCharge m n (Sum.inl i) = decide (i.val < m) := by
  rfl

/-- Wall-charge of a top boundary point. -/
@[simp]
theorem wallCharge_inr (m n : ℕ) (j : Fin (m + n)) :
    wallCharge m n (Sum.inr j) = !decide (j.val < m) := by
  rfl

/-- A Brauer diagram on `m + n` strands is a **walled Brauer diagram** for the `(m, n)` wall
iff every arc pairs two boundary points of opposite wall-charge: equivalently, every through
strand stays on the same side of the wall and every horizontal cap or cup crosses the wall
(Section 8.3, line 2013). -/
def IsWalledBrauerDiagram (m n : ℕ) (D : TauCeti.BrauerDiagram (m + n)) : Prop :=
  ∀ x : Fin (m + n) ⊕ Fin (m + n), wallCharge m n (D.val x) ≠ wallCharge m n x

instance (m n : ℕ) : DecidablePred (IsWalledBrauerDiagram m n) :=
  fun D ↦ inferInstanceAs
    (Decidable (∀ x : Fin (m + n) ⊕ Fin (m + n), wallCharge m n (D.val x) ≠ wallCharge m n x))

/-- Explicit arcwise characterization of `IsWalledBrauerDiagram`: through strands stay on the
same side of the wall, while bottom caps and top cups cross the wall. -/
theorem isWalledBrauerDiagram_iff_arcs {m n : ℕ} {D : TauCeti.BrauerDiagram (m + n)} :
    IsWalledBrauerDiagram m n D ↔
      (∀ i j, D.val (Sum.inl i) = Sum.inr j → (i.val < m ↔ j.val < m)) ∧
      (∀ i i', D.val (Sum.inl i) = Sum.inl i' → ¬(i.val < m ↔ i'.val < m)) ∧
      (∀ j j', D.val (Sum.inr j) = Sum.inr j' → ¬(j.val < m ↔ j'.val < m)) := by
  constructor
  · intro hD
    refine ⟨fun i j hij ↦ ?_, fun i i' hii' ↦ ?_, fun j j' hjj' ↦ ?_⟩
    · have h := hD (Sum.inl i); rw [hij] at h; simpa [wallCharge] using h.symm
    · have h := hD (Sum.inl i); rw [hii'] at h; simpa [wallCharge] using h.symm
    · have h := hD (Sum.inr j); rw [hjj'] at h; simpa [wallCharge] using h.symm
  · rintro ⟨hthrough, hcap, hcup⟩ x
    rcases x with i | j
    · rcases hx : D.val (Sum.inl i) with i' | j
      · simpa [wallCharge, iff_comm] using hcap i i' hx
      · simpa [wallCharge, iff_comm] using hthrough i j hx
    · rcases hx : D.val (Sum.inr j) with i | j'
      · have h' : D.val (Sum.inl i) = Sum.inr j := by rw [← hx, D.apply_apply]
        simpa [wallCharge] using hthrough i j h'
      · simpa [wallCharge, iff_comm] using hcup j j' hx

/-- A permutation diagram `permToBrauer σ` is walled iff `σ ∈ blockPermSubgroup m n`. -/
theorem isWalledBrauerDiagram_permToBrauer_iff {m n : ℕ} {σ : Equiv.Perm (Fin (m + n))} :
    IsWalledBrauerDiagram m n (TauCeti.permToBrauer σ) ↔ σ ∈ blockPermSubgroup m n := by
  constructor
  · intro h k
    have hk := h (Sum.inl k)
    rw [TauCeti.BrauerDiagram.permToBrauer_val_inl, wallCharge_inr, wallCharge_inl] at hk
    by_cases h1 : (σ k).val < m <;> by_cases h2 : k.val < m <;> simp_all [Nat.not_lt.mpr]
  · intro h x
    rcases x with i | j
    · rw [TauCeti.BrauerDiagram.permToBrauer_val_inl, wallCharge_inr, wallCharge_inl]
      have hi := h i
      by_cases h1 : (σ i).val < m <;> by_cases h2 : i.val < m <;> simp_all
    · rw [TauCeti.BrauerDiagram.permToBrauer_val_inr, wallCharge_inl, wallCharge_inr]
      have hj : (σ.symm j).val < m ↔ j.val < m := by simpa using (h (σ.symm j)).symm
      by_cases h1 : (σ.symm j).val < m <;> by_cases h2 : j.val < m <;> simp_all [Nat.not_lt.mpr]

/-- The identity Brauer diagram is walled. -/
theorem isWalledBrauerDiagram_one (m n : ℕ) :
    IsWalledBrauerDiagram m n (TauCeti.permToBrauer (1 : Equiv.Perm (Fin (m + n)))) :=
  isWalledBrauerDiagram_permToBrauer_iff.mpr (blockPermSubgroup m n).one_mem

/-- For distinct `a ≠ b`, the cap-cup generator `capCup a b` is walled iff `a` and `b` lie on
opposite sides of the `(m, n)` wall. -/
theorem isWalledBrauerDiagram_capCup_iff {m n : ℕ} {a b : Fin (m + n)} (hab : a ≠ b) :
    IsWalledBrauerDiagram m n (TauCeti.capCup a b) ↔ ¬(a.val < m ↔ b.val < m) := by
  constructor
  · intro h
    have ha := h (Sum.inl a)
    rw [TauCeti.capCup_val_inl_left hab] at ha
    simpa [wallCharge, iff_comm] using ha
  · intro h x
    rcases x with i | j
    · rcases eq_or_ne i a with rfl | hia
      · rw [TauCeti.capCup_val_inl_left hab]; simpa [wallCharge, iff_comm] using h
      · rcases eq_or_ne i b with rfl | hib
        · rw [TauCeti.capCup_val_inl_right hab]; simpa [wallCharge] using h
        · rw [TauCeti.capCup_val_inl_of_ne hia hib]; simp [wallCharge]
    · rcases eq_or_ne j a with rfl | hja
      · rw [TauCeti.capCup_val_inr_left hab]; simpa [wallCharge, iff_comm] using h
      · rcases eq_or_ne j b with rfl | hjb
        · rw [TauCeti.capCup_val_inr_right hab]; simpa [wallCharge] using h
        · rw [TauCeti.capCup_val_inr_of_ne hja hjb]; simp [wallCharge]

private theorem wallCharge_of_stackStart_eq_inl {m n : ℕ}
    {D₁ D₂ : TauCeti.BrauerDiagram (m + n)}
    (h₁ : IsWalledBrauerDiagram m n D₁) (h₂ : IsWalledBrauerDiagram m n D₂)
    {x y : Fin (m + n) ⊕ Fin (m + n)}
    (hstart : TauCeti.stackStart D₁ D₂ x = Sum.inl y) :
    wallCharge m n y ≠ wallCharge m n x := by
  rcases x with i | j
  · rw [TauCeti.stackStart_inl] at hstart
    rcases hD : D₂.val (Sum.inl i) with i' | a
    · rw [hD] at hstart; simp only [Sum.elim_inl, Sum.inl.injEq] at hstart
      subst hstart; simpa [hD] using h₂ (Sum.inl i)
    · rw [hD] at hstart; simp at hstart
  · rw [TauCeti.stackStart_inr] at hstart
    rcases hD : D₁.val (Sum.inr j) with a | j'
    · rw [hD] at hstart; simp at hstart
    · rw [hD] at hstart; simp only [Sum.elim_inr, Sum.inl.injEq] at hstart
      subst hstart; simpa [hD] using h₁ (Sum.inr j)

private theorem wallCharge_of_stackStart_eq_inr {m n : ℕ}
    {D₁ D₂ : TauCeti.BrauerDiagram (m + n)}
    (h₁ : IsWalledBrauerDiagram m n D₁) (h₂ : IsWalledBrauerDiagram m n D₂)
    {x s : Fin (m + n) ⊕ Fin (m + n)}
    (hstart : TauCeti.stackStart D₁ D₂ x = Sum.inr s) :
    wallCharge m n s = wallCharge m n x := by
  rcases x with i | j
  · rw [TauCeti.stackStart_inl] at hstart
    rcases hD : D₂.val (Sum.inl i) with i' | a
    · rw [hD] at hstart; simp at hstart
    · rw [hD] at hstart; simp only [Sum.elim_inr, Sum.inr.injEq] at hstart
      subst hstart
      have h := h₂ (Sum.inl i); rw [hD] at h
      simp only [wallCharge_inl, wallCharge_inr] at h ⊢
      by_cases ha : a.val < m <;> by_cases hi : i.val < m <;> simp_all [Nat.not_lt.mpr]
  · rw [TauCeti.stackStart_inr] at hstart
    rcases hD : D₁.val (Sum.inr j) with a | j'
    · rw [hD] at hstart; simp only [Sum.elim_inl, Sum.inr.injEq] at hstart
      subst hstart
      have h := h₁ (Sum.inr j); rw [hD] at h
      simp only [wallCharge_inl, wallCharge_inr] at h ⊢
      by_cases ha : a.val < m <;> by_cases hj : j.val < m <;> simp_all [Nat.not_lt.mpr]
    · rw [hD] at hstart; simp at hstart

private theorem wallCharge_of_stackStep_eq_inr {m n : ℕ}
    {D₁ D₂ : TauCeti.BrauerDiagram (m + n)}
    (h₁ : IsWalledBrauerDiagram m n D₁) (h₂ : IsWalledBrauerDiagram m n D₂)
    {u v : Fin (m + n) ⊕ Fin (m + n)}
    (hstep : TauCeti.stackStep D₁ D₂ u = Sum.inr v) :
    wallCharge m n v = wallCharge m n u := by
  rcases u with a | a
  · rw [TauCeti.stackStep_inl] at hstep
    rcases hD : D₁.val (Sum.inl a) with a' | j
    · rw [hD] at hstep; simp only [Sum.elim_inl, Sum.inr.injEq] at hstep
      subst hstep
      have h := h₁ (Sum.inl a); rw [hD] at h
      simp only [wallCharge_inl, wallCharge_inr] at h ⊢
      by_cases ha' : a'.val < m <;> by_cases ha : a.val < m <;> simp_all
    · rw [hD] at hstep; simp at hstep
  · rw [TauCeti.stackStep_inr] at hstep
    rcases hD : D₂.val (Sum.inr a) with i | a'
    · rw [hD] at hstep; simp at hstep
    · rw [hD] at hstep; simp only [Sum.elim_inr, Sum.inr.injEq] at hstep
      subst hstep
      have h := h₂ (Sum.inr a); rw [hD] at h
      simp only [wallCharge_inl, wallCharge_inr] at h ⊢
      by_cases ha' : a'.val < m <;> by_cases ha : a.val < m <;> simp_all

private theorem wallCharge_of_stackStep_eq_inl {m n : ℕ}
    {D₁ D₂ : TauCeti.BrauerDiagram (m + n)}
    (h₁ : IsWalledBrauerDiagram m n D₁) (h₂ : IsWalledBrauerDiagram m n D₂)
    {t y : Fin (m + n) ⊕ Fin (m + n)}
    (hstep : TauCeti.stackStep D₁ D₂ t = Sum.inl y) :
    wallCharge m n y ≠ wallCharge m n t := by
  rcases t with a | a
  · rw [TauCeti.stackStep_inl] at hstep
    rcases hD : D₁.val (Sum.inl a) with a' | j
    · rw [hD] at hstep; simp at hstep
    · rw [hD] at hstep; simp only [Sum.elim_inr, Sum.inl.injEq] at hstep
      subst hstep; simpa [hD] using h₁ (Sum.inl a)
  · rw [TauCeti.stackStep_inr] at hstep
    rcases hD : D₂.val (Sum.inr a) with i | a'
    · rw [hD] at hstep; simp only [Sum.elim_inl, Sum.inl.injEq] at hstep
      subst hstep; simpa [hD] using h₂ (Sum.inr a)
    · rw [hD] at hstep; simp at hstep

private theorem wallCharge_of_reflTransGen_stackStep {m n : ℕ}
    {D₁ D₂ : TauCeti.BrauerDiagram (m + n)}
    (h₁ : IsWalledBrauerDiagram m n D₁) (h₂ : IsWalledBrauerDiagram m n D₂)
    {s t : Fin (m + n) ⊕ Fin (m + n)}
    (hpath : Relation.ReflTransGen (fun u v ↦ TauCeti.stackStep D₁ D₂ u = Sum.inr v) s t) :
    wallCharge m n t = wallCharge m n s := by
  induction hpath with
  | refl => rfl
  | tail _ hstep ih => exact (wallCharge_of_stackStep_eq_inr h₁ h₂ hstep).trans ih

/-- Walled Brauer diagrams are closed under vertical stacking `TauCeti.composeDiagram`:
middle-boundary crossings preserve `wallCharge`, so every path exits with opposite charge. -/
theorem isWalledBrauerDiagram_composeDiagram {m n : ℕ}
    {D₁ D₂ : TauCeti.BrauerDiagram (m + n)}
    (h₁ : IsWalledBrauerDiagram m n D₁) (h₂ : IsWalledBrauerDiagram m n D₂) :
    IsWalledBrauerDiagram m n (TauCeti.composeDiagram D₁ D₂) := by
  intro x
  rcases (TauCeti.composeDiagram_val_eq_iff D₁ D₂).mp rfl with hstart | ⟨s, t, hstart, hpath, hstep⟩
  · exact wallCharge_of_stackStart_eq_inl h₁ h₂ hstart
  · rw [← wallCharge_of_stackStart_eq_inr h₁ h₂ hstart,
      ← wallCharge_of_reflTransGen_stackStep h₁ h₂ hpath]
    exact wallCharge_of_stackStep_eq_inl h₁ h₂ hstep

private theorem ne_zero_or_of_add_ne_zero {M : Type*} [AddZeroClass M] {a b : M}
    (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · right; rwa [ha, zero_add] at h
  · exact Or.inl ha

private theorem mulCoeff_support_walled {K : Type*} [CommSemiring K] {δ : K} {m n : ℕ}
    {f g : TauCeti.BrauerDiagram (m + n) →₀ K}
    (hf : ∀ D, f D ≠ 0 → IsWalledBrauerDiagram m n D)
    (hg : ∀ D, g D ≠ 0 → IsWalledBrauerDiagram m n D) :
    ∀ D, TauCeti.BrauerAlgebra.mulCoeff δ f g D ≠ 0 → IsWalledBrauerDiagram m n D := by
  induction f using Finsupp.induction with
  | zero => intro D hD; simp at hD
  | single_add D₁ a f' hD₁ ha ih =>
    have hD₁w : IsWalledBrauerDiagram m n D₁ := by
      apply hf D₁
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hD₁, add_zero]
      exact ha
    have hf' : ∀ D, f' D ≠ 0 → IsWalledBrauerDiagram m n D := by
      intro D hD
      apply hf D
      have hne : D ≠ D₁ := fun h ↦ hD₁ (h ▸ Finsupp.mem_support_iff.mpr hD)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
      exact hD
    have hsingle : ∀ D, TauCeti.BrauerAlgebra.mulCoeff δ (Finsupp.single D₁ a) g D ≠ 0 →
        IsWalledBrauerDiagram m n D := by
      clear ih
      induction g using Finsupp.induction with
      | zero => intro D hD; simp at hD
      | single_add D₂ b g' hD₂ hb ihg =>
        have hD₂w : IsWalledBrauerDiagram m n D₂ := by
          apply hg D₂
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hD₂,
            add_zero]
          exact hb
        have hg' : ∀ D, g' D ≠ 0 → IsWalledBrauerDiagram m n D := by
          intro D hD
          apply hg D
          have hne : D ≠ D₂ := fun h ↦ hD₂ (h ▸ Finsupp.mem_support_iff.mpr hD)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
          exact hD
        intro D hD
        rw [map_add, Finsupp.add_apply] at hD
        rcases ne_zero_or_of_add_ne_zero hD with h1 | h2
        · rw [TauCeti.BrauerAlgebra.mulCoeff_single_single] at h1
          by_contra hnw
          have hne : D ≠ TauCeti.composeDiagram D₁ D₂ := fun h ↦
            hnw (h ▸ isWalledBrauerDiagram_composeDiagram hD₁w hD₂w)
          exact h1 (Finsupp.single_eq_of_ne hne)
        · exact ihg hg' D h2
    intro D hD
    rw [map_add, LinearMap.add_apply, Finsupp.add_apply] at hD
    rcases ne_zero_or_of_add_ne_zero hD with h1 | h2
    · exact hsingle D h1
    · exact ih hf' D h2

/-- The **walled Brauer algebra** `B_δ(m, n)` as a `K`-subalgebra of `TauCeti.BrauerAlgebra K δ
(m + n)`, spanned by all `(m, n)` walled Brauer diagrams (Section 8.3, lines 2013, 2026). -/
noncomputable def walledBrauerAlg (K : Type*) [CommSemiring K] (δ : K) (m n : ℕ) :
    Subalgebra K (TauCeti.BrauerAlgebra K δ (m + n)) where
  carrier := { x | ∀ D, x.coeff D ≠ 0 → IsWalledBrauerDiagram m n D }
  mul_mem' {x y} hx hy := mulCoeff_support_walled hx hy
  one_mem' D hD := by
    rw [TauCeti.BrauerAlgebra.coeff_one] at hD
    by_contra hnw
    have hne : D ≠ TauCeti.permToBrauer (1 : Equiv.Perm (Fin (m + n))) :=
      fun h ↦ hnw (h ▸ isWalledBrauerDiagram_one m n)
    exact hD (Finsupp.single_eq_of_ne hne)
  add_mem' {x y} hx hy D hD := by
    rw [TauCeti.BrauerAlgebra.coeff_add, Finsupp.add_apply] at hD
    rcases ne_zero_or_of_add_ne_zero hD with h1 | h2
    · exact hx D h1
    · exact hy D h2
  zero_mem' D hD := by simp at hD
  algebraMap_mem' c D hD := by
    rw [Algebra.algebraMap_eq_smul_one, TauCeti.BrauerAlgebra.coeff_smul,
      TauCeti.BrauerAlgebra.coeff_one, Finsupp.smul_single, smul_eq_mul, mul_one] at hD
    by_contra hnw
    have hne : D ≠ TauCeti.permToBrauer (1 : Equiv.Perm (Fin (m + n))) :=
      fun h ↦ hnw (h ▸ isWalledBrauerDiagram_one m n)
    exact hD (Finsupp.single_eq_of_ne hne)

/-- Membership criterion for `walledBrauerAlg K δ m n`. -/
@[simp]
theorem mem_walledBrauerAlg_iff {K : Type*} [CommSemiring K] {δ : K} {m n : ℕ}
    {x : TauCeti.BrauerAlgebra K δ (m + n)} :
    x ∈ walledBrauerAlg K δ m n ↔ ∀ D, x.coeff D ≠ 0 → IsWalledBrauerDiagram m n D := by
  rfl

/-- Any walled Brauer diagram basis element belongs to `walledBrauerAlg K δ m n`. -/
theorem of_mem_walledBrauerAlg {K : Type*} [CommSemiring K] {δ : K} {m n : ℕ}
    {D : TauCeti.BrauerDiagram (m + n)} (hD : IsWalledBrauerDiagram m n D) :
    (TauCeti.BrauerAlgebra.of D : TauCeti.BrauerAlgebra K δ (m + n)) ∈
      walledBrauerAlg K δ m n := by
  rw [mem_walledBrauerAlg_iff]
  intro D' hD'
  rw [TauCeti.BrauerAlgebra.coeff_of] at hD'
  by_contra hnw
  have hne : D' ≠ D := fun h ↦ hnw (h ▸ hD)
  exact hD' (Finsupp.single_eq_of_ne hne)

/-- Over a nontrivial ring, a diagram basis element `of D` lies in `walledBrauerAlg K δ m n` iff
`D` is a walled Brauer diagram. -/
theorem of_mem_walledBrauerAlg_iff {K : Type*} [CommSemiring K] [Nontrivial K] {δ : K} {m n : ℕ}
    {D : TauCeti.BrauerDiagram (m + n)} :
    (TauCeti.BrauerAlgebra.of D : TauCeti.BrauerAlgebra K δ (m + n)) ∈
      walledBrauerAlg K δ m n ↔ IsWalledBrauerDiagram m n D := by
  refine ⟨fun h ↦ (mem_walledBrauerAlg_iff.mp h) D ?_, of_mem_walledBrauerAlg⟩
  simp

/-- Every block permutation `σ ∈ S_m × S_n` lies in `walledBrauerAlg K δ m n`. -/
theorem ofPerm_blockPermSubgroup_mem_walledBrauerAlg (K : Type*) [CommSemiring K] (δ : K)
    (m n : ℕ) {σ : Equiv.Perm (Fin (m + n))} (hσ : σ ∈ blockPermSubgroup m n) :
    (TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ) : TauCeti.BrauerAlgebra K δ (m + n)) ∈
      walledBrauerAlg K δ m n :=
  of_mem_walledBrauerAlg (isWalledBrauerDiagram_permToBrauer_iff.mpr hσ)

/-- The group algebra `K[S_m × S_n]` embeds into `walledBrauerAlg K δ m n` via
`TauCeti.BrauerAlgebra.ofPerm` (Section 8.3, line 2013). -/
theorem ofPerm_mem_walledBrauerAlg_of_support (K : Type*) [CommSemiring K] (δ : K) (m n : ℕ)
    {x : MonoidAlgebra K (Equiv.Perm (Fin (m + n)))}
    (hx : ∀ σ, x.coeff σ ≠ 0 → σ ∈ blockPermSubgroup m n) :
    TauCeti.BrauerAlgebra.ofPerm K δ (m + n) x ∈ walledBrauerAlg K δ m n := by
  rw [mem_walledBrauerAlg_iff]
  intro D hD
  rw [TauCeti.BrauerAlgebra.coeff_ofPerm] at hD
  have hmem : D ∈ (Finsupp.mapDomain TauCeti.permToBrauer x.coeff).support :=
    Finsupp.mem_support_iff.mpr hD
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  exact isWalledBrauerDiagram_permToBrauer_iff.mpr (hx σ (Finsupp.mem_support_iff.mp hσ))

/-- The **walled Brauer centralizer algebra** `A(B_δ(m, n))`: the subalgebra of the walled Brauer
algebra `B_δ(m, n)` commuting with `K[S_m × S_n]` (Section 8.3, lines 2013, 2019--2020). -/
noncomputable def walledBrauerCentralizerAlg (K : Type*) [CommSemiring K]
    (δ : K) (m n : ℕ) : Subalgebra K (walledBrauerAlg K δ m n) :=
  Subalgebra.centralizer K
    (Set.range fun σ : blockPermSubgroup m n ↦
      (⟨TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ.1),
        ofPerm_blockPermSubgroup_mem_walledBrauerAlg K δ m n σ.2⟩ :
        walledBrauerAlg K δ m n))

/-- Characterization of `walledBrauerCentralizerAlg K δ m n`: `x ∈ B_δ(m, n)` lies in
`A(B_δ(m, n))` iff it commutes with `of (permToBrauer σ)` for every `σ ∈ S_m × S_n`. -/
theorem mem_walledBrauerCentralizerAlg_iff {K : Type*} [CommSemiring K] {δ : K} {m n : ℕ}
    {x : walledBrauerAlg K δ m n} :
    x ∈ walledBrauerCentralizerAlg K δ m n ↔
      ∀ σ ∈ blockPermSubgroup m n,
        (TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ) :
          TauCeti.BrauerAlgebra K δ (m + n)) * x.1 =
          x.1 * TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ) := by
  rw [walledBrauerCentralizerAlg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro hx σ hσ
    exact congrArg Subtype.val (hx _ ⟨⟨σ, hσ⟩, rfl⟩)
  · rintro hx _ ⟨⟨σ, hσ⟩, rfl⟩
    exact Subtype.ext (hx σ hσ)

private theorem of_permToBrauer_mul_of_capCup_eq {K : Type*} [CommSemiring K] {δ : K} {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
    (TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ) *
        TauCeti.BrauerAlgebra.of (TauCeti.capCup a b) : TauCeti.BrauerAlgebra K δ k) =
      TauCeti.BrauerAlgebra.of (TauCeti.capCup (σ a) (σ b)) *
        TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ) := by
  have h := congrArg
    (· * (TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer σ) : TauCeti.BrauerAlgebra K δ k))
    (TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_capCup_mul_of_permToBrauer_inv
      (R := K) (δ := δ) a b σ)
  rw [mul_assoc, TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer, inv_mul_cancel,
    ← TauCeti.BrauerAlgebra.one_def, mul_one] at h
  exact h

/-- Witness in `B_N(2, 1)`: the wall-crossing contraction `e_{0, 2}` lies in
`walledBrauerAlg ℚ N 2 1`. -/
theorem capCup02_mem_walledBrauerAlg_2_1 (N : ℚ) :
    (TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 3) 2) :
      TauCeti.BrauerAlgebra ℚ N (2 + 1)) ∈ walledBrauerAlg ℚ N 2 1 :=
  of_mem_walledBrauerAlg <|
    (isWalledBrauerDiagram_capCup_iff (m := 2) (n := 1) (by decide)).mpr (by decide)

/-- Witness in `B_N(2, 1)`: the wall-crossing contraction `e_{1, 2}` lies in
`walledBrauerAlg ℚ N 2 1`. -/
theorem capCup12_mem_walledBrauerAlg_2_1 (N : ℚ) :
    (TauCeti.BrauerAlgebra.of (TauCeti.capCup (1 : Fin 3) 2) :
      TauCeti.BrauerAlgebra ℚ N (2 + 1)) ∈ walledBrauerAlg ℚ N 2 1 :=
  of_mem_walledBrauerAlg <|
    (isWalledBrauerDiagram_capCup_iff (m := 2) (n := 1) (by decide)).mpr (by decide)

/-- Sharpness witness for `B_N(2, 1)`: the same-side contraction `e_{0, 1}` does not lie in
`walledBrauerAlg ℚ N 2 1`. -/
theorem capCup01_not_mem_walledBrauerAlg_2_1 (N : ℚ) :
    (TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 3) 1) :
      TauCeti.BrauerAlgebra ℚ N (2 + 1)) ∉ walledBrauerAlg ℚ N 2 1 := by
  rw [of_mem_walledBrauerAlg_iff, isWalledBrauerDiagram_capCup_iff (m := 2) (n := 1) (by decide)]
  decide

/-- Non-permutation orbit-sum witness in `A(B_N(2, 1))`:
`e_{0, 2} + e_{1, 2} ∈ walledBrauerCentralizerAlg ℚ N 2 1` (Section 8.3, line 2013). -/
theorem capCup02_add_capCup12_mem_walledBrauerCentralizerAlg_2_1 (N : ℚ) :
    (⟨TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 3) 2) +
        TauCeti.BrauerAlgebra.of (TauCeti.capCup (1 : Fin 3) 2),
      (walledBrauerAlg ℚ N 2 1).add_mem
        (capCup02_mem_walledBrauerAlg_2_1 N) (capCup12_mem_walledBrauerAlg_2_1 N)⟩ :
      walledBrauerAlg ℚ N 2 1) ∈ walledBrauerCentralizerAlg ℚ N 2 1 := by
  rw [mem_walledBrauerCentralizerAlg_iff]
  intro σ hσ
  rcases eq_one_or_swap01_of_mem_blockPermSubgroup_2_1 hσ with rfl | rfl
  · simp [← TauCeti.BrauerAlgebra.one_def]
  · rw [mul_add, add_mul, of_permToBrauer_mul_of_capCup_eq, of_permToBrauer_mul_of_capCup_eq]
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    rw [h0, h1, h2]
    exact add_comm _ _

/-- Sharpness witness in `A(B_N(2, 1))`: the single contraction `e_{0, 2}` does not lie in
`walledBrauerCentralizerAlg ℚ N 2 1`. -/
theorem capCup02_not_mem_walledBrauerCentralizerAlg_2_1 (N : ℚ) :
    (⟨TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 3) 2),
      capCup02_mem_walledBrauerAlg_2_1 N⟩ :
      walledBrauerAlg ℚ N 2 1) ∉ walledBrauerCentralizerAlg ℚ N 2 1 := by
  rw [mem_walledBrauerCentralizerAlg_iff]
  intro h
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ blockPermSubgroup 2 1 := by
    rw [mem_blockPermSubgroup]; decide
  have hcomm := h (Equiv.swap (0 : Fin 3) 1) hmem
  have hconj := congrArg
    (· * (TauCeti.BrauerAlgebra.of (TauCeti.permToBrauer (Equiv.swap (0 : Fin 3) 1)⁻¹) :
      TauCeti.BrauerAlgebra ℚ N (2 + 1))) hcomm
  dsimp only at hconj
  rw [TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_capCup_mul_of_permToBrauer_inv,
    mul_assoc, TauCeti.BrauerAlgebra.of_permToBrauer_mul_of_permToBrauer, mul_inv_cancel,
    ← TauCeti.BrauerAlgebra.one_def, mul_one] at hconj
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [h0, h2] at hconj
  have hcoeff := congrArg
    (fun y : TauCeti.BrauerAlgebra ℚ N (2 + 1) ↦ y.coeff (TauCeti.capCup (0 : Fin 3) 2)) hconj
  have hne : TauCeti.capCup (0 : Fin 3) 2 ≠ TauCeti.capCup (1 : Fin 3) 2 := by
    intro heq
    have hv := congrArg (fun D : TauCeti.BrauerDiagram 3 ↦ D.val (Sum.inl 0)) heq
    rw [TauCeti.capCup_val_inl_left (by decide),
      TauCeti.capCup_val_inl_of_ne (by decide) (by decide)] at hv
    simp at hv
  rw [TauCeti.BrauerAlgebra.coeff_of, TauCeti.BrauerAlgebra.coeff_of,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at hcoeff
  norm_num at hcoeff

private theorem eq_one_or_capCup01_of_walled_1_1 {D : TauCeti.BrauerDiagram (1 + 1)}
    (hD : IsWalledBrauerDiagram 1 1 D) :
    D = TauCeti.permToBrauer 1 ∨ D = TauCeti.capCup (0 : Fin 2) 1 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have h0 : wallCharge 1 1 (D.val (Sum.inl 0)) ≠ wallCharge 1 1 (Sum.inl 0) := hD (Sum.inl 0)
  rcases hval : D.val (Sum.inl 0) with i | j
  · rcases hfin2 i with rfl | rfl
    · exact absurd hval (D.apply_ne (Sum.inl 0))
    · right
      rw [TauCeti.eq_capCup_iff (by decide)]
      refine ⟨hval, ?_, fun k hk0 hk1 ↦ by rcases hfin2 k with rfl | rfl <;> contradiction⟩
      rcases htopv : D.val (Sum.inr 0) with a | b
      · rcases hfin2 a with rfl | rfl
        · have h1 := D.apply_eq_of_apply_eq htopv; rw [hval] at h1; simp at h1
        · have h1 := D.apply_eq_of_apply_eq htopv
          have h2 := D.apply_eq_of_apply_eq hval
          rw [h1] at h2; simp at h2
      · rcases hfin2 b with rfl | rfl
        · exact absurd htopv (D.apply_ne (Sum.inr 0))
        · rfl
  · rcases hfin2 j with rfl | rfl
    · left
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      have h10 : D.val (Sum.inr 0) = Sum.inl 0 := D.apply_eq_of_apply_eq hval
      have h11 : D.val (Sum.inl 1) = Sum.inr 1 := by
        rcases hv : D.val (Sum.inl 1) with a | b
        · rcases hfin2 a with rfl | rfl
          · have h1 := D.apply_eq_of_apply_eq hv; rw [hval] at h1; simp at h1
          · exact absurd hv (D.apply_ne (Sum.inl 1))
        · rcases hfin2 b with rfl | rfl
          · have h1 := D.apply_eq_of_apply_eq hv; rw [h10] at h1; simp at h1
          · rfl
      have h11' : D.val (Sum.inr 1) = Sum.inl 1 := D.apply_eq_of_apply_eq h11
      rcases x with a | b <;> [rcases hfin2 a with rfl | rfl; rcases hfin2 b with rfl | rfl] <;>
        simp [hval, h10, h11, h11', Equiv.Perm.one_def]
    · rw [hval] at h0; simp [wallCharge] at h0

/-- Non-semisimplicity witness in the regime `N < m + n` (Section 8.3, line 2026):
at `m = n = 1` and `N = 0 < 2`, the contraction `e = capCup 0 1 ∈ B_0(1, 1)` is a nonzero
central nilpotent element (`e ≠ 0`, `e * e = 0`, and `x * e = e * x` for all `x ∈ B_0(1, 1)`). -/
theorem walledBrauerAlg_1_1_zero_exists_central_nilpotent :
    ∃ e : walledBrauerAlg ℚ 0 1 1,
      e ≠ 0 ∧ e * e = 0 ∧ ∀ x : walledBrauerAlg ℚ 0 1 1, x * e = e * x := by
  have hemem : (TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) :
      TauCeti.BrauerAlgebra ℚ 0 (1 + 1)) ∈ walledBrauerAlg ℚ 0 1 1 :=
    of_mem_walledBrauerAlg <|
      (isWalledBrauerDiagram_capCup_iff (m := 1) (n := 1) (by decide)).mpr (by decide)
  refine ⟨⟨TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1), hemem⟩, ?_, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg
      (fun y : walledBrauerAlg ℚ 0 1 1 ↦ y.1.coeff (TauCeti.capCup (0 : Fin 2) 1)) h0
    simp at hcoeff
  · apply Subtype.ext
    change (TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) *
      TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) :
      TauCeti.BrauerAlgebra ℚ 0 (1 + 1)) = 0
    rw [TauCeti.BrauerAlgebra.of_capCup_mul_of_capCup (by decide), zero_smul]
  · intro ⟨x, hx⟩
    apply Subtype.ext
    change x * TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) =
      TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) * x
    have hcomm : ∀ (f : TauCeti.BrauerDiagram (1 + 1) →₀ ℚ),
        (∀ D, f D ≠ 0 → IsWalledBrauerDiagram 1 1 D) →
        (TauCeti.BrauerAlgebra.ofCoeff f : TauCeti.BrauerAlgebra ℚ 0 (1 + 1)) *
          TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) =
        TauCeti.BrauerAlgebra.of (TauCeti.capCup (0 : Fin 2) 1) *
          TauCeti.BrauerAlgebra.ofCoeff f := by
      intro f hf
      induction f using Finsupp.induction with
      | zero =>
        have hz : (TauCeti.BrauerAlgebra.ofCoeff 0 : TauCeti.BrauerAlgebra ℚ 0 (1 + 1)) = 0 :=
          TauCeti.BrauerAlgebra.ext (by simp)
        rw [hz, zero_mul, mul_zero]
      | single_add D a f' hD ha ih =>
        have hDw : IsWalledBrauerDiagram 1 1 D := by
          apply hf D
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hD,
            add_zero]
          exact ha
        have hf' : ∀ D', f' D' ≠ 0 → IsWalledBrauerDiagram 1 1 D' := by
          intro D' hD'
          apply hf D'
          have hne : D' ≠ D := fun h ↦ hD (h ▸ Finsupp.mem_support_iff.mpr hD')
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
          exact hD'
        have hadd : (TauCeti.BrauerAlgebra.ofCoeff (Finsupp.single D a + f') :
            TauCeti.BrauerAlgebra ℚ 0 (1 + 1)) =
            a • TauCeti.BrauerAlgebra.of D + TauCeti.BrauerAlgebra.ofCoeff f' := by
          ext; simp [Finsupp.smul_single]
        rw [hadd, add_mul, mul_add, ih hf', smul_mul_assoc, mul_smul_comm]
        congr 1; congr 1
        rcases eq_one_or_capCup01_of_walled_1_1 hDw with rfl | rfl
        · rw [← TauCeti.BrauerAlgebra.one_def, one_mul, mul_one]
        · rfl
    exact hcomm x.coeff (mem_walledBrauerAlg_iff.mp hx)

end WalledBrauerCentralizer

end Papers.arxiv_2603_05259
