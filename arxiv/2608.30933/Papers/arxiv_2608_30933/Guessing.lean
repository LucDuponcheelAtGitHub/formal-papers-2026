module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30933.Factorisation
public import Papers.arxiv_2608_30933.Problem
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real
import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

/-!
# Primal–Dual Active-Set Guessing, P-Matrix Reduction, and KKT Certificates

Formalization of compiled Section 7 (`sections/s8_pdas.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`): working-set PDAS solve, block-exchange repair
rule and fixed-point optimality, bound-constrained P-matrix reduction and Murty finite
termination, rank-deficiency and oscillation obstructions for general constraints, and
exact/`ε`-KKT optimality certificates.

## Main declarations

- **Working-set submatrix & PDAS solve**: `Papers.arxiv_2608_30933.workingCols`, `workingRhs`,
  `workingDualHessian`, `posDef_workingDualHessian_iff_injective`,
  `isUnit_workingDualHessian_iff_injective`, `rank_workingCols_eq_card_iff_injective`,
  `pdasExtend`, `mulVec_pdasExtend`, `pdasLambda`, `pdasPrimal`, `pdas_satisfies_stationary`,
  `pdas_workingCols_mulVec_eq`, `pdas_workingCols_eq`, `pdas_compSlack`, `isCompSlackGI_pdas`.
- **Repair rule & fixed-point optimality**: `pdasInitSet`, `pdasRepairStep`,
  `pdasRepairStep_empty`, `pdasInitSet_eq_empty_kkt`, `pdasInitSet_zero_eq_empty_kkt`,
  `isKKTGI_of_pdasRepairStep_eq_self`, `isOptimalGI_of_pdasRepairStep_eq_self`.
- **Bound-constrained P-matrix reduction**: `basicPrincipalSubmatrix`, `IsPMatrix`,
  `isPMatrix_of_posDef`, `basicComplementZ`, `basicComplementW`, `blockExchangeStep`,
  `murtyPivotStep`, `workingDualHessian_one_eq_basicPrincipalSubmatrix`,
  `isPMatrix_inv_of_posDef`, `injective_workingCols_one`,
  `workingDualHessian_one_posDef_for_all_sets`, `pdasLambda_one_eq_basicComplementZ`,
  `pdasPrimal_one_eq`, `blockExchangeStep_one_eq_pdasRepairStep`,
  `murty_bound_qp_finite_termination`.
- **Structural failure for general constraints**: `not_injective_workingCols_of_card_gt`,
  `workingDualHessian_not_isUnit_of_not_injective`,
  `workingDualHessian_not_posDef_of_not_injective`, `workingDualHessian_not_posDef_of_card_gt`,
  `duplicated_column_failure_witness`, `blockExchangeStep_oscillation_witness`.
- **Exact & ε-approximate KKT certificate**: `IsEpsKKTGI`, `isEpsKKTGI_zero_iff_isKKTGI`,
  `qpObjGI_sub_le_of_isEpsKKTGI`, `qpObjGI_sub_le_of_isEpsKKTGI_ineq`,
  `qpObjGI_le_add_of_isEpsKKTGI`, `qpObjGI_optimal_sub_le_of_isEpsKKTGI`,
  `isOptimalGI_of_isEpsKKTGI_zero`, `pdas_certificate_nonvacuity_witness`.

## Source correspondence

Anchored to Section 7 (`sections/s8_pdas.tex`):
- Section 7.1 (The iteration): `workingCols`..`pdas_compSlack`,
  `pdasInitSet`..`isOptimalGI_of_pdasRepairStep_eq_self`.
- Section 7.2 (Why there is no finite-termination theorem here):
  `basicPrincipalSubmatrix`, `IsPMatrix`, `workingDualHessian_one_eq_basicPrincipalSubmatrix`..
  `murty_bound_qp_finite_termination`, `not_injective_workingCols_of_card_gt`..
  `blockExchangeStep_oscillation_witness`.
- Section 7.3 (The certificate), Proposition 2.1, Remark 7.1: `IsEpsKKTGI`..
  `pdas_certificate_nonvacuity_witness`.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2608_30933

section Helpers
private lemma isSymm_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
private lemma isUnit_det_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) : IsUnit G.det :=
  (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
private lemma mulVec_inv_cancel_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (v : ι → ℝ) : G *ᵥ (G⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_det_of_posDef hG), one_mulVec]
private lemma inv_mulVec_cancel_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (v : ι → ℝ) : G⁻¹ *ᵥ (G *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_det_of_posDef hG), one_mulVec]
private lemma mulVec_dotProduct_eq_dotProduct_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
private lemma dotProduct_mulVec_eq_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : ι → ℝ) (u : κ → ℝ) : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma dotProduct_transpose_sub_eq {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (x y : Fin n → ℝ) (lam : Fin m → ℝ) : lam ⬝ᵥ (Cᵀ *ᵥ (y - x)) =
      ∑ i : Fin m, lam i * ((Cᵀ *ᵥ y) i - b i) - ∑ i : Fin m, lam i * ((Cᵀ *ᵥ x) i - b i) := by
  rw [mulVec_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
private lemma mul_sub_le_eps_mul_abs {c s eps : ℝ} (hs : |s| ≤ eps) : c * s ≤ eps * |c| := by
  rw [mul_comm eps |c|]
  exact (le_abs_self _).trans ((abs_mul c s).symm ▸ mul_le_mul_of_nonneg_left hs (abs_nonneg _))
end Helpers

/-! ### 1. Working-Set Submatrix and PDAS Solve -/

section WorkingSetPDAS
variable {n m : ℕ}

/-- Column submatrix `C_𝒜` of `C : Matrix (Fin n) (Fin m) ℝ` selected by `𝒜 : Finset (Fin m)`. -/
def workingCols (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) : Matrix (Fin n) ↥𝒜 ℝ :=
  C.submatrix id Subtype.val
lemma workingCols_def (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) :
    workingCols C 𝒜 = C.submatrix id Subtype.val := by rfl
@[simp, grind =] lemma workingCols_apply (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m))
    (r : Fin n) (j : ↥𝒜) : workingCols C 𝒜 r j = C r j.1 := by rfl
@[simp, grind =] theorem transpose_workingCols_mulVec_apply (C : Matrix (Fin n) (Fin m) ℝ)
    (𝒜 : Finset (Fin m)) (x : Fin n → ℝ) (i : ↥𝒜) :
    ((workingCols C 𝒜)ᵀ *ᵥ x) i = (Cᵀ *ᵥ x) i.1 := by rfl

/-- Right-hand side vector `b_𝒜` restricted to the candidate working set `𝒜 : Finset (Fin m)`. -/
def workingRhs (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) : ↥𝒜 → ℝ := fun i ↦ b i.1
lemma workingRhs_def (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) :
    workingRhs b 𝒜 = fun i ↦ b i.1 := by rfl
@[simp, grind =] lemma workingRhs_apply (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) (i : ↥𝒜) :
    workingRhs b 𝒜 i = b i.1 := by rfl

/-- The dual Hessian `C_𝒜ᵀ G⁻¹ C_𝒜` on a candidate active set `𝒜 : Finset (Fin m)`. -/
noncomputable def workingDualHessian (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (𝒜 : Finset (Fin m)) : Matrix ↥𝒜 ↥𝒜 ℝ := (workingCols C 𝒜)ᵀ * G⁻¹ * (workingCols C 𝒜)
lemma workingDualHessian_def (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (𝒜 : Finset (Fin m)) :
    workingDualHessian G C 𝒜 = (workingCols C 𝒜)ᵀ * G⁻¹ * (workingCols C 𝒜) := by rfl

/-- The working-set dual Hessian is symmetric whenever `G` is positive definite. -/
theorem isSymm_workingDualHessian {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) : (workingDualHessian G C 𝒜).IsSymm := by
  rw [workingDualHessian_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian).eq,
    Matrix.mul_assoc]

/-- Quadratic-form identity `v ⬝ᵥ (workingDualHessian G C 𝒜 *ᵥ v) = (C_𝒜 v) ⬝ᵥ (G⁻¹ (C_𝒜 v))`. -/
theorem dotProduct_workingDualHessian_mulVec (G : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) (v : ↥𝒜 → ℝ) :
    v ⬝ᵥ (workingDualHessian G C 𝒜 *ᵥ v) =
      (workingCols C 𝒜 *ᵥ v) ⬝ᵥ (G⁻¹ *ᵥ (workingCols C 𝒜 *ᵥ v)) := by
  rw [workingDualHessian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec_eq_transpose_mulVec, transpose_transpose]

/-- For positive definite `G`, `workingDualHessian G C 𝒜` is positive definite if and only if
`workingCols C 𝒜` has injective `mulVec` (full column rank). -/
theorem posDef_workingDualHessian_iff_injective {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) :
    (workingDualHessian G C 𝒜).PosDef ↔ Function.Injective (workingCols C 𝒜).mulVec := by
  refine ⟨fun hD v w hvw ↦ ?_, fun hA ↦ Optimization.posDef_transpose_mul_inv_mul hG hA⟩
  by_contra hne; have hdiff : workingCols C 𝒜 *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos : 0 < (v - w) ⬝ᵥ (workingDualHessian G C 𝒜 *ᵥ (v - w)) := by
    simpa using hD.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [dotProduct_workingDualHessian_mulVec, hdiff, zero_dotProduct] at hpos; exact lt_irrefl 0 hpos

private lemma injective_of_isUnit_workingDualHessian {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {𝒜 : Finset (Fin m)}
    (hU : IsUnit (workingDualHessian G C 𝒜)) : Function.Injective (workingCols C 𝒜).mulVec := by
  intro v w hvw; have hdiff : workingCols C 𝒜 *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hD0 : workingDualHessian G C 𝒜 *ᵥ (v - w) = 0 := by
    rw [workingDualHessian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hdiff,
      mulVec_zero, mulVec_zero]
  have hmul := congrArg ((workingDualHessian G C 𝒜)⁻¹ *ᵥ ·) hD0
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    one_mulVec, mulVec_zero] at hmul; exact sub_eq_zero.mp hmul

/-- For positive definite `G`, `workingDualHessian G C 𝒜` is invertible (`IsUnit`) if and only if
`workingCols C 𝒜` has injective `mulVec` (full column rank). -/
theorem isUnit_workingDualHessian_iff_injective {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) :
    IsUnit (workingDualHessian G C 𝒜) ↔ Function.Injective (workingCols C 𝒜).mulVec :=
  ⟨injective_of_isUnit_workingDualHessian,
    fun hA ↦ ((posDef_workingDualHessian_iff_injective hG C 𝒜).mpr hA).isUnit⟩

/-- Injectivity of `(workingCols C 𝒜).mulVec` is equivalent to having full column rank
`(workingCols C 𝒜).rank = 𝒜.card`. -/
theorem rank_workingCols_eq_card_iff_injective (C : Matrix (Fin n) (Fin m) ℝ)
    (𝒜 : Finset (Fin m)) :
    (workingCols C 𝒜).rank = 𝒜.card ↔ Function.Injective (workingCols C 𝒜).mulVec := by
  have hrk := (workingCols C 𝒜).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrk
  change (workingCols C 𝒜).rank + Module.finrank ℝ (LinearMap.ker (workingCols C 𝒜).mulVecLin) =
    𝒜.card at hrk
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- Zero-extension of working-set multipliers `u : ↥𝒜 → ℝ` to `Fin m → ℝ`. -/
def pdasExtend (𝒜 : Finset (Fin m)) (u : ↥𝒜 → ℝ) : Fin m → ℝ :=
  fun i ↦ if h : i ∈ 𝒜 then u ⟨i, h⟩ else 0
lemma pdasExtend_def (𝒜 : Finset (Fin m)) (u : ↥𝒜 → ℝ) :
    pdasExtend 𝒜 u = fun i ↦ if h : i ∈ 𝒜 then u ⟨i, h⟩ else 0 := by rfl
@[simp, grind =] lemma pdasExtend_apply_mem {𝒜 : Finset (Fin m)} (u : ↥𝒜 → ℝ) {i : Fin m}
    (hi : i ∈ 𝒜) : pdasExtend 𝒜 u i = u ⟨i, hi⟩ := by simp [pdasExtend_def, hi]
@[simp, grind =] lemma pdasExtend_apply_notMem {𝒜 : Finset (Fin m)} (u : ↥𝒜 → ℝ) {i : Fin m}
    (hi : i ∉ 𝒜) : pdasExtend 𝒜 u i = 0 := by simp [pdasExtend_def, hi]
theorem pdasExtend_zero (𝒜 : Finset (Fin m)) : pdasExtend 𝒜 0 = 0 := by
  ext i; by_cases hi : i ∈ 𝒜 <;> simp [hi]
theorem pdasExtend_empty (u : ↥(∅ : Finset (Fin m)) → ℝ) : pdasExtend ∅ u = 0 := by ext i; simp

/-- Action of `C` on `pdasExtend 𝒜 u` agrees with `workingCols C 𝒜 *ᵥ u`. -/
theorem mulVec_pdasExtend (C : Matrix (Fin n) (Fin m) ℝ) (𝒜 : Finset (Fin m)) (u : ↥𝒜 → ℝ) :
    C *ᵥ pdasExtend 𝒜 u = workingCols C 𝒜 *ᵥ u := by
  ext r; simp only [mulVec, dotProduct, workingCols_apply]
  rw [← Finset.sum_subset (Finset.subset_univ 𝒜) fun k _ hk ↦ by
    rw [pdasExtend_apply_notMem u hk, mul_zero]]
  exact (Finset.sum_coe_sort 𝒜 fun k ↦ C r k * pdasExtend 𝒜 u k).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ by rw [pdasExtend_apply_mem u k.2])

/-- Closed-form PDAS multiplier vector `λ` on candidate working set `𝒜`, extended by `0` off `𝒜`.
-/
noncomputable def pdasLambda (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) : Fin m → ℝ :=
  pdasExtend 𝒜 ((workingDualHessian G C 𝒜)⁻¹ *ᵥ
    (workingRhs b 𝒜 - (workingCols C 𝒜)ᵀ *ᵥ unconstrainedMinGI G a))
lemma pdasLambda_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) :
    pdasLambda G a C b 𝒜 = pdasExtend 𝒜 ((workingDualHessian G C 𝒜)⁻¹ *ᵥ
      (workingRhs b 𝒜 - (workingCols C 𝒜)ᵀ *ᵥ unconstrainedMinGI G a)) := by rfl
lemma pdasLambda_apply_mem (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) {𝒜 : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ 𝒜) : pdasLambda G a C b 𝒜 i = ((workingDualHessian G C 𝒜)⁻¹ *ᵥ
      (workingRhs b 𝒜 - (workingCols C 𝒜)ᵀ *ᵥ unconstrainedMinGI G a)) ⟨i, hi⟩ := by
  rw [pdasLambda_def, pdasExtend_apply_mem _ hi]
@[simp, grind =] lemma pdasLambda_apply_notMem (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) {𝒜 : Finset (Fin m)} {i : Fin m}
    (hi : i ∉ 𝒜) : pdasLambda G a C b 𝒜 i = 0 := by
  rw [pdasLambda_def, pdasExtend_apply_notMem _ hi]
theorem pdasLambda_empty (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    pdasLambda G a C b ∅ = 0 := by rw [pdasLambda_def, pdasExtend_empty]

/-- Closed-form PDAS primal iterate `x = x_u + G⁻¹ C_𝒜 λ_𝒜` on candidate working set `𝒜`. -/
noncomputable def pdasPrimal (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) : Fin n → ℝ :=
  unconstrainedMinGI G a + G⁻¹ *ᵥ (C *ᵥ pdasLambda G a C b 𝒜)
lemma pdasPrimal_def (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) :
    pdasPrimal G a C b 𝒜 = unconstrainedMinGI G a + G⁻¹ *ᵥ (C *ᵥ pdasLambda G a C b 𝒜) := by rfl
theorem pdasPrimal_empty (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    pdasPrimal G a C b ∅ = unconstrainedMinGI G a := by
  rw [pdasPrimal_def, pdasLambda_empty, mulVec_zero, mulVec_zero, add_zero]

/-- Whenever `G` is positive definite, `(pdasPrimal G a C b 𝒜, pdasLambda G a C b 𝒜)` satisfies
stationarity `G x - a = C λ` for every candidate working set `𝒜`. -/
theorem pdas_satisfies_stationary {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) :
    IsStationaryGI G a C (pdasPrimal G a C b 𝒜) (pdasLambda G a C b 𝒜) := by
  rw [isStationaryGI_iff, pdasPrimal_def, mulVec_add, mulVec_unconstrainedMinGI hG a,
    mulVec_inv_cancel_left hG, add_sub_cancel_left]

/-- When `G` is positive definite and `workingCols C 𝒜` has full column rank, the PDAS primal
iterate satisfies `(workingCols C 𝒜)ᵀ *ᵥ x = workingRhs b 𝒜`. -/
theorem pdas_workingCols_mulVec_eq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : Fin n → ℝ)
    {C : Matrix (Fin n) (Fin m) ℝ} (b : Fin m → ℝ) {𝒜 : Finset (Fin m)}
    (hA : Function.Injective (workingCols C 𝒜).mulVec) :
    (workingCols C 𝒜)ᵀ *ᵥ pdasPrimal G a C b 𝒜 = workingRhs b 𝒜 := by
  have hD := (posDef_workingDualHessian_iff_injective hG C 𝒜).mpr hA
  rw [pdasPrimal_def, mulVec_add, pdasLambda_def, mulVec_pdasExtend, mulVec_mulVec, mulVec_mulVec,
    ← workingDualHessian_def, mulVec_inv_cancel_left hD]; abel

/-- Componentwise working-set equality `(Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i = b i` for `i ∈ 𝒜` when
`G` is positive definite and `workingCols C 𝒜` has full column rank. -/
theorem pdas_workingCols_eq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : Fin n → ℝ)
    {C : Matrix (Fin n) (Fin m) ℝ} (b : Fin m → ℝ) {𝒜 : Finset (Fin m)}
    (hA : Function.Injective (workingCols C 𝒜).mulVec) {i : Fin m} (hi : i ∈ 𝒜) :
    (Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i = b i := by
  simpa only [transpose_workingCols_mulVec_apply, workingRhs_apply] using
    congrFun (pdas_workingCols_mulVec_eq hG a b hA) ⟨i, hi⟩

/-- Complementarity `λ_i ((Cᵀ *ᵥ x)_i - b_i) = 0` holds across every constraint `i : Fin m` for
the PDAS iterate whenever `G` is positive definite and `workingCols C 𝒜` has full column rank. -/
theorem pdas_compSlack {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : Fin n → ℝ)
    {C : Matrix (Fin n) (Fin m) ℝ} (b : Fin m → ℝ) {𝒜 : Finset (Fin m)}
    (hA : Function.Injective (workingCols C 𝒜).mulVec) (i : Fin m) :
    pdasLambda G a C b 𝒜 i * ((Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i - b i) = 0 := by
  by_cases hi : i ∈ 𝒜
  · rw [pdas_workingCols_eq hG a b hA hi, sub_self, mul_zero]
  · rw [pdasLambda_apply_notMem G a C b hi, zero_mul]

/-- Inequality complementary slackness `IsCompSlackGI` for the PDAS iterate when `G` is positive
definite and `workingCols C 𝒜` has full column rank. -/
theorem isCompSlackGI_pdas {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : Fin n → ℝ)
    (mEq : ℕ) {C : Matrix (Fin n) (Fin m) ℝ} (b : Fin m → ℝ) {𝒜 : Finset (Fin m)}
    (hA : Function.Injective (workingCols C 𝒜).mulVec) :
    IsCompSlackGI mEq C b (pdasPrimal G a C b 𝒜) (pdasLambda G a C b 𝒜) :=
  (isCompSlackGI_iff).mpr fun i _ ↦ pdas_compSlack hG a b hA i

end WorkingSetPDAS

/-! ### 2. Block-Exchange Repair Rule and Fixed-Point Optimality -/

section RepairRule
variable {n m : ℕ}

/-- Initial PDAS active-set guess: all equality constraints together with all inequality
constraints violated by the unconstrained minimizer `x_u = G⁻¹ a`. -/
noncomputable def pdasInitSet (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq ∨ (Cᵀ *ᵥ unconstrainedMinGI G a) i < b i
lemma pdasInitSet_def (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    pdasInitSet mEq G a C b = Finset.univ.filter fun i : Fin m ↦
      (i : ℕ) < mEq ∨ (Cᵀ *ᵥ unconstrainedMinGI G a) i < b i := by rfl
@[simp, grind =] lemma mem_pdasInitSet {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {i : Fin m} :
    i ∈ pdasInitSet mEq G a C b ↔ (i : ℕ) < mEq ∨ (Cᵀ *ᵥ unconstrainedMinGI G a) i < b i :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- One step of the PDAS block-exchange repair rule: retain equalities, keep active constraints
with nonnegative multiplier, and add any violated constraint. -/
noncomputable def pdasRepairStep (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq ∨
    ((i ∈ 𝒜 ∧ 0 ≤ pdasLambda G a C b 𝒜 i) ∨ (Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i < b i)
lemma pdasRepairStep_def (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (𝒜 : Finset (Fin m)) :
    pdasRepairStep mEq G a C b 𝒜 = Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq ∨
      ((i ∈ 𝒜 ∧ 0 ≤ pdasLambda G a C b 𝒜 i) ∨ (Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i < b i) := by rfl
@[simp, grind =] lemma mem_pdasRepairStep {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {𝒜 : Finset (Fin m)} {i : Fin m} :
    i ∈ pdasRepairStep mEq G a C b 𝒜 ↔ (i : ℕ) < mEq ∨
      ((i ∈ 𝒜 ∧ 0 ≤ pdasLambda G a C b 𝒜 i) ∨ (Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i < b i) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Applying the PDAS repair step to the empty set recovers `pdasInitSet`. -/
theorem pdasRepairStep_empty (mEq : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) :
    pdasRepairStep mEq G a C b ∅ = pdasInitSet mEq G a C b := by ext i; simp [pdasPrimal_empty]

/-- If the initial guess contains only the equality constraints and the unconstrained minimizer
`x_u = G⁻¹ a` satisfies all equalities, then `(x_u, 0)` is already KKT and globally optimal. -/
theorem pdasInitSet_eq_empty_kkt {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    (hinit : pdasInitSet mEq G a C b = Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq)
    (heq : ∀ i : Fin m, (i : ℕ) < mEq → (Cᵀ *ᵥ unconstrainedMinGI G a) i = b i) :
    IsKKTGI G a mEq C b (unconstrainedMinGI G a) 0 ∧
      IsOptimalGI G a mEq C b (unconstrainedMinGI G a) := by
  have hkkt : IsKKTGI G a mEq C b (unconstrainedMinGI G a) 0 := by
    rw [isKKTGI_iff, isFeasibleGI_iff, isStationaryGI_iff, isDualFeasibleGI_iff,
      isCompSlackGI_iff]
    refine ⟨⟨heq, fun i hi ↦ ?_⟩, ?_, fun i _ ↦ le_rfl, fun i _ ↦ by simp⟩
    · have hnot : i ∉ pdasInitSet mEq G a C b := by
        rw [hinit, Finset.mem_filter]; exact fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt_of_ge hi)
      rw [mem_pdasInitSet, not_or, not_lt] at hnot; exact not_lt.mp hnot.2
    · rw [mulVec_unconstrainedMinGI hG a, sub_self, mulVec_zero]
  exact ⟨hkkt, isOptimalGI_of_isKKTGI hG hkkt⟩

/-- Pure-inequality specialization (`mEq = 0`): if `pdasInitSet 0 G a C b = ∅`, then `(x_u, 0)` is
a KKT and globally optimal solution. -/
theorem pdasInitSet_zero_eq_empty_kkt {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    (hinit : pdasInitSet 0 G a C b = ∅) :
    IsKKTGI G a 0 C b (unconstrainedMinGI G a) 0 ∧
      IsOptimalGI G a 0 C b (unconstrainedMinGI G a) :=
  pdasInitSet_eq_empty_kkt hG (by simpa using hinit) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))

/-- **Fixed-point KKT optimality of PDAS repair**: if `G` is positive definite, `workingCols C 𝒜`
has full column rank, and `pdasRepairStep mEq G a C b 𝒜 = 𝒜`, then the PDAS pair
`(pdasPrimal G a C b 𝒜, pdasLambda G a C b 𝒜)` satisfies `IsKKTGI`. -/
theorem isKKTGI_of_pdasRepairStep_eq_self {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {𝒜 : Finset (Fin m)} (hA : Function.Injective (workingCols C 𝒜).mulVec)
    (hfix : pdasRepairStep mEq G a C b 𝒜 = 𝒜) :
    IsKKTGI G a mEq C b (pdasPrimal G a C b 𝒜) (pdasLambda G a C b 𝒜) := by
  have hmem : ∀ i : Fin m, i ∈ 𝒜 ↔ (i : ℕ) < mEq ∨
      ((i ∈ 𝒜 ∧ 0 ≤ pdasLambda G a C b 𝒜 i) ∨ (Cᵀ *ᵥ pdasPrimal G a C b 𝒜) i < b i) := by
    intro i; conv_lhs => rw [← hfix]
    exact mem_pdasRepairStep
  rw [isKKTGI_iff, isFeasibleGI_iff, isDualFeasibleGI_iff]
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, pdas_satisfies_stationary hG a C b 𝒜, fun i hi ↦ ?_,
    isCompSlackGI_pdas hG a mEq b hA⟩
  · exact pdas_workingCols_eq hG a b hA ((hmem i).mpr (Or.inl hi))
  · by_contra hlt; push Not at hlt
    linarith [pdas_workingCols_eq hG a b hA ((hmem i).mpr (Or.inr (Or.inr hlt)))]
  · by_cases hiA : i ∈ 𝒜
    · rcases (hmem i).mp hiA with hlt | ⟨⟨_, hlam⟩ | hlt⟩
      · exact absurd hlt (not_lt_of_ge hi)
      · exact hlam
      · exfalso; linarith [pdas_workingCols_eq hG a b hA hiA]
    · rw [pdasLambda_apply_notMem G a C b hiA]

/-- **Fixed-point global optimality of PDAS repair**: under the hypotheses of
`isKKTGI_of_pdasRepairStep_eq_self`, `pdasPrimal G a C b 𝒜` is the unique global minimizer. -/
theorem isOptimalGI_of_pdasRepairStep_eq_self {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {a : Fin n → ℝ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {𝒜 : Finset (Fin m)} (hA : Function.Injective (workingCols C 𝒜).mulVec)
    (hfix : pdasRepairStep mEq G a C b 𝒜 = 𝒜) :
    IsOptimalGI G a mEq C b (pdasPrimal G a C b 𝒜) :=
  isOptimalGI_of_isKKTGI hG (isKKTGI_of_pdasRepairStep_eq_self hG hA hfix)

end RepairRule

/-! ### 3. Bound-Constrained P-Matrix Reduction and Murty Finite Termination -/

section BoundConstrained
variable {n : ℕ}

/-- Principal submatrix `M_{𝒜, 𝒜}` indexed by `↥𝒜` for a candidate active set `𝒜 : Finset (Fin
n)`. -/
def basicPrincipalSubmatrix (M : Matrix (Fin n) (Fin n) ℝ) (𝒜 : Finset (Fin n)) :
    Matrix ↥𝒜 ↥𝒜 ℝ := M.submatrix Subtype.val Subtype.val
lemma basicPrincipalSubmatrix_def (M : Matrix (Fin n) (Fin n) ℝ) (𝒜 : Finset (Fin n)) :
    basicPrincipalSubmatrix M 𝒜 = M.submatrix Subtype.val Subtype.val := by rfl
@[simp, grind =] lemma basicPrincipalSubmatrix_apply (M : Matrix (Fin n) (Fin n) ℝ)
    (𝒜 : Finset (Fin n)) (i j : ↥𝒜) :
    basicPrincipalSubmatrix M 𝒜 i j = M i.1 j.1 := by rfl

/-- A square matrix `M : Matrix (Fin n) (Fin n) ℝ` is a P-matrix if every principal submatrix
`M_{𝒜, 𝒜}` has strictly positive determinant. -/
def IsPMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ 𝒜 : Finset (Fin n), 0 < (basicPrincipalSubmatrix M 𝒜).det
lemma isPMatrix_def (M : Matrix (Fin n) (Fin n) ℝ) :
    IsPMatrix M = ∀ 𝒜 : Finset (Fin n), 0 < (basicPrincipalSubmatrix M 𝒜).det := by rfl
@[grind =] lemma isPMatrix_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    IsPMatrix M ↔ ∀ 𝒜 : Finset (Fin n), 0 < (basicPrincipalSubmatrix M 𝒜).det := by exact Iff.rfl

private lemma det_pos_of_posDef_fin {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    0 < M.det := by
  obtain ⟨R, hRtri, hRpos, hRR⟩ := exists_choleskyUpper hM
  rw [← hRR, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isUpperTriangular hRtri]
  have hprod : 0 < ∏ i : Fin k, R i i := Finset.prod_pos fun i _ ↦ hRpos i
  exact mul_pos hprod hprod

private lemma posDef_submatrix_of_injective {k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {f : Fin k → Fin n} (hf : Function.Injective f) :
    (M.submatrix f f).PosDef := by
  have hsymm : (M.submatrix f f).IsSymm := by
    ext i j; exact (isSymm_of_posDef hM).apply (f i) (f j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v hv ↦ ?_
  let w : Fin n → ℝ := fun r ↦ ∑ i : Fin k, if f i = r then v i else 0
  have hw_ne : w ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    intro hw0
    have h0 := congrFun hw0 (f i₀)
    simp only [w, Pi.zero_apply, hf.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact hi₀ h0
  have hMw : ∀ r : Fin n, (M *ᵥ w) r = ∑ j : Fin k, M r (f j) * v j := fun r ↦ by
    simp only [mulVec, dotProduct, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_ite, mul_zero]
  have hquad : w ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ (M.submatrix f f *ᵥ v) := by
    simp only [dotProduct, w, hMw, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ite_mul, zero_mul, mulVec, dotProduct]
  rw [star_trivial, ← hquad]
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hw_ne

/-- Every symmetric positive-definite matrix is a P-matrix. -/
theorem isPMatrix_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) : IsPMatrix M := by
  intro 𝒜
  let e : Fin (Fintype.card ↥𝒜) ≃ ↥𝒜 := (Fintype.equivFin ↥𝒜).symm
  rw [← Matrix.det_submatrix_equiv_self e (basicPrincipalSubmatrix M 𝒜)]
  have hsub : (basicPrincipalSubmatrix M 𝒜).submatrix e e =
      M.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) := by rfl
  rw [hsub]
  exact det_pos_of_posDef_fin (posDef_submatrix_of_injective hM
    (Subtype.val_injective.comp e.injective))

/-- Basic complementary vector `z(𝒜)` with `z_𝒜 = (M_{𝒜, 𝒜})⁻¹ (-q_𝒜)` and `0` off `𝒜`. -/
noncomputable def basicComplementZ (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) : Fin n → ℝ :=
  pdasExtend 𝒜 ((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ fun j : ↥𝒜 ↦ -q j.1)
lemma basicComplementZ_def (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) :
    basicComplementZ M q 𝒜 =
      pdasExtend 𝒜 ((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ fun j : ↥𝒜 ↦ -q j.1) := by rfl
lemma basicComplementZ_apply_of_mem {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {𝒜 : Finset (Fin n)} {i : Fin n} (hi : i ∈ 𝒜) :
    basicComplementZ M q 𝒜 i =
      ((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ fun j : ↥𝒜 ↦ -q j.1) ⟨i, hi⟩ :=
  pdasExtend_apply_mem _ hi
lemma basicComplementZ_eq_zero_of_notMem (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    {𝒜 : Finset (Fin n)} {i : Fin n} (hi : i ∉ 𝒜) :
    basicComplementZ M q 𝒜 i = 0 :=
  pdasExtend_apply_notMem _ hi

/-- Basic complementary slack vector `w(𝒜) = M *ᵥ z(𝒜) + q`. -/
noncomputable def basicComplementW (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) : Fin n → ℝ :=
  M *ᵥ basicComplementZ M q 𝒜 + q
lemma basicComplementW_def (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) :
    basicComplementW M q 𝒜 = M *ᵥ basicComplementZ M q 𝒜 + q := by rfl
lemma basicComplementW_apply (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) (i : Fin n) :
    basicComplementW M q 𝒜 i = (M *ᵥ basicComplementZ M q 𝒜) i + q i := by rfl

private lemma basicComplementW_eq_zero_of_mem {M : Matrix (Fin n) (Fin n) ℝ} (q : Fin n → ℝ)
    {𝒜 : Finset (Fin n)} (hU : IsUnit (basicPrincipalSubmatrix M 𝒜))
    {i : Fin n} (hi : i ∈ 𝒜) : basicComplementW M q 𝒜 i = 0 := by
  have hmul : ∀ j : ↥𝒜, (M *ᵥ basicComplementZ M q 𝒜) j.1 =
      (basicPrincipalSubmatrix M 𝒜 *ᵥ
        ((basicPrincipalSubmatrix M 𝒜)⁻¹ *ᵥ fun l : ↥𝒜 ↦ -q l.1)) j := fun j ↦ by
    rw [basicComplementZ_def, mulVec_pdasExtend]
    rfl
  rw [basicComplementW_apply, hmul ⟨i, hi⟩, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), one_mulVec, neg_add_cancel]

/-- Block principal pivoting exchange step on LCP `(q, M)`: retain indices in `𝒜` with
nonnegative `z_i`, and add indices with negative `w_i`. -/
noncomputable def blockExchangeStep (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    (i ∈ 𝒜 ∧ 0 ≤ basicComplementZ M q 𝒜 i) ∨ basicComplementW M q 𝒜 i < 0
lemma blockExchangeStep_def (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) :
    blockExchangeStep M q 𝒜 = Finset.univ.filter fun i : Fin n ↦
      (i ∈ 𝒜 ∧ 0 ≤ basicComplementZ M q 𝒜 i) ∨ basicComplementW M q 𝒜 i < 0 := by rfl
@[simp, grind =] lemma mem_blockExchangeStep {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {𝒜 : Finset (Fin n)} {i : Fin n} :
    i ∈ blockExchangeStep M q 𝒜 ↔
      (i ∈ 𝒜 ∧ 0 ≤ basicComplementZ M q 𝒜 i) ∨ basicComplementW M q 𝒜 i < 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Offending indices at candidate set `𝒜` for LCP `(q, M)`: active indices with `z_i < 0` or
inactive indices with `w_i < 0`. -/
noncomputable def murtyOffending (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    (i ∈ 𝒜 ∧ basicComplementZ M q 𝒜 i < 0) ∨ (i ∉ 𝒜 ∧ basicComplementW M q 𝒜 i < 0)
lemma mem_murtyOffending {M : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {𝒜 : Finset (Fin n)} {i : Fin n} :
    i ∈ murtyOffending M q 𝒜 ↔
      (i ∈ 𝒜 ∧ basicComplementZ M q 𝒜 i < 0) ∨ (i ∉ 𝒜 ∧ basicComplementW M q 𝒜 i < 0) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Murty's least-index single principal pivot rule: flips membership of the smallest offending
index, or stays fixed when no offending index exists. -/
noncomputable def murtyPivotStep (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) : Finset (Fin n) :=
  let off := murtyOffending M q 𝒜
  if h : off.Nonempty then
    let i := off.min' h
    if i ∈ 𝒜 then 𝒜.erase i else insert i 𝒜
  else 𝒜

private lemma murtyPivotStep_eq_self_of_empty (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    {𝒜 : Finset (Fin n)} (h : murtyOffending M q 𝒜 = ∅) :
    murtyPivotStep M q 𝒜 = 𝒜 := by
  simp [murtyPivotStep, h]

private lemma murtyPivotStep_iterate_eq_of_empty (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    {𝒜 : Finset (Fin n)} (h : murtyOffending M q 𝒜 = ∅) :
    ∀ m : ℕ, (murtyPivotStep M q)^[m] 𝒜 = 𝒜
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', murtyPivotStep_iterate_eq_of_empty M q h m,
      murtyPivotStep_eq_self_of_empty M q h]

private lemma murtyPivotStep_flip_spec (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    {𝒜 : Finset (Fin n)} (h : (murtyOffending M q 𝒜).Nonempty) :
    let r := (murtyOffending M q 𝒜).min' h
    (r ∈ murtyPivotStep M q 𝒜 ↔ r ∉ 𝒜) ∧
      (∀ j : Fin n, j ≠ r → (j ∈ murtyPivotStep M q 𝒜 ↔ j ∈ 𝒜)) := by
  dsimp only [murtyPivotStep]
  rw [dite_eq_left h]
  set r := (murtyOffending M q 𝒜).min' h
  split_ifs with hr
  · exact ⟨by simp [hr], fun j hj ↦ by simp [hj]⟩
  · exact ⟨by simp [hr], fun j hj ↦ by simp [hj]⟩

private lemma murty_no_nontrivial_cycle {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (q : Fin n → ℝ) (𝒜₀ : Finset (Fin n)) {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (hcyc : (murtyPivotStep M q)^[t₁] 𝒜₀ = (murtyPivotStep M q)^[t₂] 𝒜₀) :
    murtyOffending M q ((murtyPivotStep M q)^[t₁] 𝒜₀) = ∅ := by
  by_contra hne0
  let p : ℕ := t₂ - t₁
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
  let seq : ℕ → Finset (Fin n) := fun k ↦ (murtyPivotStep M q)^[t₁ + k] 𝒜₀
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = murtyPivotStep M q (seq k) := fun k ↦ by
    simp only [seq, ← Nat.add_assoc, Function.iterate_succ_apply']
  have hseq_p : seq p = seq 0 := by
    simp only [seq, p, Nat.add_sub_of_le hlt.le, Nat.add_zero]; exact hcyc.symm
  have hall_ne : ∀ k < p, (murtyOffending M q (seq k)).Nonempty := fun k hk ↦ by
    rw [Finset.nonempty_iff_ne_empty]
    intro hk_emp
    have hfix : seq p = seq k := by
      have hsub : t₁ + p = (p - k) + (t₁ + k) := by omega
      change (murtyPivotStep M q)^[t₁ + p] 𝒜₀ = seq k
      rw [hsub, Function.iterate_add_apply]
      exact murtyPivotStep_iterate_eq_of_empty M q hk_emp (p - k)
    rw [hseq_p] at hfix
    have h0_eq : seq 0 = (murtyPivotStep M q)^[t₁] 𝒜₀ := by simp [seq]
    rw [← h0_eq, hfix] at hne0
    exact hne0 hk_emp
  let flipped : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ∃ k : Fin p, (i ∈ seq k.1 ↔ i ∉ seq (k.1 + 1))
  have hflipped_ne : flipped.Nonempty := by
    have h0 := hall_ne 0 hp_pos
    let r0 := (murtyOffending M q (seq 0)).min' h0
    refine ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hp_pos⟩, ?_⟩⟩⟩
    rw [hseq_succ 0]
    have hf := (murtyPivotStep_flip_spec M q h0).1
    exact ⟨fun h1 h2 ↦ hf.mp h2 h1, fun h1 ↦ Classical.byContradiction fun h2 ↦ h1 (hf.mpr h2)⟩
  let r : Fin n := flipped.max' hflipped_ne
  have hr_mem : r ∈ flipped := Finset.max'_mem flipped hflipped_ne
  have hr_flips : ∃ k : Fin p, (r ∈ seq k.1 ↔ r ∉ seq (k.1 + 1)) :=
    (Finset.mem_filter.mp hr_mem).2
  have hex_enter : ∃ k₁ < p, r ∉ seq k₁ ∧ r ∈ seq (k₁ + 1) := by
    by_contra hno
    have hno' : ∀ k < p, r ∉ seq k → r ∉ seq (k + 1) :=
      fun k hk hrk hrk1 ↦ hno ⟨k, hk, hrk, hrk1⟩
    have hmono : ∀ m ≤ p, r ∉ seq m → r ∉ seq p := fun m hm hnm ↦ by
      have hind : ∀ d, m + d ≤ p → r ∉ seq (m + d) := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hnm
        | succ d ih =>
          intro hmd
          exact hno' (m + d) (by omega) (ih (by omega))
      simpa [Nat.add_sub_of_le hm] using hind (p - m) (by omega)
    have hmono0 : ∀ m ≤ p, r ∈ seq m → r ∈ seq 0 := fun m hm hrm ↦ by
      by_contra h0
      have hback : ∀ d, d ≤ m → r ∉ seq d := fun d ↦ by
        induction d with
        | zero => intro _; exact h0
        | succ d ih =>
          intro hd
          exact hno' d (by omega) (ih (by omega))
      exact hback m le_rfl hrm
    obtain ⟨k₀, hk₀⟩ := hr_flips
    by_cases hrk : r ∈ seq k₀.1
    · have hrk1 : r ∉ seq (k₀.1 + 1) := hk₀.mp hrk
      have hrp : r ∉ seq p := hmono (k₀.1 + 1) k₀.isLt hrk1
      rw [hseq_p] at hrp
      exact hrp (hmono0 k₀.1 k₀.isLt.le hrk)
    · exact hrk (hk₀.mpr (hno' k₀.1 k₀.isLt hrk))
  have hex_leave : ∃ k₂ < p, r ∈ seq k₂ ∧ r ∉ seq (k₂ + 1) := by
    by_contra hno
    have hno' : ∀ k < p, r ∈ seq k → r ∈ seq (k + 1) :=
      fun k hk hrk ↦ by_contra fun hrk1 ↦ hno ⟨k, hk, hrk, hrk1⟩
    have hmono : ∀ m ≤ p, r ∈ seq m → r ∈ seq p := fun m hm hrm ↦ by
      have hind : ∀ d, m + d ≤ p → r ∈ seq (m + d) := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hrm
        | succ d ih =>
          intro hmd
          exact hno' (m + d) (by omega) (ih (by omega))
      simpa [Nat.add_sub_of_le hm] using hind (p - m) (by omega)
    have hmono0 : ∀ m ≤ p, r ∉ seq m → r ∉ seq 0 := fun m hm hrm h0 ↦ by
      have hfwd : ∀ d, d ≤ m → r ∈ seq d := fun d ↦ by
        induction d with
        | zero => intro _; exact h0
        | succ d ih =>
          intro hd
          exact hno' d (by omega) (ih (by omega))
      exact hrm (hfwd m le_rfl)
    obtain ⟨k₀, hk₀⟩ := hr_flips
    by_cases hrk : r ∈ seq k₀.1
    · exact hk₀.mp hrk (hno' k₀.1 k₀.isLt hrk)
    · have hrk1 : r ∈ seq (k₀.1 + 1) := Classical.byContradiction fun h ↦ hrk (hk₀.mpr h)
      have hrp : r ∈ seq p := hmono (k₀.1 + 1) k₀.isLt hrk1
      rw [hseq_p] at hrp
      exact hmono0 k₀.1 k₀.isLt.le hrk hrp
  obtain ⟨k₁, hk₁, hr_not1, hr_in1⟩ := hex_enter
  obtain ⟨k₂, hk₂, hr_in2, hr_not2⟩ := hex_leave
  have hne1 := hall_ne k₁ hk₁
  have hne2 := hall_ne k₂ hk₂
  have hr_eq1 : r = (murtyOffending M q (seq k₁)).min' hne1 := by
    by_contra hne
    have hiff := (murtyPivotStep_flip_spec M q hne1).2 r hne
    rw [← hseq_succ k₁] at hiff
    exact hr_not1 (hiff.mp hr_in1)
  have hr_eq2 : r = (murtyOffending M q (seq k₂)).min' hne2 := by
    by_contra hne
    have hiff := (murtyPivotStep_flip_spec M q hne2).2 r hne
    rw [← hseq_succ k₂] at hiff
    exact hr_not2 (hiff.mpr hr_in2)
  let 𝒜₁ := seq k₁
  let 𝒜₂ := seq k₂
  let z₁ := basicComplementZ M q 𝒜₁
  let w₁ := basicComplementW M q 𝒜₁
  let z₂ := basicComplementZ M q 𝒜₂
  let w₂ := basicComplementW M q 𝒜₂
  have hU : ∀ 𝒜 : Finset (Fin n), IsUnit (basicPrincipalSubmatrix M 𝒜) := fun 𝒜 ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (isPMatrix_of_posDef hM 𝒜).ne')
  have hzw1 : ∀ i : Fin n, z₁ i * w₁ i = 0 := fun i ↦ by
    by_cases hi : i ∈ 𝒜₁
    · rw [show w₁ i = 0 from basicComplementW_eq_zero_of_mem q (hU 𝒜₁) hi, mul_zero]
    · rw [show z₁ i = 0 from basicComplementZ_eq_zero_of_notMem M q hi, zero_mul]
  have hzw2 : ∀ i : Fin n, z₂ i * w₂ i = 0 := fun i ↦ by
    by_cases hi : i ∈ 𝒜₂
    · rw [show w₂ i = 0 from basicComplementW_eq_zero_of_mem q (hU 𝒜₂) hi, mul_zero]
    · rw [show z₂ i = 0 from basicComplementZ_eq_zero_of_notMem M q hi, zero_mul]
  have hr_off1 : r ∈ murtyOffending M q 𝒜₁ := by rw [hr_eq1]; exact Finset.min'_mem _ hne1
  have hr_off2 : r ∈ murtyOffending M q 𝒜₂ := by rw [hr_eq2]; exact Finset.min'_mem _ hne2
  have hz1r : z₁ r = 0 := basicComplementZ_eq_zero_of_notMem M q hr_not1
  have hw1r : w₁ r < 0 := by
    rcases mem_murtyOffending.mp hr_off1 with ⟨h, _⟩ | ⟨_, hw⟩
    · exact absurd h hr_not1
    · exact hw
  have hw2r : w₂ r = 0 := basicComplementW_eq_zero_of_mem q (hU 𝒜₂) hr_in2
  have hz2r : z₂ r < 0 := by
    rcases mem_murtyOffending.mp hr_off2 with ⟨_, hz⟩ | ⟨h, _⟩
    · exact hz
    · exact absurd hr_in2 h
  have hterm_r : (z₁ r - z₂ r) * (w₁ r - w₂ r) < 0 := by
    rw [hz1r, hw2r, zero_sub, sub_zero]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr hz2r) hw1r
  have hterm_le : ∀ i : Fin n, (z₁ i - z₂ i) * (w₁ i - w₂ i) ≤ 0 := fun i ↦ by
    rcases lt_trichotomy i r with hir | rfl | hri
    · have hi1 : i ∉ murtyOffending M q 𝒜₁ := fun hi ↦ by
        have hle := Finset.min'_le _ i hi
        rw [← hr_eq1] at hle
        exact not_le_of_gt hir hle
      have hi2 : i ∉ murtyOffending M q 𝒜₂ := fun hi ↦ by
        have hle := Finset.min'_le _ i hi
        rw [← hr_eq2] at hle
        exact not_le_of_gt hir hle
      have h1_nn : 0 ≤ z₁ i ∧ 0 ≤ w₁ i := by
        by_cases hmem : i ∈ 𝒜₁
        · exact ⟨not_lt.mp fun hlt ↦ hi1 (mem_murtyOffending.mpr (Or.inl ⟨hmem, hlt⟩)),
            by rw [show w₁ i = 0 from basicComplementW_eq_zero_of_mem q (hU 𝒜₁) hmem]⟩
        · exact ⟨by rw [show z₁ i = 0 from basicComplementZ_eq_zero_of_notMem M q hmem],
            not_lt.mp fun hlt ↦ hi1 (mem_murtyOffending.mpr (Or.inr ⟨hmem, hlt⟩))⟩
      have h2_nn : 0 ≤ z₂ i ∧ 0 ≤ w₂ i := by
        by_cases hmem : i ∈ 𝒜₂
        · exact ⟨not_lt.mp fun hlt ↦ hi2 (mem_murtyOffending.mpr (Or.inl ⟨hmem, hlt⟩)),
            by rw [show w₂ i = 0 from basicComplementW_eq_zero_of_mem q (hU 𝒜₂) hmem]⟩
        · exact ⟨by rw [show z₂ i = 0 from basicComplementZ_eq_zero_of_notMem M q hmem],
            not_lt.mp fun hlt ↦ hi2 (mem_murtyOffending.mpr (Or.inr ⟨hmem, hlt⟩))⟩
      have hexp : (z₁ i - z₂ i) * (w₁ i - w₂ i) =
          z₁ i * w₁ i + z₂ i * w₂ i - z₁ i * w₂ i - z₂ i * w₁ i := by ring
      rw [hexp, hzw1 i, hzw2 i]
      nlinarith [mul_nonneg h1_nn.1 h2_nn.2, mul_nonneg h2_nn.1 h1_nn.2]
    · exact hterm_r.le
    · have hi_not_flip : i ∉ flipped := fun hi ↦ not_le_of_gt hri (Finset.le_max' flipped i hi)
      have hconst : ∀ m ≤ p, (i ∈ seq m ↔ i ∈ seq 0) := fun m hm ↦ by
        induction m with
        | zero => exact Iff.rfl
        | succ m ih =>
          have hstep : i ∈ seq m ↔ i ∈ seq (m + 1) := by
            by_contra hdiff
            have hxor : i ∈ seq m ↔ i ∉ seq (m + 1) :=
              ⟨fun hm hm1 ↦ hdiff ⟨fun _ ↦ hm1, fun _ ↦ hm⟩,
               fun hnm1 ↦ by_contra fun hnm ↦
                 hdiff ⟨fun hm ↦ absurd hm hnm, fun hm1 ↦ absurd hm1 hnm1⟩⟩
            exact hi_not_flip (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨m, hm⟩, hxor⟩⟩)
          exact hstep.symm.trans (ih (Nat.le_of_succ_le hm))
      have hsame : i ∈ 𝒜₁ ↔ i ∈ 𝒜₂ := (hconst k₁ hk₁.le).trans (hconst k₂ hk₂.le).symm
      by_cases hmem : i ∈ 𝒜₁
      · rw [show w₁ i = 0 from basicComplementW_eq_zero_of_mem q (hU 𝒜₁) hmem,
          show w₂ i = 0 from basicComplementW_eq_zero_of_mem q (hU 𝒜₂) (hsame.mp hmem),
          sub_self, mul_zero]
      · rw [show z₁ i = 0 from basicComplementZ_eq_zero_of_notMem M q hmem,
          show z₂ i = 0 from basicComplementZ_eq_zero_of_notMem M q (fun h ↦ hmem (hsame.mpr h)),
          sub_self, zero_mul]
  have hd_ne : z₁ - z₂ ≠ 0 := fun h0 ↦ by
    have hr0 := congrFun h0 r
    simp only [Pi.sub_apply, Pi.zero_apply, hz1r, zero_sub, neg_eq_zero] at hr0
    exact hz2r.ne hr0
  have hMd : M *ᵥ (z₁ - z₂) = w₁ - w₂ := by
    rw [mulVec_sub]; ext i; simp only [Pi.sub_apply, w₁, w₂, basicComplementW_apply]; ring
  have hpos : 0 < (z₁ - z₂) ⬝ᵥ (M *ᵥ (z₁ - z₂)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hd_ne
  rw [hMd] at hpos
  have hneg : (z₁ - z₂) ⬝ᵥ (w₁ - w₂) < 0 := by
    simp only [dotProduct, Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrest : ∑ i ∈ Finset.univ.erase r, (z₁ i - z₂ i) * (w₁ i - w₂ i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hterm_le i
    linarith
  linarith

/-- For bound constraints `C = 1`, the working-set dual Hessian `I_{·𝒜}ᵀ G⁻¹ I_{·𝒜}` equals the
principal submatrix `(G⁻¹)_{𝒜, 𝒜}` (`basicPrincipalSubmatrix G⁻¹ 𝒜`). -/
theorem workingDualHessian_one_eq_basicPrincipalSubmatrix (G : Matrix (Fin n) (Fin n) ℝ)
    (𝒜 : Finset (Fin n)) : workingDualHessian G (1 : Matrix (Fin n) (Fin n) ℝ) 𝒜 =
      basicPrincipalSubmatrix G⁻¹ 𝒜 := by
  ext i j; rw [workingDualHessian_def, basicPrincipalSubmatrix_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, workingCols_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j.1 (fun k _ hkj ↦ by simp [hkj])
    (fun hj ↦ absurd (Finset.mem_univ j.1) hj)]
  simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single i.1] <;> simp_all

/-- For positive definite `G`, its inverse `G⁻¹` is a P-matrix. -/
theorem isPMatrix_inv_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    IsPMatrix G⁻¹ := isPMatrix_of_posDef hG.inv

/-- For `C = 1`, `workingCols 1 𝒜` always has injective `mulVec` for every candidate set `𝒜`. -/
theorem injective_workingCols_one (𝒜 : Finset (Fin n)) :
    Function.Injective (workingCols (1 : Matrix (Fin n) (Fin n) ℝ) 𝒜).mulVec := by
  intro u v huv; ext i; have hi := congrFun huv i.1
  have hrow : ∀ w : ↥𝒜 → ℝ,
      (workingCols (1 : Matrix (Fin n) (Fin n) ℝ) 𝒜 *ᵥ w) i.1 = w i := fun w ↦ by
    simp only [mulVec, dotProduct, workingCols_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Subtype.val_injective.ne hji.symm])
      (fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem)]; simp
  rwa [hrow u, hrow v] at hi

/-- In the bound-constrained problem (`C = 1`), the dual Hessian `workingDualHessian G 1 𝒜` is
positive definite and invertible for *every* candidate active set `𝒜 : Finset (Fin n)`. -/
theorem workingDualHessian_one_posDef_for_all_sets {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (𝒜 : Finset (Fin n)) :
    (workingDualHessian G (1 : Matrix (Fin n) (Fin n) ℝ) 𝒜).PosDef ∧
      IsUnit (workingDualHessian G (1 : Matrix (Fin n) (Fin n) ℝ) 𝒜) :=
  ⟨(posDef_workingDualHessian_iff_injective hG 1 𝒜).mpr (injective_workingCols_one 𝒜),
    (isUnit_workingDualHessian_iff_injective hG 1 𝒜).mpr (injective_workingCols_one 𝒜)⟩

/-- For `C = 1`, the PDAS multiplier `pdasLambda G a 1 b 𝒜` equals the basic complementary vector
`basicComplementZ G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜`. -/
theorem pdasLambda_one_eq_basicComplementZ (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) :
    pdasLambda G a (1 : Matrix (Fin n) (Fin n) ℝ) b 𝒜 =
      basicComplementZ G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜 := by
  ext i; by_cases hi : i ∈ 𝒜
  · rw [pdasLambda_apply_mem G a 1 b hi, basicComplementZ_apply_of_mem hi,
      workingDualHessian_one_eq_basicPrincipalSubmatrix]
    congr 2; ext j
    rw [Pi.sub_apply, workingRhs_apply, transpose_workingCols_mulVec_apply, transpose_one,
      one_mulVec, unconstrainedMinGI_def, Pi.sub_apply]; ring
  · rw [pdasLambda_apply_notMem G a 1 b hi,
      basicComplementZ_eq_zero_of_notMem G⁻¹ _ hi]

/-- For `C = 1`, `pdasPrimal G a 1 b 𝒜 = G⁻¹ *ᵥ (a + basicComplementZ G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜)`. -/
theorem pdasPrimal_one_eq (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (𝒜 : Finset (Fin n)) :
    pdasPrimal G a (1 : Matrix (Fin n) (Fin n) ℝ) b 𝒜 =
      G⁻¹ *ᵥ (a + basicComplementZ G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜) := by
  rw [pdasPrimal_def, pdasLambda_one_eq_basicComplementZ, one_mulVec, mulVec_add,
    unconstrainedMinGI_def]

/-- For the bound-constrained problem (`C = 1, mEq = 0`), LCP block exchange equals PDAS repair:
`blockExchangeStep G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜 = pdasRepairStep 0 G a 1 b 𝒜`. -/
theorem blockExchangeStep_one_eq_pdasRepairStep (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (𝒜 : Finset (Fin n)) :
    blockExchangeStep G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜 =
      pdasRepairStep 0 G a (1 : Matrix (Fin n) (Fin n) ℝ) b 𝒜 := by
  ext i; rw [mem_blockExchangeStep, mem_pdasRepairStep]
  have hw : basicComplementW G⁻¹ (G⁻¹ *ᵥ a - b) 𝒜 i =
      ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ
        pdasPrimal G a (1 : Matrix (Fin n) (Fin n) ℝ) b 𝒜) i - b i := by
    rw [basicComplementW_apply, transpose_one, one_mulVec, pdasPrimal_one_eq,
      mulVec_add]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [pdasLambda_one_eq_basicComplementZ, hw]; simp [sub_neg]

/-- **Finite termination of Murty's least-index pivot rule for bound-constrained QPs**: when `G`
is positive definite, `C = 1`, and `mEq = 0`, starting from *any* initial set `𝒜₀`, Murty's
least-index pivot rule terminates in at most `Fintype.card (Finset (Fin n))` steps at a pair
`(pdasPrimal G a 1 b 𝒜, pdasLambda G a 1 b 𝒜)` that is both `IsKKTGI` and `IsOptimalGI`. -/
theorem murty_bound_qp_finite_termination {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a b : Fin n → ℝ) (𝒜₀ : Finset (Fin n)) :
    ∃ k ≤ Fintype.card (Finset (Fin n)),
      let 𝒜 := (murtyPivotStep G⁻¹ (G⁻¹ *ᵥ a - b))^[k] 𝒜₀
      IsKKTGI G a 0 (1 : Matrix (Fin n) (Fin n) ℝ) b
          (pdasPrimal G a 1 b 𝒜) (pdasLambda G a 1 b 𝒜) ∧
        IsOptimalGI G a 0 (1 : Matrix (Fin n) (Fin n) ℝ) b (pdasPrimal G a 1 b 𝒜) := by
  let N := Fintype.card (Finset (Fin n))
  let q : Fin n → ℝ := G⁻¹ *ᵥ a - b
  let f : Fin (N + 1) → Finset (Fin n) := fun t ↦ (murtyPivotStep G⁻¹ q)^[t.1] 𝒜₀
  have hcard : Fintype.card (Finset (Fin n)) < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hex : ∃ k ≤ N, murtyOffending G⁻¹ q ((murtyPivotStep G⁻¹ q)^[k] 𝒜₀) = ∅ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨t₁.1, Nat.le_of_lt_succ t₁.isLt, murty_no_nontrivial_cycle hG.inv q 𝒜₀ hlt heq⟩
    · exact ⟨t₂.1, Nat.le_of_lt_succ t₂.isLt, murty_no_nontrivial_cycle hG.inv q 𝒜₀ hlt heq.symm⟩
  obtain ⟨k, hk, hemp⟩ := hex
  refine ⟨k, hk, ?_⟩
  dsimp only
  let 𝒜 := (murtyPivotStep G⁻¹ q)^[k] 𝒜₀
  have hU : IsUnit (basicPrincipalSubmatrix G⁻¹ 𝒜) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (isPMatrix_inv_of_posDef hG 𝒜).ne')
  have hnot_off : ∀ i : Fin n, i ∉ murtyOffending G⁻¹ q 𝒜 := by simp [𝒜, hemp]
  have hkkt : IsKKTGI G a 0 (1 : Matrix (Fin n) (Fin n) ℝ) b
      (pdasPrimal G a 1 b 𝒜) (pdasLambda G a 1 b 𝒜) := by
    rw [isKKTGI_iff, isFeasibleGI_iff, isDualFeasibleGI_iff]
    refine ⟨⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ ?_⟩,
      pdas_satisfies_stationary hG a 1 b 𝒜, fun i _ ↦ ?_,
      isCompSlackGI_pdas hG a 0 b (injective_workingCols_one 𝒜)⟩
    · have hw : basicComplementW G⁻¹ q 𝒜 i =
          ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ pdasPrimal G a 1 b 𝒜) i - b i := by
        rw [basicComplementW_apply, transpose_one, one_mulVec, pdasPrimal_one_eq, mulVec_add]
        simp only [q, Pi.add_apply, Pi.sub_apply]; ring
      have hw_nn : 0 ≤ basicComplementW G⁻¹ q 𝒜 i := by
        by_cases hiA : i ∈ 𝒜
        · rw [basicComplementW_eq_zero_of_mem q hU hiA]
        · exact not_lt.mp fun hlt ↦ hnot_off i (mem_murtyOffending.mpr (Or.inr ⟨hiA, hlt⟩))
      linarith
    · rw [pdasLambda_one_eq_basicComplementZ]
      by_cases hiA : i ∈ 𝒜
      · exact not_lt.mp fun hlt ↦ hnot_off i (mem_murtyOffending.mpr (Or.inl ⟨hiA, hlt⟩))
      · rw [basicComplementZ_eq_zero_of_notMem G⁻¹ q hiA]
  exact ⟨hkkt, isOptimalGI_of_isKKTGI hG hkkt⟩

end BoundConstrained

/-! ### 4. Structural Failure for General Constraint Matrices -/

section StructuralFailure
variable {n m : ℕ}

/-- Whenever a guessed working set has size `𝒜.card > n`, `workingCols C 𝒜` cannot have
injective `mulVec`. -/
theorem not_injective_workingCols_of_card_gt (C : Matrix (Fin n) (Fin m) ℝ)
    {𝒜 : Finset (Fin m)} (hcard : n < 𝒜.card) :
    ¬ Function.Injective (workingCols C 𝒜).mulVec := fun hinj ↦ by
  have hfin : Module.finrank ℝ (↥𝒜 → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
    (workingCols C 𝒜).mulVecLin.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hfin
  exact not_le_of_gt hcard hfin

/-- Whenever `workingCols C 𝒜` fails injectivity, `workingDualHessian G C 𝒜` fails to be a
unit (invertible), regardless of `G` or `𝒜.card ≤ n`. -/
theorem workingDualHessian_not_isUnit_of_not_injective (G : Matrix (Fin n) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin m) ℝ} {𝒜 : Finset (Fin m)}
    (hinj : ¬ Function.Injective (workingCols C 𝒜).mulVec) :
    ¬ IsUnit (workingDualHessian G C 𝒜) :=
  fun hunit ↦ hinj (injective_of_isUnit_workingDualHessian hunit)

/-- Whenever `workingCols C 𝒜` fails injectivity, `workingDualHessian G C 𝒜` cannot be positive
definite. -/
theorem workingDualHessian_not_posDef_of_not_injective (G : Matrix (Fin n) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin m) ℝ} {𝒜 : Finset (Fin m)}
    (hinj : ¬ Function.Injective (workingCols C 𝒜).mulVec) :
    ¬ (workingDualHessian G C 𝒜).PosDef :=
  fun hPD ↦ workingDualHessian_not_isUnit_of_not_injective G hinj hPD.isUnit

/-- Any candidate working set of cardinality `𝒜.card > n` produces a singular, non-positive-definite
dual Hessian `workingDualHessian G C 𝒜` for every `G` and `C`. -/
theorem workingDualHessian_not_posDef_of_card_gt (G : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) {𝒜 : Finset (Fin m)} (hcard : n < 𝒜.card) :
    ¬ (workingDualHessian G C 𝒜).PosDef ∧ ¬ IsUnit (workingDualHessian G C 𝒜) :=
  let hinj := not_injective_workingCols_of_card_gt C hcard
  ⟨workingDualHessian_not_posDef_of_not_injective G hinj,
    workingDualHessian_not_isUnit_of_not_injective G hinj⟩

/-- **Duplicated-column rank-deficiency witness (`n = m = 2`)**: for `G = 1`, `a = 0`, duplicated
columns `C = Matrix.of ![![1, 1], ![0, 0]]`, and `b = ![1, 1]`, the QP is strictly feasible, yet
`pdasInitSet 0 G a C b = Finset.univ` (`k = 2 ≤ n = 2`) immediately guesses a linearly dependent
set whose dual Hessian has determinant `0` and is neither positive definite nor invertible. -/
theorem duplicated_column_failure_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ), G.PosDef ∧ (∃ x : Fin 2 → ℝ, ∀ i : Fin 2, b i < (Cᵀ *ᵥ x) i) ∧
        let 𝒜 := pdasInitSet 0 G a C b
        𝒜 = Finset.univ ∧ 𝒜.card ≤ 2 ∧ ¬ Function.Injective (workingCols C 𝒜).mulVec ∧
          ¬ IsUnit (workingDualHessian G C 𝒜) ∧ ¬ (workingDualHessian G C 𝒜).PosDef ∧
          (workingDualHessian G C 𝒜).det = 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1; let a : Fin 2 → ℝ := 0; let b : Fin 2 → ℝ := ![1, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  have hfeas : ∃ x : Fin 2 → ℝ, ∀ i : Fin 2, b i < (Cᵀ *ᵥ x) i :=
    ⟨![2, 0], fun i ↦ by fin_cases i <;> norm_num [C, b, mulVec, dotProduct]⟩
  have hinit : pdasInitSet 0 G a C b = Finset.univ := by
    ext i; rw [mem_pdasInitSet]
    fin_cases i <;> simp [G, a, C, b, unconstrainedMinGI_def, mulVec, dotProduct]
  have hinj : ¬ Function.Injective (workingCols C (pdasInitSet 0 G a C b)).mulVec := by
    intro h
    have h0 : (0 : Fin 2) ∈ pdasInitSet 0 G a C b := by rw [hinit]; exact Finset.mem_univ 0
    have h1 : (1 : Fin 2) ∈ pdasInitSet 0 G a C b := by rw [hinit]; exact Finset.mem_univ 1
    let u : ↥(pdasInitSet 0 G a C b) → ℝ := fun _ ↦ 1
    let v : ↥(pdasInitSet 0 G a C b) → ℝ := fun i ↦ if i.1 = 0 then 2 else 0
    have huv : workingCols C (pdasInitSet 0 G a C b) *ᵥ u =
        workingCols C (pdasInitSet 0 G a C b) *ᵥ v := by
      rw [← mulVec_pdasExtend, ← mulVec_pdasExtend]; ext r
      simp only [mulVec, dotProduct, Fin.sum_univ_two]
      rw [pdasExtend_apply_mem _ h0, pdasExtend_apply_mem _ h1,
        pdasExtend_apply_mem _ h0, pdasExtend_apply_mem _ h1]
      fin_cases r <;> norm_num [C, u, v]
    have hcon := congrFun (h huv) ⟨0, h0⟩; norm_num [u, v] at hcon
  have hnu := workingDualHessian_not_isUnit_of_not_injective G hinj
  have hdet : (workingDualHessian G C (pdasInitSet 0 G a C b)).det = 0 := by
    by_contra hne
    exact hnu ((workingDualHessian G C (pdasInitSet 0 G a C b)).isUnit_iff_isUnit_det.mpr
      (Ne.isUnit hne))
  exact ⟨G, a, C, b, Matrix.PosDef.one, hfeas, hinit, by simp [hinit], hinj, hnu,
    workingDualHessian_not_posDef_of_not_injective G hinj, hdet⟩

/-- **Block-exchange oscillation counterexample** when the P-matrix condition fails: for
`M = ![![1, 2], ![2, 1]]` (`det M = -3 ≤ 0`, hence `¬ IsPMatrix M`) and `q = ![1, 1]`,
`blockExchangeStep` alternates forever between `{0}` and `{1}` without ever reaching a fixed
point. -/
theorem blockExchangeStep_oscillation_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ), ¬ IsPMatrix M ∧
        (∀ k : ℕ, (blockExchangeStep M q)^[2 * k] {0} = {0} ∧
          (blockExchangeStep M q)^[2 * k + 1] {0} = {1}) ∧
        ∀ k : ℕ, blockExchangeStep M q
          ((blockExchangeStep M q)^[k] {0}) ≠
          (blockExchangeStep M q)^[k] {0} := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
  let q : Fin 2 → ℝ := ![1, 1]
  have hnotP : ¬ IsPMatrix M := by
    intro hP
    have hpos := hP Finset.univ
    let e : Fin 2 ≃ ↥(Finset.univ : Finset (Fin 2)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_submatrix_equiv_self e (basicPrincipalSubmatrix M Finset.univ)] at hpos
    have hsub : (basicPrincipalSubmatrix M Finset.univ).submatrix e e = M := by rfl
    rw [hsub] at hpos
    norm_num [M, Matrix.det_fin_two] at hpos
  have hsub0 : basicPrincipalSubmatrix M ({0} : Finset (Fin 2)) = 1 := by
    ext i j
    have hi : i = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hi hj
    simp [basicPrincipalSubmatrix_apply, M]
  have hsub1 : basicPrincipalSubmatrix M ({1} : Finset (Fin 2)) = 1 := by
    ext i j
    have hi : i = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    have hj : j = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
    subst hi hj
    simp [basicPrincipalSubmatrix_apply, M]
  have hz0 : basicComplementZ M q {0} = ![-1, 0] := by
    ext i; fin_cases i
    · change basicComplementZ M q {0} 0 = ![-1, 0] 0
      rw [basicComplementZ_apply_of_mem (Finset.mem_singleton_self 0), hsub0, inv_one, one_mulVec]
      norm_num [q]
    · rw [basicComplementZ_eq_zero_of_notMem M q (by simp)]; norm_num
  have hz1 : basicComplementZ M q {1} = ![0, -1] := by
    ext i; fin_cases i
    · rw [basicComplementZ_eq_zero_of_notMem M q (by simp)]; norm_num
    · change basicComplementZ M q {1} 1 = ![0, -1] 1
      rw [basicComplementZ_apply_of_mem (Finset.mem_singleton_self 1), hsub1, inv_one, one_mulVec]
      norm_num [q]
  have hw0 : basicComplementW M q {0} = ![0, -1] := by
    ext i; rw [basicComplementW_apply, hz0]
    fin_cases i <;> norm_num [M, q, mulVec, dotProduct, Fin.sum_univ_two]
  have hw1 : basicComplementW M q {1} = ![-1, 0] := by
    ext i; rw [basicComplementW_apply, hz1]
    fin_cases i <;> norm_num [M, q, mulVec, dotProduct, Fin.sum_univ_two]
  have h01 : blockExchangeStep M q {0} = {1} := by
    ext i; rw [mem_blockExchangeStep, hz0, hw0]
    fin_cases i <;> norm_num
  have h10 : blockExchangeStep M q {1} = {0} := by
    ext i; rw [mem_blockExchangeStep, hz1, hw1]
    fin_cases i <;> norm_num
  have hcyc : ∀ k : ℕ, (blockExchangeStep M q)^[2 * k] {0} = {0} ∧
      (blockExchangeStep M q)^[2 * k + 1] {0} = {1} := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, by simpa using h01⟩
    | succ k ih =>
      have h2k2 : (blockExchangeStep M q)^[2 * (k + 1)] {0} = {0} := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply', ih.2, h10]
      exact ⟨h2k2, by rw [Function.iterate_succ_apply', h2k2, h01]⟩
  refine ⟨M, q, hnotP, hcyc, fun k ↦ ?_⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [(hcyc m).1, h01]; intro heq
    exact absurd (heq ▸ Finset.mem_singleton_self (1 : Fin 2)) (by simp)
  · rw [(hcyc m).2, h10]; intro heq
    exact absurd (heq ▸ Finset.mem_singleton_self (0 : Fin 2)) (by simp)

end StructuralFailure

/-! ### 5. Exact and ε-Approximate KKT Optimality Certificates -/

section Certificate
variable {n m : ℕ}

/-- Quantitative `ε`-approximate KKT residual certificate for the Goldfarb–Idnani QP:
`‖G x - a - C λ‖_∞ ≤ ε`, `|c_iᵀ x - b_i| ≤ ε` for equalities (`i < mEq`), and
`c_iᵀ x - b_i ≥ -ε`, `λ_i ≥ -ε`, `|λ_i (c_iᵀ x - b_i)| ≤ ε` for inequalities (`mEq ≤ i`). -/
def IsEpsKKTGI (eps : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) : Prop :=
  (∀ i : Fin n, |(G *ᵥ x - a - C *ᵥ lam) i| ≤ eps) ∧
    (∀ i : Fin m, (i : ℕ) < mEq → |(Cᵀ *ᵥ x - b) i| ≤ eps) ∧
    (∀ i : Fin m, mEq ≤ (i : ℕ) →
      -eps ≤ (Cᵀ *ᵥ x - b) i ∧ -eps ≤ lam i ∧ |lam i * ((Cᵀ *ᵥ x) i - b i)| ≤ eps)
lemma isEpsKKTGI_def (eps : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    IsEpsKKTGI eps G a mEq C b x lam = ((∀ i : Fin n, |(G *ᵥ x - a - C *ᵥ lam) i| ≤ eps) ∧
      (∀ i : Fin m, (i : ℕ) < mEq → |(Cᵀ *ᵥ x - b) i| ≤ eps) ∧ (∀ i : Fin m, mEq ≤ (i : ℕ) →
        -eps ≤ (Cᵀ *ᵥ x - b) i ∧ -eps ≤ lam i ∧ |lam i * ((Cᵀ *ᵥ x) i - b i)| ≤ eps)) := by rfl
@[grind =] lemma isEpsKKTGI_iff {eps : ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} {lam : Fin m → ℝ} :
    IsEpsKKTGI eps G a mEq C b x lam ↔ (∀ i : Fin n, |(G *ᵥ x - a - C *ᵥ lam) i| ≤ eps) ∧
      (∀ i : Fin m, (i : ℕ) < mEq → |(Cᵀ *ᵥ x - b) i| ≤ eps) ∧ (∀ i : Fin m, mEq ≤ (i : ℕ) →
        -eps ≤ (Cᵀ *ᵥ x - b) i ∧ -eps ≤ lam i ∧ |lam i * ((Cᵀ *ᵥ x) i - b i)| ≤ eps) := by
  exact Iff.rfl

/-- Exact equivalence between `IsEpsKKTGI 0` and exact `IsKKTGI`. -/
theorem isEpsKKTGI_zero_iff_isKKTGI (G : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (mEq : ℕ)
    (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (lam : Fin m → ℝ) :
    IsEpsKKTGI 0 G a mEq C b x lam ↔ IsKKTGI G a mEq C b x lam := by
  rw [isEpsKKTGI_iff, isKKTGI_iff, isFeasibleGI_iff, isStationaryGI_iff, isDualFeasibleGI_iff,
    isCompSlackGI_iff]
  constructor
  · rintro ⟨hstat, heq, hineq⟩
    refine ⟨⟨fun i hi ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (heq i hi)), fun i hi ↦ ?_⟩,
      funext fun j ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hstat j)),
      fun i hi ↦ by simpa using (hineq i hi).2.1,
      fun i hi ↦ abs_nonpos_iff.mp (hineq i hi).2.2⟩
    have h1 := (hineq i hi).1; rwa [neg_zero, Pi.sub_apply, sub_nonneg] at h1
  · rintro ⟨⟨heq, hineq⟩, hstat, hlam, hcomp⟩
    exact ⟨fun j ↦ by rw [Pi.sub_apply, hstat, sub_self, abs_zero],
      fun i hi ↦ by rw [Pi.sub_apply, heq i hi, sub_self, abs_zero],
      fun i hi ↦ ⟨by rw [neg_zero, Pi.sub_apply, sub_nonneg]; exact hineq i hi,
        by rw [neg_zero]; exact hlam i hi, by rw [hcomp i hi, abs_zero]⟩⟩

/-- **Quantitative near-optimality bound for `IsEpsKKTGI`**: for positive definite `G`, any
`ε`-KKT candidate `(x, λ)` (`0 ≤ ε`) and any feasible point `y` satisfy an explicit `O(ε)` excess
objective upper bound. -/
theorem qpObjGI_sub_le_of_isEpsKKTGI {eps : ℝ} (heps : 0 ≤ eps)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {a : Fin n → ℝ} {mEq : ℕ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {x y : Fin n → ℝ} {lam : Fin m → ℝ}
    (hkkt : IsEpsKKTGI eps G a mEq C b x lam) (hy : IsFeasibleGI mEq C b y) :
    qpObjGI G a x - qpObjGI G a y ≤
      eps * (∑ j : Fin n, |y j - x j|) + eps * (∑ i : Fin m, |(Cᵀ *ᵥ y) i - b i|) +
        eps * (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq, |lam i|) +
        (m : ℝ) * eps := by
  rw [isEpsKKTGI_iff] at hkkt; rcases hkkt with ⟨hstat, heq, hineq⟩
  have hdiff := qpObjGI_sub_eq (isSymm_of_posDef hG) a x y
  have hquad : 0 ≤ (y - x) ⬝ᵥ (G *ᵥ (y - x)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (y - x)
  have hlin : (G *ᵥ x - a) ⬝ᵥ (y - x) = (G *ᵥ x - a - C *ᵥ lam) ⬝ᵥ (y - x) +
      (∑ i : Fin m, lam i * ((Cᵀ *ᵥ y) i - b i) - ∑ i : Fin m, lam i * ((Cᵀ *ᵥ x) i - b i)) := by
    have hsp : G *ᵥ x - a = (G *ᵥ x - a - C *ᵥ lam) + C *ᵥ lam := by abel
    conv_lhs => rw [hsp, add_dotProduct, mulVec_dotProduct_eq_dotProduct_transpose,
      dotProduct_transpose_sub_eq C b x y lam]
  have h1 : -((G *ᵥ x - a - C *ᵥ lam) ⬝ᵥ (y - x)) ≤ eps * ∑ j : Fin n, |y j - x j| := by
    rw [Finset.mul_sum]
    exact (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, Pi.sub_apply]; exact mul_le_mul_of_nonneg_right (hstat j) (abs_nonneg _)))
  have h2 : -∑ i : Fin m, lam i * ((Cᵀ *ᵥ y) i - b i) ≤
      eps * ∑ i : Fin m, |(Cᵀ *ᵥ y) i - b i| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < mEq
    · rw [hy.eq_of_lt hi, sub_self, mul_zero, neg_zero, abs_zero, mul_zero]
    · have his : 0 ≤ (Cᵀ *ᵥ y) i - b i := sub_nonneg.mpr (hy.le_of_ge (Nat.le_of_not_lt hi))
      rw [abs_of_nonneg his, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le.mp (hineq i (Nat.le_of_not_lt hi)).2.1) his
  let P := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq
  let Q := Finset.univ.filter fun i : Fin m ↦ ¬ ((i : ℕ) < mEq)
  have h3 : ∑ i : Fin m, lam i * ((Cᵀ *ᵥ x) i - b i) ≤
      eps * (∑ i ∈ P, |lam i|) + (m : ℝ) * eps := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ (i : ℕ) < mEq),
      Finset.mul_sum]
    have hlt_sum : ∑ i ∈ P, lam i * ((Cᵀ *ᵥ x) i - b i) ≤ ∑ i ∈ P, eps * |lam i| :=
      Finset.sum_le_sum fun i hi ↦ mul_sub_le_eps_mul_abs (heq i (Finset.mem_filter.mp hi).2)
    have hge_sum : ∑ i ∈ Q, lam i * ((Cᵀ *ᵥ x) i - b i) ≤ (m : ℝ) * eps := by
      have hsum_le : ∑ i ∈ Q, lam i * ((Cᵀ *ᵥ x) i - b i) ≤ (Q.card : ℝ) * eps := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i hi ↦
          (le_abs_self _).trans (hineq i (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)).2.2
      exact hsum_le.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_filter_le _ _).trans (Fintype.card_fin m).le) heps)
    change ∑ i ∈ P, lam i * ((Cᵀ *ᵥ x) i - b i) + ∑ i ∈ Q, lam i * ((Cᵀ *ᵥ x) i - b i) ≤ _
    linarith
  dsimp only [P] at h3; linarith

/-- Pure-inequality (`mEq = 0`) certificate bound: when all constraints are inequalities,
`qpObjGI G a x - qpObjGI G a y ≤` `eps * ∑ |y - x| + eps * ∑ |Cᵀ y - b| + m * eps`. -/
theorem qpObjGI_sub_le_of_isEpsKKTGI_ineq {eps : ℝ} (heps : 0 ≤ eps)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {a : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {x y : Fin n → ℝ} {lam : Fin m → ℝ}
    (hkkt : IsEpsKKTGI eps G a 0 C b x lam) (hy : IsFeasibleGI 0 C b y) :
    qpObjGI G a x - qpObjGI G a y ≤ eps * (∑ j : Fin n, |y j - x j|) +
      eps * (∑ i : Fin m, |(Cᵀ *ᵥ y) i - b i|) + (m : ℝ) * eps := by
  simpa [Nat.not_lt_zero] using qpObjGI_sub_le_of_isEpsKKTGI heps hG hkkt hy

/-- Rearranged near-optimality bound `qpObjGI G a x ≤ qpObjGI G a y + ...` for any `ε`-KKT
candidate `(x, λ)` and feasible `y`. -/
theorem qpObjGI_le_add_of_isEpsKKTGI {eps : ℝ} (heps : 0 ≤ eps)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {a : Fin n → ℝ} {mEq : ℕ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {x y : Fin n → ℝ} {lam : Fin m → ℝ}
    (hkkt : IsEpsKKTGI eps G a mEq C b x lam) (hy : IsFeasibleGI mEq C b y) :
    qpObjGI G a x ≤ qpObjGI G a y +
      (eps * (∑ j : Fin n, |y j - x j|) + eps * (∑ i : Fin m, |(Cᵀ *ᵥ y) i - b i|) +
        eps * (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < mEq, |lam i|) +
        (m : ℝ) * eps) :=
  sub_le_iff_le_add'.mp (qpObjGI_sub_le_of_isEpsKKTGI heps hG hkkt hy)

/-- **Two-sided feasibility-residual objective bound**: relative to any exact KKT pair `(y, μ)`,
any `ε`-KKT point `x` cannot beat the optimal objective by more than `ε * ∑ i, |μ_i|`. -/
theorem qpObjGI_optimal_sub_le_of_isEpsKKTGI {eps : ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {a : Fin n → ℝ} {mEq : ℕ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {x y : Fin n → ℝ} {lam mu : Fin m → ℝ}
    (hx : IsEpsKKTGI eps G a mEq C b x lam) (hy : IsKKTGI G a mEq C b y mu) :
    qpObjGI G a y - qpObjGI G a x ≤ eps * ∑ i : Fin m, |mu i| := by
  rw [isEpsKKTGI_iff] at hx; rcases hx with ⟨_, heq, hineq⟩
  have hdiff := qpObjGI_sub_eq (isSymm_of_posDef hG) a y x
  have hquad : 0 ≤ (x - y) ⬝ᵥ (G *ᵥ (x - y)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (x - y)
  have hlin : (G *ᵥ y - a) ⬝ᵥ (x - y) = ∑ i : Fin m, mu i * ((Cᵀ *ᵥ x) i - b i) := by
    rw [(isStationaryGI_iff).mp hy.stationary, mulVec_dotProduct_eq_dotProduct_transpose,
      dotProduct_transpose_sub_eq C b y x mu,
      Finset.sum_eq_zero fun i _ ↦ hy.forall_compSlack i, sub_zero]
  have hbound : -(∑ i : Fin m, mu i * ((Cᵀ *ᵥ x) i - b i)) ≤ eps * ∑ i : Fin m, |mu i| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < mEq
    · rw [← neg_mul]; exact (mul_sub_le_eps_mul_abs (heq i hi)).trans_eq (by rw [abs_neg])
    · have hmu_nn : 0 ≤ mu i := (isDualFeasibleGI_iff).mp hy.dualFeasible i (Nat.le_of_not_lt hi)
      rw [abs_of_nonneg hmu_nn, ← mul_neg, mul_comm eps (mu i)]
      exact mul_le_mul_of_nonneg_left (neg_le.mp (hineq i (Nat.le_of_not_lt hi)).1) hmu_nn
  linarith

/-- Setting `ε = 0` in `IsEpsKKTGI` immediately certifies exact `IsKKTGI` and global optimality
`IsOptimalGI`. -/
theorem isOptimalGI_of_isEpsKKTGI_zero {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {a : Fin n → ℝ} {mEq : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} {lam : Fin m → ℝ} (hkkt : IsEpsKKTGI 0 G a mEq C b x lam) :
    IsKKTGI G a mEq C b x lam ∧ IsOptimalGI G a mEq C b x :=
  let h := (isEpsKKTGI_zero_iff_isKKTGI G a mEq C b x lam).mp hkkt
  ⟨h, isOptimalGI_of_isKKTGI hG h⟩

/-- **Non-vacuity witness for PDAS repair and `IsEpsKKTGI` certification**: on a coupled `2 × 2`
positive-definite QP with general constraint matrix `C`, `pdasInitSet` selects `{0}`,
`pdasRepairStep` stabilizes at `{0}` certifying `IsKKTGI` and `IsOptimalGI` at `(![0, 3], ![2, 0])`,
and the perturbed iterate `(![0, 119 / 40], ![2, 0])` fails `IsKKTGI` while passing
`IsEpsKKTGI (1 / 10)` and obeying the explicit near-optimality bound. -/
theorem pdas_certificate_nonvacuity_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (b xStar lamStar xtilde lamtilde : Fin 2 → ℝ),
      G.PosDef ∧ pdasInitSet 0 G a C b = {0} ∧ pdasRepairStep 0 G a C b {0} = {0} ∧
        xStar = pdasPrimal G a C b {0} ∧ lamStar = pdasLambda G a C b {0} ∧
        IsKKTGI G a 0 C b xStar lamStar ∧ IsOptimalGI G a 0 C b xStar ∧
        IsEpsKKTGI (1 / 10) G a 0 C b xtilde lamtilde ∧ ¬ IsKKTGI G a 0 C b xtilde lamtilde ∧
        qpObjGI G a xtilde ≤ qpObjGI G a xStar +
          ((1 / 10 : ℝ) * (∑ j : Fin 2, |xStar j - xtilde j|) +
            (1 / 10 : ℝ) * (∑ i : Fin 2, |(Cᵀ *ᵥ xStar) i - b i|) + 2 * (1 / 10 : ℝ)) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let a : Fin 2 → ℝ := ![1, 4]; let b : Fin 2 → ℝ := ![3, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 1]]
  let xStar : Fin 2 → ℝ := ![0, 3]; let lamStar : Fin 2 → ℝ := ![2, 0]
  let xtilde : Fin 2 → ℝ := ![0, 119 / 40]; let lamtilde : Fin 2 → ℝ := ![2, 0]
  have hSymm : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hG : G.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v hv ↦ by
      rw [show star v ⬝ᵥ (G *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 by
        simp [G, dotProduct, mulVec, Fin.sum_univ_two]; ring]
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      fin_cases i <;> { dsimp at hi; nlinarith [sq_pos_of_ne_zero hi] }
  have hGinv_a : unconstrainedMinGI G a = ![-2 / 3, 7 / 3] := by
    have h := congrArg (G⁻¹ *ᵥ ·) (by ext i; fin_cases i <;> norm_num [G, a, mulVec, dotProduct] :
      G *ᵥ ![-2 / 3, 7 / 3] = a)
    rw [inv_mulVec_cancel_left hG] at h; rw [unconstrainedMinGI_def]; exact h.symm
  have hinit : pdasInitSet 0 G a C b = {0} := by
    ext i; rw [mem_pdasInitSet, hGinv_a]; fin_cases i <;> norm_num [C, b, mulVec, dotProduct]
  have hA0 : Function.Injective (workingCols C {0}).mulVec := fun u v huv ↦ by
    have h0 := congrFun huv 0; rw [← mulVec_pdasExtend, ← mulVec_pdasExtend] at h0; ext i
    have hi : i = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    subst hi; simpa [mulVec, dotProduct, Fin.sum_univ_two, C] using h0
  have hD := (posDef_workingDualHessian_iff_injective hG C {0}).mpr hA0
  have hGinv_c : G⁻¹ *ᵥ (C *ᵥ lamStar) = ![2 / 3, 2 / 3] := by
    have h := congrArg (G⁻¹ *ᵥ ·)
      (by ext i; fin_cases i <;> norm_num [G, C, lamStar, mulVec, dotProduct] :
        G *ᵥ ![2 / 3, 2 / 3] = C *ᵥ lamStar); rw [inv_mulVec_cancel_left hG] at h; exact h.symm
  have hlam0 : lamStar = pdasLambda G a C b {0} := by
    have hcol : workingCols C {0} *ᵥ (fun _ : ↥({0} : Finset (Fin 2)) ↦ (2 : ℝ)) =
        C *ᵥ lamStar := by ext r; fin_cases r <;> simp [C, lamStar, mulVec, dotProduct]
    have hD_rhs : workingDualHessian G C {0} *ᵥ (fun _ : ↥({0} : Finset (Fin 2)) ↦ (2 : ℝ)) =
        workingRhs b {0} - (workingCols C {0})ᵀ *ᵥ unconstrainedMinGI G a := by
      ext j; have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ :=
        Subtype.ext (Finset.mem_singleton.mp j.2)
      subst hj; rw [workingDualHessian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        hcol, hGinv_c, hGinv_a]
      norm_num [C, b, workingRhs_apply, transpose_workingCols_mulVec_apply, mulVec, dotProduct]
    have hsol := congrArg ((workingDualHessian G C {0})⁻¹ *ᵥ ·) hD_rhs
    rw [inv_mulVec_cancel_left hD] at hsol; ext i; by_cases hi : i = 0
    · subst hi; rw [pdasLambda_apply_mem G a C b (Finset.mem_singleton_self 0),
        ← congrFun hsol ⟨0, Finset.mem_singleton_self 0⟩]; norm_num [lamStar]
    · rw [pdasLambda_apply_notMem G a C b (by simp [hi])]; fin_cases i <;> simp_all [lamStar]
  have hx0 : xStar = pdasPrimal G a C b {0} := by
    rw [pdasPrimal_def, ← hlam0, hGinv_c, hGinv_a]; ext i; fin_cases i <;> norm_num [xStar]
  have hfix : pdasRepairStep 0 G a C b {0} = {0} := by
    ext i; rw [mem_pdasRepairStep, ← hx0, ← hlam0]
    fin_cases i <;> norm_num [C, b, xStar, lamStar, mulVec, dotProduct]
  have hkkt := hx0 ▸ hlam0 ▸ isKKTGI_of_pdasRepairStep_eq_self hG hA0 hfix
  have hopt := isOptimalGI_of_isKKTGI hG hkkt
  have hCx : Cᵀ *ᵥ xtilde = ![119 / 40, 119 / 40] := by
    ext i; fin_cases i <;> norm_num [C, xtilde, mulVec, dotProduct]
  have heps : IsEpsKKTGI (1 / 10) G a 0 C b xtilde lamtilde := by
    have hGx : G *ᵥ xtilde = ![119 / 40, 119 / 20] := by
      ext i; fin_cases i <;> norm_num [G, xtilde, mulVec, dotProduct]
    have hCl : C *ᵥ lamtilde = ![2, 2] := by
      ext i; fin_cases i <;> norm_num [C, lamtilde, mulVec, dotProduct]
    rw [isEpsKKTGI_iff]
    refine ⟨fun i ↦ ?_, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [Pi.sub_apply, Pi.sub_apply, hGx, hCl]; fin_cases i <;> norm_num [a]
    · rw [Pi.sub_apply, hCx]; fin_cases i <;> norm_num [b]
    · fin_cases i <;> norm_num [lamtilde]
    · rw [hCx]; fin_cases i <;> norm_num [b, lamtilde]
  have hnot : ¬ IsKKTGI G a 0 C b xtilde lamtilde := fun h ↦ by
    have h0 := h.feasible.le_of_ge (i := 0) (Nat.zero_le 0); rw [hCx] at h0; norm_num [b] at h0
  have hbd := qpObjGI_sub_le_of_isEpsKKTGI_ineq (by norm_num) hG heps hopt.feasible
  exact ⟨G, a, C, b, xStar, lamStar, xtilde, lamtilde, hG, hinit, hfix, hx0, hlam0, hkkt, hopt,
    heps, hnot, by simpa only [Nat.cast_ofNat] using sub_le_iff_le_add'.mp hbd⟩

end Certificate

end Papers.arxiv_2608_30933
