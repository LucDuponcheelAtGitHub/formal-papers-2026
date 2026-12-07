/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Storror Carter, "Parameterising
   Gaussian Graphical Models", arXiv:2609.00288 (v1), https://arxiv.org/abs/2609.00288v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_00288.LogLikelihood

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Estimation of Marginal Variances and Penalised-Likelihood Shrinkage Effects

This module formalizes Section 6 of Jack Storror Carter,
*Parameterising Gaussian Graphical Models* (`arXiv:2609.00288v1`):

1. **Section 6.1 (Marginal estimation `\hat{\sigma}_i^2 = S_{ii}`)**: the profile
   log-likelihoods `marginalPartCorrLogLik` and `marginalInvCorrLogLik` at `\sigma^2 = S.diag`,
   their evaluations `varPartCorrLogLik_diag_eq` and `varInvCorrLogLik_diag_eq`, and the
   identification with `precLogLik K (cov2cor S)`.
2. **Section 6.2 (Joint estimation)**: the first-order conditions
   `SigmaFOC`, the inverse-standard-deviation reparameterisation
   `jointInvStdObj`, partial derivatives and strict concavity via the Schur--Oppenheim Hadamard
   product `S \odot K`, existence and uniqueness `existsUnique_sigmaFOC` and global optimality of
   `jointEstSigma` / `jointEstSigmaSq`, constant trace identity `trace_eq_card_of_sigmaFOC`,
   characterizations of `\sigma_i^2 = S_{ii}`, general shrinkage bound
   `jointEstSigmaSq_le_diag_of_nonpos`, and the exact `2×2` closed-form solution
   `jointEstSigmaSq_finTwo`.
3. **Section 6.3 (Shrinkage effects on `\sigma^2`)**: exact marginal variance characterization
   `(Θ⁻¹)_{ii} = S_{ii} + d` under general differentiable diagonal penalties
   (`prec_diag_inv_eq_add_deriv_of_isMax`), GLASSO specialization `S_{ii} + λ`
   (`prec_diag_inv_eq_add_of_isMax_glasso`), off-diagonal invariance `(Θ⁻¹)_{ii} = S_{ii}`
   (`prec_diag_inv_eq_of_isMax_offDiag`), and conditional variance MLE preservation under
   `(\sigma^2, \Delta)` penalisation (`jointEstSigmaSq_of_isMax_partCorrPen`).

## Main declarations

- `marginalPartCorrLogLik`, `marginalInvCorrLogLik`, `varInvCorrLogLik_diag_eq`,
  `varPartCorrLogLik_diag_eq`, `marginalInvCorrLogLik_eq_precLogLik`
- `SigmaFOC`, `jointInvStdObj`, `strictConcaveOn_jointInvStdObj`,
  `posDef_hadamard_of_posSemidef_diag_pos`, `existsUnique_sigmaFOC`, `jointEstSigma`,
  `jointEstSigmaSq`, `varInvCorrLogLik_le_jointEstSigmaSq`,
  `varInvCorrLogLik_eq_jointEstSigmaSq_iff`, `trace_eq_card_of_sigmaFOC`,
  `varInvCorrLogLik_jointEstSigmaSq`, `varPartCorrLogLik_jointEstSigmaSq`
- `sigmaFOC_sqrt_diag_iff`, `sigmaFOC_sqrt_diag_affine_iff`,
  `jointEstSigmaSq_le_diag_of_nonpos`, `jointEstSigmaSq_finTwo`,
  `jointEstSigmaSq_finTwo_le_diag_iff`
- `prec_diag_inv_eq_add_deriv_of_isMax`, `prec_diag_inv_eq_add_of_isMax_glasso`,
  `prec_diag_inv_eq_of_isMax_offDiag`, `jointEstSigmaSq_of_isMax_invCorrPen`,
  `jointEstSigmaSq_of_isMax_partCorrPen`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00288v1`):
- Section 6 and Section 6.1 (`lines 197–211`)
- Section 6.2 (`lines 212–229`)
- Section 6.3 (`lines 230–239`)

## Formalization Notes

See `SingularAndErrata.lean` for counterexamples and exact repairs regarding the remark on
`main.tex:218` (`\sigma_i^2 = S_{ii}` solutions to Eq. (4)).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00288

open Matrix
open scoped Matrix

/-! ### 1. Section 6.1: Marginal Estimation (`σ² = diag(S)`) -/

section MarginalEstimation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Log-likelihood for `Δ` when marginal variances are fixed at `\sigma^2 = \mathrm{diag}(S)`:
`\sum_i \log \psi_i + \log \det \Delta - \tr(C \psi^{1/2} \Delta \psi^{1/2})` with
`C = cov2cor S`. -/
def marginalPartCorrLogLik (Δ S : Matrix ι ι ℝ) : ℝ :=
  (∑ i, Real.log (vif Δ i)) + Real.log Δ.det - (cov2cor S * invCorrOfPartCorr Δ).trace

/-- Unapplied definition of `marginalPartCorrLogLik`. -/
theorem marginalPartCorrLogLik_def (Δ S : Matrix ι ι ℝ) :
    marginalPartCorrLogLik Δ S =
      (∑ i, Real.log (vif Δ i)) + Real.log Δ.det - (cov2cor S * invCorrOfPartCorr Δ).trace :=
  (rfl)

/-- Log-likelihood for `K` when marginal variances are fixed at `\sigma^2 = \mathrm{diag}(S)`:
`\log \det K - \tr(C K)` with `C = cov2cor S`. -/
def marginalInvCorrLogLik (K S : Matrix ι ι ℝ) : ℝ :=
  Real.log K.det - (cov2cor S * K).trace

/-- Unapplied definition of `marginalInvCorrLogLik`. -/
theorem marginalInvCorrLogLik_def (K S : Matrix ι ι ℝ) :
    marginalInvCorrLogLik K S = Real.log K.det - (cov2cor S * K).trace :=
  (rfl)

private lemma trace_mul_diagonal_conj {d : ι → ℝ} (S K : Matrix ι ι ℝ) :
    (S * (diagonal d * K * diagonal d)).trace = ((diagonal d * S * diagonal d) * K).trace := by
  calc
    (S * (diagonal d * K * diagonal d)).trace
      = ((S * diagonal d * K) * diagonal d).trace := by simp only [Matrix.mul_assoc]
    _ = (diagonal d * (S * diagonal d * K)).trace := Matrix.trace_mul_comm _ _
    _ = ((diagonal d * S * diagonal d) * K).trace := by simp only [Matrix.mul_assoc]

private lemma diagonal_inv_sqrt_diag_mul_self {S : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < S i i) :
    diagonal (fun i ↦ (Real.sqrt (S.diag i))⁻¹) * S *
        diagonal (fun i ↦ (Real.sqrt (S.diag i))⁻¹) =
      cov2cor S := by
  ext i j
  simp only [cov2cor_apply, diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [Real.sqrt_mul (hdiag i).le, div_eq_mul_inv, mul_inv]
  ring

private lemma log_det_invCorrOfPartCorr {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef) :
    Real.log (invCorrOfPartCorr Δ).det = (∑ i, Real.log (vif Δ i)) + Real.log Δ.det := by
  have hvif : ∀ i, 0 < vif Δ i := fun i ↦ by rw [vif_def]; exact hΔ.inv.diag_pos
  have hdet :
      (invCorrOfPartCorr Δ).det = (∏ i, vif Δ i) * Δ.det := by
    rw [invCorrOfPartCorr_def, det_mul, det_mul, det_diagonal, mul_assoc, mul_comm Δ.det,
      ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hvif i).le
  have hprod_ne : (∏ i : ι, vif Δ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hvif i).ne'
  rw [hdet, Real.log_mul hprod_ne hΔ.det_pos.ne', Real.log_prod fun i _ ↦ (hvif i).ne']

/-- Evaluating `varInvCorrLogLik` at `\sigma^2 = \mathrm{diag}(S)` separates into
`-\sum_i \log S_{ii} + marginalInvCorrLogLik K S`. -/
theorem varInvCorrLogLik_diag_eq {S : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < S i i)
    (K : Matrix ι ι ℝ) :
    varInvCorrLogLik S.diag K S = -(∑ i, Real.log (S i i)) + marginalInvCorrLogLik K S := by
  rw [varInvCorrLogLik_def, marginalInvCorrLogLik_def,
    trace_mul_diagonal_conj S K, diagonal_inv_sqrt_diag_mul_self hdiag]
  simp only [diag_apply]
  ring

/-- Evaluating `varPartCorrLogLik` at `\sigma^2 = \mathrm{diag}(S)` separates into
`-\sum_i \log S_{ii} + marginalPartCorrLogLik \Delta S`. -/
theorem varPartCorrLogLik_diag_eq {S Δ : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < S i i)
    (hΔ : Δ.PosDef) :
    varPartCorrLogLik S.diag Δ S = -(∑ i, Real.log (S i i)) + marginalPartCorrLogLik Δ S := by
  rw [← varInvCorrLogLik_eq_varPartCorrLogLik S.diag hΔ S, varInvCorrLogLik_diag_eq hdiag,
    marginalInvCorrLogLik_def, marginalPartCorrLogLik_def, log_det_invCorrOfPartCorr hΔ]

/-- `marginalInvCorrLogLik K S` equals the precision log-likelihood evaluated at `cov2cor S`,
and specializes at `K = invCorrOfPartCorr \Delta` to `marginalPartCorrLogLik \Delta S`. -/
theorem marginalInvCorrLogLik_eq_precLogLik (K S : Matrix ι ι ℝ) :
    marginalInvCorrLogLik K S = precLogLik K (cov2cor S) := by
  rw [marginalInvCorrLogLik_def, precLogLik_def]

/-- At `K = invCorrOfPartCorr \Delta`, `marginalInvCorrLogLik K S` equals
`marginalPartCorrLogLik \Delta S` whenever `\Delta` is positive definite. -/
theorem marginalInvCorrLogLik_invCorrOfPartCorr {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosDef)
    (S : Matrix ι ι ℝ) :
    marginalInvCorrLogLik (invCorrOfPartCorr Δ) S = marginalPartCorrLogLik Δ S := by
  rw [marginalInvCorrLogLik_def, marginalPartCorrLogLik_def, log_det_invCorrOfPartCorr hΔ]

end MarginalEstimation

/-! ### 2. Section 6.2: Joint Estimation -/

section JointEstimation

section JointDefs

variable {ι : Type*} [Fintype ι]

/-- First-order conditions for the marginal standard deviations `\sigma`:
`\sigma_i > 0` and `\sigma_i = \sum_j S_{ij} K_{ij} / \sigma_j` for all `i`. -/
def SigmaFOC (S K : Matrix ι ι ℝ) (σ : ι → ℝ) : Prop :=
  (∀ i, 0 < σ i) ∧ ∀ i, σ i = ∑ j, S i j * K i j / σ j

/-- Unfolding characterization of `SigmaFOC`. -/
@[simp, grind =]
theorem sigmaFOC_iff (S K : Matrix ι ι ℝ) (σ : ι → ℝ) :
    SigmaFOC S K σ ↔ (∀ i, 0 < σ i) ∧ ∀ i, σ i = ∑ j, S i j * K i j / σ j :=
  Iff.rfl

/-- Inverse-standard-deviation objective in `u_i = 1 / \sigma_i > 0`:
`2 \sum_i \log u_i - \sum_{i,j} S_{ij} K_{ij} u_i u_j`. -/
def jointInvStdObj (S K : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  2 * (∑ i, Real.log (u i)) - ∑ i, ∑ j, (S i j * K i j) * (u i * u j)

/-- Unapplied definition of `jointInvStdObj`. -/
theorem jointInvStdObj_def (S K : Matrix ι ι ℝ) (u : ι → ℝ) :
    jointInvStdObj S K u =
      2 * (∑ i, Real.log (u i)) - ∑ i, ∑ j, (S i j * K i j) * (u i * u j) :=
  (rfl)

private lemma quad_sum_eq_dotProduct_hadamard (S K : Matrix ι ι ℝ) (u : ι → ℝ) :
    (∑ i, ∑ j, (S i j * K i j) * (u i * u j)) = u ⬝ᵥ (S ⊙ K) *ᵥ u := by
  simp only [dotProduct, mulVec, hadamard_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quad_symm_comm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  have hT : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
  rw [dotProduct_mulVec, ← vecMul_transpose M x, hT, dotProduct_comm]

/-- A positive vector `\sigma` satisfies `SigmaFOC S K \sigma` iff every coordinate partial
derivative of `jointInvStdObj S K` vanishes at `u_i = \sigma_i^{-1}`. -/
theorem sigmaFOC_iff_forall_deriv_eq_zero (S K : Matrix ι ι ℝ) {σ : ι → ℝ}
    (hσ : ∀ i, 0 < σ i) :
    SigmaFOC S K σ ↔ ∀ i, 2 * (((σ i)⁻¹)⁻¹ - ∑ j, (S i j * K i j) * (σ j)⁻¹) = 0 := by
  rw [sigmaFOC_iff, and_iff_right hσ]
  refine forall_congr' fun i ↦ ?_
  simp only [inv_inv, div_eq_mul_inv]
  constructor
  · intro h; rw [h, sub_self, mul_zero]
  · intro h; linarith

/-- Strict concavity of `jointInvStdObj S K` on the positive orthant `{u | ∀ i, 0 < u i}`
whenever `(S ⊙ K).PosDef`. -/
theorem strictConcaveOn_jointInvStdObj {S K : Matrix ι ι ℝ} (hSK : (S ⊙ K).PosDef) :
    StrictConcaveOn ℝ {u : ι → ℝ | ∀ i, 0 < u i} (jointInvStdObj S K) := by
  have hconv : Convex ℝ {u : ι → ℝ | ∀ i, 0 < u i} := fun x hx y hy a b ha hb hab i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simp [hb1, hy i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨hconv, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hlog_le : a * (2 * ∑ i, Real.log (x i)) + b * (2 * ∑ i, Real.log (y i)) ≤
      2 * ∑ i, Real.log ((a • x + b • y) i) := by
    calc
      a * (2 * ∑ i, Real.log (x i)) + b * (2 * ∑ i, Real.log (y i))
        = 2 * ∑ i, (a * Real.log (x i) + b * Real.log (y i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * ∑ i, Real.log (a * x i + b * y i) := by
          gcongr with i
          exact (strictConcaveOn_log_Ioi.concaveOn).2 (hx i) (hy i) ha.le hb.le hab
      _ = 2 * ∑ i, Real.log ((a • x + b • y) i) := rfl
  have hsym := quad_symm_comm hSK.isHermitian x y
  have hcombo :
      (a • x + b • y) ⬝ᵥ (S ⊙ K) *ᵥ (a • x + b • y) =
        a ^ 2 * (x ⬝ᵥ (S ⊙ K) *ᵥ x) + 2 * a * b * (x ⬝ᵥ (S ⊙ K) *ᵥ y) +
          b ^ 2 * (y ⬝ᵥ (S ⊙ K) *ᵥ y) := by
    simp only [add_dotProduct, mulVec_add, dotProduct_add, smul_dotProduct, mulVec_smul,
      dotProduct_smul, smul_eq_mul, hsym]
    ring
  have hdiff :
      (x - y) ⬝ᵥ (S ⊙ K) *ᵥ (x - y) =
        x ⬝ᵥ (S ⊙ K) *ᵥ x - 2 * (x ⬝ᵥ (S ⊙ K) *ᵥ y) + y ⬝ᵥ (S ⊙ K) *ᵥ y := by
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub, hsym]
    ring
  have hquad_pos : 0 < (a * b) * ((x - y) ⬝ᵥ (S ⊙ K) *ᵥ (x - y)) :=
    mul_pos (mul_pos ha hb) (hSK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne))
  have hquad_id :
      a * (x ⬝ᵥ (S ⊙ K) *ᵥ x) + b * (y ⬝ᵥ (S ⊙ K) *ᵥ y) -
          ((a • x + b • y) ⬝ᵥ (S ⊙ K) *ᵥ (a • x + b • y)) =
        a * b * ((x - y) ⬝ᵥ (S ⊙ K) *ᵥ (x - y)) := by
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    rw [hcombo, hdiff]
    linear_combination (x ⬝ᵥ (S ⊙ K) *ᵥ x) * ha' + (y ⬝ᵥ (S ⊙ K) *ᵥ y) * hb'
  simp only [jointInvStdObj_def, quad_sum_eq_dotProduct_hadamard, smul_eq_mul]
  linarith

end JointDefs

/-- **Schur--Oppenheim / Horn--Johnson Theorem 7.5.3**: if `S` is positive semidefinite with
strictly positive diagonal and `K` is positive definite, then the Hadamard product `S ⊙ K` is
positive definite. -/
theorem posDef_hadamard_of_posSemidef_diag_pos {ι : Type*} [Finite ι] {S K : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) : (S ⊙ K).PosDef := by
  have hcomm : K ⊙ S = S ⊙ K := by ext i j; simp [hadamard_apply, mul_comm]
  rw [← hcomm]
  exact hK.hadamard_posSemidef hS fun i ↦ by simpa using hdiag i

section JointCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reparameterising `varInvCorrLogLik` by `\sigma_i^2 = u_i^{-2}` (`u_i > 0`) turns the
objective into `jointInvStdObj S K u + \log \det K`. -/
theorem varInvCorrLogLik_inv_sq_eq {S K : Matrix ι ι ℝ} (hK : K.IsHermitian) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) :
    varInvCorrLogLik (fun i ↦ (u i)⁻¹ ^ 2) K S = jointInvStdObj S K u + Real.log K.det := by
  have hlog : -(∑ i, Real.log ((u i)⁻¹ ^ 2)) = 2 * ∑ i, Real.log (u i) := by
    simp only [Real.log_pow, Real.log_inv, Nat.cast_ofNat, mul_neg, Finset.sum_neg_distrib,
      neg_neg, ← Finset.mul_sum]
  have hdiag : (fun i ↦ (Real.sqrt ((u i)⁻¹ ^ 2))⁻¹) = u := by
    ext i
    rw [Real.sqrt_sq (inv_pos.mpr (hu i)).le, inv_inv]
  have htr :
      (S * (diagonal u * K * diagonal u)).trace = ∑ i, ∑ j, (S i j * K i j) * (u i * u j) := by
    simp only [trace, diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hKji : K j i = K i j := by simpa [star_trivial] using (hK.apply j i).symm
    rw [hKji]
    ring
  rw [varInvCorrLogLik_def, hdiag, hlog, htr, jointInvStdObj_def]
  ring

/-- Coordinate partial derivative of `jointInvStdObj S K` at `u_i > 0` when `S` and `K` are
Hermitian. -/
theorem hasDerivAt_jointInvStdObj_update {S K : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hK : K.IsHermitian) {u : ι → ℝ} (i : ι) (hi : 0 < u i) :
    HasDerivAt (fun t ↦ jointInvStdObj S K (Function.update u i t))
      (2 * ((u i)⁻¹ - ∑ j, (S i j * K i j) * u j)) (u i) := by
  have hM : ∀ a b, S a b * K a b = S b a * K b a := fun a b ↦ by
    have hSa : S a b = S b a := by simpa [star_trivial] using (hS.apply a b).symm
    have hKa : K a b = K b a := by simpa [star_trivial] using (hK.apply a b).symm
    rw [hSa, hKa]
  have hlog_k : ∀ k : ι, HasDerivAt (fun t ↦ Real.log (Function.update u i t k))
      (if k = i then (u i)⁻¹ else 0) (u i) := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using Real.hasDerivAt_log hi.ne'
    · simpa [hk] using hasDerivAt_const (u i) (Real.log (u k))
  have hupd_k : ∀ k : ι, HasDerivAt (fun t ↦ Function.update u i t k)
      (if k = i then 1 else 0) (u i) := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using hasDerivAt_id' (u k)
    · simpa [hk] using hasDerivAt_const (u i) (u k)
  have hlog : HasDerivAt (fun t ↦ 2 * ∑ k, Real.log (Function.update u i t k))
      (2 * (u i)⁻¹) (u i) := by
    simpa using (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hlog_k k).const_mul 2
  have hquad_ab : ∀ a b : ι,
      HasDerivAt (fun t ↦ (S a b * K a b) * (Function.update u i t a * Function.update u i t b))
        ((S a b * K a b) * ((if a = i then 1 else 0) * u b + u a * (if b = i then 1 else 0)))
        (u i) := fun a b ↦ by
    simpa [Function.update_eq_self] using ((hupd_k a).mul (hupd_k b)).const_mul (S a b * K a b)
  have hquad : HasDerivAt (fun t ↦ ∑ a, ∑ b, (S a b * K a b) *
        (Function.update u i t a * Function.update u i t b))
      (2 * ∑ j, (S i j * K i j) * u j) (u i) := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ hquad_ab a b
    refine hs.congr_deriv ?_
    have hsum1 : (∑ a, ∑ b, (S a b * K a b) * ((if a = i then 1 else 0) * u b)) =
        ∑ j, (S i j * K i j) * u j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (by simp)]
      simp
    have hsum2 : (∑ a, ∑ b, (S a b * K a b) * (u a * (if b = i then 1 else 0))) =
        ∑ j, (S i j * K i j) * u j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (by simp)]
      simp [hM j i, mul_assoc]
    simp only [mul_add, Finset.sum_add_distrib, hsum1, hsum2, two_mul]
  have hfun : (fun t ↦ jointInvStdObj S K (Function.update u i t)) = fun t ↦
      2 * ∑ k, Real.log (Function.update u i t k) -
        ∑ a, ∑ b, (S a b * K a b) * (Function.update u i t a * Function.update u i t b) := by
    ext t; exact jointInvStdObj_def S K (Function.update u i t)
  rw [hfun]
  simpa [mul_sub] using hlog.fun_sub hquad

end JointCalculus

section JointExistence

variable {ι : Type*} [Fintype ι]

private lemma jointInvStdObj_le_of_sigmaFOC {S K : Matrix ι ι ℝ} (hSK : (S ⊙ K).PosDef)
    {σ : ι → ℝ} (hσ : SigmaFOC S K σ) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    jointInvStdObj S K v - jointInvStdObj S K (fun i ↦ (σ i)⁻¹) ≤
      -((v - fun i ↦ (σ i)⁻¹) ⬝ᵥ (S ⊙ K) *ᵥ (v - fun i ↦ (σ i)⁻¹)) := by
  let u : ι → ℝ := fun i ↦ (σ i)⁻¹
  have hu : ∀ i, 0 < u i := fun i ↦ inv_pos.mpr (hσ.1 i)
  have hfoc_u : ∀ i, (u i)⁻¹ = ((S ⊙ K) *ᵥ u) i := fun i ↦ by
    simp only [u, inv_inv, mulVec, dotProduct, hadamard_apply]
    simpa only [div_eq_mul_inv] using hσ.2 i
  have hlog_bd : 2 * ∑ i, Real.log (v i) - 2 * ∑ i, Real.log (u i) ≤
      2 * ((v - u) ⬝ᵥ (S ⊙ K) *ᵥ u) := by
    have h1 : ∑ i, Real.log (v i) - ∑ i, Real.log (u i) ≤ ∑ i, (v i / u i - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Real.log_div (hv i).ne' (hu i).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hv i) (hu i))
    have h2 : ∑ i, (v i / u i - 1) = (v - u) ⬝ᵥ (S ⊙ K) *ᵥ u := by
      simp only [dotProduct, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hfoc_u i]
      have hui : u i ≠ 0 := (hu i).ne'
      field_simp [hui]
    linarith
  have hsym := quad_symm_comm hSK.isHermitian u v
  have hquad_eq : v ⬝ᵥ (S ⊙ K) *ᵥ v - u ⬝ᵥ (S ⊙ K) *ᵥ u =
      2 * ((v - u) ⬝ᵥ (S ⊙ K) *ᵥ u) + (v - u) ⬝ᵥ (S ⊙ K) *ᵥ (v - u) := by
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub, hsym]
    ring
  simp only [jointInvStdObj_def, quad_sum_eq_dotProduct_hadamard]
  change 2 * ∑ i, Real.log (v i) - v ⬝ᵥ (S ⊙ K) *ᵥ v -
      (2 * ∑ i, Real.log (u i) - u ⬝ᵥ (S ⊙ K) *ᵥ u) ≤
    -((v - u) ⬝ᵥ (S ⊙ K) *ᵥ (v - u))
  linarith

private lemma exists_pos_quad_coercive [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ι → ℝ, c * (∑ i, u i ^ 2) ≤ u ⬝ᵥ M *ᵥ u := by
  let S_sph : Set (ι → ℝ) := {w : ι → ℝ | ∑ i, w i ^ 2 = 1}
  have hsub : S_sph ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) := fun w hw i _ ↦ by
    have hsq : w i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)).trans_eq hw
    exact abs_le.mp <| by
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  have hclosed : IsClosed S_sph := isClosed_eq
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
  have hcomp : IsCompact S_sph :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : S_sph.Nonempty := by
    classical
    exact ⟨Pi.single (Classical.arbitrary ι) (1 : ℝ), by simp [S_sph, Pi.single_apply]⟩
  have hq_cont : Continuous (fun w : ι → ℝ ↦ w ⬝ᵥ M *ᵥ w) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hcomp.exists_isMinOn hne hq_cont.continuousOn
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by have : ∑ i, w₀ i ^ 2 = 1 := hw₀_mem; simp [h0] at this
  refine ⟨w₀ ⬝ᵥ M *ᵥ w₀, hM.dotProduct_mulVec_pos hw₀_ne, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    have hnorm_pos : 0 < ∑ i, u i ^ 2 := lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ i₀))
    let r : ℝ := Real.sqrt (∑ i, u i ^ 2)
    let w : ι → ℝ := r⁻¹ • u
    have hw_mem : w ∈ S_sph := by
      change ∑ i, (r⁻¹ * u i) ^ 2 = 1
      have hsq : ∑ i, (r⁻¹ * u i) ^ 2 = (r ^ 2)⁻¹ * ∑ i, u i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have hscale : w ⬝ᵥ M *ᵥ w = (r ^ 2)⁻¹ * (u ⬝ᵥ M *ᵥ u) := by
      simp only [w, dotProduct, mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hmin_w : w₀ ⬝ᵥ M *ᵥ w₀ ≤ w ⬝ᵥ M *ᵥ w := Set.mem_ofPred_eq.mp (hw₀_min hw_mem)
    rw [hscale, Real.sq_sqrt hnorm_pos.le] at hmin_w
    have hmul := mul_le_mul_of_nonneg_right hmin_w hnorm_pos.le
    rwa [mul_comm ((∑ i, u i ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at hmul

private lemma two_log_sub_const_mul_sq_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    2 * Real.log t - a * t ^ 2 ≤ -1 - Real.log a := by
  have h1 := Real.log_le_sub_one_of_pos (mul_pos ha (sq_pos_of_pos ht))
  have h2 : Real.log (a * t ^ 2) = Real.log a + 2 * Real.log t := by
    rw [Real.log_mul ha.ne' (sq_pos_of_pos ht).ne', Real.log_pow, Nat.cast_ofNat]
  linarith

/-- **Existence and uniqueness of solution to `SigmaFOC`**: when `S` is positive semidefinite
with strictly positive diagonal and `K` is positive definite, there is a unique `\sigma` with
`\sigma_i > 0` satisfying `\sigma_i = \sum_j S_{ij} K_{ij} / \sigma_j`. -/
theorem existsUnique_sigmaFOC {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) :
    ∃! σ : ι → ℝ, SigmaFOC S K σ := by
  classical
  have hSK : (S ⊙ K).PosDef := posDef_hadamard_of_posSemidef_diag_pos hS hdiag hK
  have hunique : ∀ σ₁ σ₂, SigmaFOC S K σ₁ → SigmaFOC S K σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ h1 h2
    let u₁ : ι → ℝ := fun i ↦ (σ₁ i)⁻¹
    let u₂ : ι → ℝ := fun i ↦ (σ₂ i)⁻¹
    have hle1 := jointInvStdObj_le_of_sigmaFOC hSK h2 fun i ↦ inv_pos.mpr (h1.1 i)
    have hle2 := jointInvStdObj_le_of_sigmaFOC hSK h1 fun i ↦ inv_pos.mpr (h2.1 i)
    have hsym_q : (u₂ - u₁) ⬝ᵥ (S ⊙ K) *ᵥ (u₂ - u₁) = (u₁ - u₂) ⬝ᵥ (S ⊙ K) *ᵥ (u₁ - u₂) := by
      rw [show u₂ - u₁ = -(u₁ - u₂) by abel, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg]
    have hq0 : (u₁ - u₂) ⬝ᵥ (S ⊙ K) *ᵥ (u₁ - u₂) ≤ 0 := by linarith
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have hpos := hSK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      simp only [star_trivial] at hpos; linarith
    exact funext fun i ↦ inv_injective (congrFun hu_eq i)
  by_cases hempty : IsEmpty ι
  · exact ⟨fun i ↦ IsEmpty.elim hempty i, ⟨fun i ↦ IsEmpty.elim hempty i,
      fun i ↦ IsEmpty.elim hempty i⟩, fun τ _ ↦ funext fun i ↦ IsEmpty.elim hempty i⟩
  · have : Nonempty ι := not_isEmpty_iff.mp hempty
    obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_quad_coercive hSK
    let p : ℕ := Fintype.card ι
    have hp_pos : 0 < p := Fintype.card_pos
    let u₁ : ι → ℝ := fun _ ↦ 1
    let B₀ : ℝ := jointInvStdObj S K u₁
    let C₁ : ℝ := -1 - Real.log c
    let C₂ : ℝ := -1 - Real.log (c / 2)
    let R : ℝ := max 2 (Real.sqrt (2 * ((p : ℝ) * C₂ - B₀) / c) + 1)
    let ε : ℝ := min (1 / 2) (Real.exp ((B₀ - ((p : ℝ) - 1) * C₁) / 2) / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hR_gt_one : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    let Box : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc ε R)
    have hu₁_mem : u₁ ∈ Box := fun _ _ ↦ ⟨hε_lt_one.le, hR_gt_one.le⟩
    have hobj_cont : ContinuousOn (jointInvStdObj S K) Box := by
      have hlog : ContinuousOn (fun u : ι → ℝ ↦ 2 * ∑ i, Real.log (u i)) Box :=
        continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
          Real.continuousOn_log.comp (continuous_apply i).continuousOn
            fun u hu ↦ (lt_of_lt_of_le hε_pos (hu i (Set.mem_univ i)).1).ne')
      have hquad : ContinuousOn (fun u : ι → ℝ ↦ ∑ i, ∑ j, (S i j * K i j) * (u i * u j)) Box :=
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply i).mul (continuous_apply j))).continuousOn
      exact hlog.sub hquad
    obtain ⟨u, hu_mem, hu_max⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMaxOn ⟨u₁, hu₁_mem⟩ hobj_cont
    have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_of_lt_of_le hε_pos (hu_mem i (Set.mem_univ i)).1
    have hu_ge_B₀ : B₀ ≤ jointInvStdObj S K u := hu_max hu₁_mem
    have hbd_upper : ∀ i, u i < R := fun i ↦ by
      have hup : jointInvStdObj S K u ≤ (p : ℝ) * C₂ - (c / 2) * ∑ j, u j ^ 2 := by
        have hsum_bd : ∑ j, (2 * Real.log (u j) - (c / 2) * u j ^ 2) ≤ (p : ℝ) * C₂ :=
          (Finset.sum_le_sum fun j _ ↦
            two_log_sub_const_mul_sq_le (half_pos hc_pos) (hu_pos j)).trans_eq
              (by simp [p, C₂]; ring)
        rw [jointInvStdObj_def, quad_sum_eq_dotProduct_hadamard]
        have hsplit : 2 * ∑ j, Real.log (u j) - c * ∑ j, u j ^ 2 =
            ∑ j, (2 * Real.log (u j) - (c / 2) * u j ^ 2) - (c / 2) * ∑ j, u j ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        linarith [hcoerc u]
      have hsum_le : ∑ j, u j ^ 2 ≤ 2 * ((p : ℝ) * C₂ - B₀) / c := by
        rw [le_div_iff₀ hc_pos]; linarith
      have hsq_le := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j))
        (Finset.mem_univ i)).trans hsum_le
      have hsqrt_le : u i ≤ Real.sqrt (2 * ((p : ℝ) * C₂ - B₀) / c) := by
        rw [← Real.sqrt_sq (hu_pos i).le]; exact Real.sqrt_le_sqrt hsq_le
      exact lt_of_le_of_lt hsqrt_le (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    have hbd_lower : ∀ i, ε < u i := fun i ↦ by
      have hup_i : jointInvStdObj S K u ≤ 2 * Real.log (u i) + ((p : ℝ) - 1) * C₁ := by
        have herase : ((Finset.univ.erase i).card : ℝ) = (p : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Nat.cast_sub hp_pos, Nat.cast_one]
        have hrest : ∑ j ∈ Finset.univ.erase i, (2 * Real.log (u j) - c * u j ^ 2) ≤
            ((p : ℝ) - 1) * C₁ :=
          (Finset.sum_le_sum fun j _ ↦ two_log_sub_const_mul_sq_le hc_pos (hu_pos j)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, herase])
        have hsplit := (Finset.add_sum_erase (Finset.univ)
          (fun j ↦ 2 * Real.log (u j) - c * u j ^ 2) (Finset.mem_univ i)).symm
        have hcomb : 2 * ∑ j, Real.log (u j) - c * ∑ j, u j ^ 2 =
            ∑ j, (2 * Real.log (u j) - c * u j ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [jointInvStdObj_def, quad_sum_eq_dotProduct_hadamard]
        linarith [hcoerc u, mul_nonneg hc_pos.le (sq_nonneg (u i))]
      have hlog_ge : (B₀ - ((p : ℝ) - 1) * C₁) / 2 ≤ Real.log (u i) := by linarith
      have hexp_le := (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (hu_pos i))
      exact (min_le_right _ _).trans_lt (lt_of_lt_of_le (half_lt_self (Real.exp_pos _)) hexp_le)
    have hfoc : SigmaFOC S K (fun i ↦ (u i)⁻¹) := by
      have hderiv0 : ∀ i, 2 * ((u i)⁻¹ - ∑ j, (S i j * K i j) * u j) = 0 := fun i ↦ by
        have hloc : IsLocalMax (fun t ↦ jointInvStdObj S K (Function.update u i t)) (u i) := by
          refine Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds ⟨hbd_lower i, hbd_upper i⟩) fun t ht ↦ ?_
          have hupd_mem : Function.update u i t ∈ Box := fun j _ ↦ by
            by_cases hji : j = i
            · subst hji; rw [Function.update_self]; exact ⟨ht.1.le, ht.2.le⟩
            · rw [Function.update_of_ne hji]; exact hu_mem j (Set.mem_univ j)
          have hle : jointInvStdObj S K (Function.update u i t) ≤ jointInvStdObj S K u :=
            Set.mem_ofPred_eq.mp (hu_max hupd_mem)
          exact Set.mem_ofPred_eq.mpr (by simpa only [Function.update_eq_self] using hle)
        exact hloc.hasDerivAt_eq_zero
          (hasDerivAt_jointInvStdObj_update hS.isHermitian hK.isHermitian i (hu_pos i))
      exact (sigmaFOC_iff_forall_deriv_eq_zero S K fun i ↦ inv_pos.mpr (hu_pos i)).mpr
        fun i ↦ by simpa only [inv_inv] using hderiv0 i
    exact ⟨fun i ↦ (u i)⁻¹, hfoc, fun τ hτ ↦ hunique τ _ hτ hfoc⟩

/-- Canonical joint MLE `jointEstSigma S K` solving `SigmaFOC S K` when `S.PosSemidef` with
positive diagonal and `K.PosDef` (totalized to `0` outside that domain). -/
noncomputable def jointEstSigma (S K : Matrix ι ι ℝ) : ι → ℝ := by
  classical
  exact if h : ∃ σ : ι → ℝ, SigmaFOC S K σ then Classical.choose h else fun _ ↦ 0

/-- Canonical joint variance MLE `jointEstSigmaSq S K i := (jointEstSigma S K i) ^ 2`. -/
def jointEstSigmaSq (S K : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (jointEstSigma S K i) ^ 2

/-- Unfolding lemma for `jointEstSigmaSq`. -/
theorem jointEstSigmaSq_def (S K : Matrix ι ι ℝ) (i : ι) :
    jointEstSigmaSq S K i = (jointEstSigma S K i) ^ 2 :=
  (rfl)

/-- `jointEstSigma S K` satisfies the first-order conditions `SigmaFOC S K`. -/
theorem jointEstSigma_spec {S K : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, 0 < S i i)
    (hK : K.PosDef) :
    SigmaFOC S K (jointEstSigma S K) := by
  classical
  have hex : ∃ σ : ι → ℝ, SigmaFOC S K σ := (existsUnique_sigmaFOC hS hdiag hK).exists
  simpa only [jointEstSigma, hex, ↓reduceDIte] using Classical.choose_spec hex

/-- Positivity of `jointEstSigma S K i`. -/
theorem jointEstSigma_pos {S K : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, 0 < S i i)
    (hK : K.PosDef) (i : ι) :
    0 < jointEstSigma S K i :=
  (jointEstSigma_spec hS hdiag hK).1 i

/-- Positivity of `jointEstSigmaSq S K i`. -/
theorem jointEstSigmaSq_pos {S K : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, 0 < S i i)
    (hK : K.PosDef) (i : ι) :
    0 < jointEstSigmaSq S K i := by
  rw [jointEstSigmaSq_def]
  exact sq_pos_of_pos (jointEstSigma_pos hS hdiag hK i)

/-- Any solution `\sigma` to `SigmaFOC S K` equals `jointEstSigma S K`. -/
theorem jointEstSigma_eq_of_sigmaFOC {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) {σ : ι → ℝ} (hσ : SigmaFOC S K σ) :
    jointEstSigma S K = σ :=
  ((existsUnique_sigmaFOC hS hdiag hK).unique hσ (jointEstSigma_spec hS hdiag hK)).symm

end JointExistence

section JointOptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma varInvCorrLogLik_jointEstSigmaSq_eq {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) :
    varInvCorrLogLik (jointEstSigmaSq S K) K S =
      jointInvStdObj S K (fun i ↦ (jointEstSigma S K i)⁻¹) + Real.log K.det := by
  have hpos : ∀ i, 0 < (jointEstSigma S K i)⁻¹ :=
    fun i ↦ inv_pos.mpr (jointEstSigma_pos hS hdiag hK i)
  have hsq : (fun i ↦ ((jointEstSigma S K i)⁻¹)⁻¹ ^ 2) = jointEstSigmaSq S K := by
    ext i; rw [inv_inv, jointEstSigmaSq_def]
  simpa only [hsq] using varInvCorrLogLik_inv_sq_eq hK.isHermitian hpos

private lemma varInvCorrLogLik_sub_jointEstSigmaSq_le {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) :
    varInvCorrLogLik σSq K S - varInvCorrLogLik (jointEstSigmaSq S K) K S ≤
      -(((fun i ↦ (Real.sqrt (σSq i))⁻¹) - fun i ↦ (jointEstSigma S K i)⁻¹) ⬝ᵥ
        (S ⊙ K) *ᵥ ((fun i ↦ (Real.sqrt (σSq i))⁻¹) - fun i ↦ (jointEstSigma S K i)⁻¹)) := by
  let v : ι → ℝ := fun i ↦ (Real.sqrt (σSq i))⁻¹
  have hv : ∀ i, 0 < v i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hσ i))
  have hv_sq : (fun i ↦ (v i)⁻¹ ^ 2) = σSq := by
    ext i; rw [inv_inv, Real.sq_sqrt (hσ i).le]
  have hL : varInvCorrLogLik σSq K S = jointInvStdObj S K v + Real.log K.det := by
    simpa only [hv_sq] using varInvCorrLogLik_inv_sq_eq hK.isHermitian hv
  have hR := varInvCorrLogLik_jointEstSigmaSq_eq hS hdiag hK
  have hSK := posDef_hadamard_of_posSemidef_diag_pos hS hdiag hK
  rw [hL, hR]
  simpa only [v, add_sub_add_right_eq_sub] using
    jointInvStdObj_le_of_sigmaFOC hSK (jointEstSigma_spec hS hdiag hK) hv

/-- **Global joint optimality**: for `S.PosSemidef` with positive diagonal and `K.PosDef`,
`jointEstSigmaSq S K` globally maximizes `\sigma^2 \mapsto varInvCorrLogLik \sigma^2 K S` over all
`\sigma^2 > 0`. -/
theorem varInvCorrLogLik_le_jointEstSigmaSq {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) :
    varInvCorrLogLik σSq K S ≤ varInvCorrLogLik (jointEstSigmaSq S K) K S := by
  have hSK := posDef_hadamard_of_posSemidef_diag_pos hS hdiag hK
  have hq : 0 ≤ ((fun i ↦ (Real.sqrt (σSq i))⁻¹) - fun i ↦ (jointEstSigma S K i)⁻¹) ⬝ᵥ
      (S ⊙ K) *ᵥ ((fun i ↦ (Real.sqrt (σSq i))⁻¹) - fun i ↦ (jointEstSigma S K i)⁻¹) := by
    simpa only [star_trivial] using hSK.posSemidef.dotProduct_mulVec_nonneg _
  exact sub_nonpos.mp ((varInvCorrLogLik_sub_jointEstSigmaSq_le hS hdiag hK hσ).trans
    (neg_nonpos.mpr hq))

/-- **Strict uniqueness of the global maximizer**: equality holds in
`varInvCorrLogLik_le_jointEstSigmaSq` iff `\sigma^2 = jointEstSigmaSq S K`. -/
theorem varInvCorrLogLik_eq_jointEstSigmaSq_iff {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) {σSq : ι → ℝ} (hσ : ∀ i, 0 < σSq i) :
    varInvCorrLogLik σSq K S = varInvCorrLogLik (jointEstSigmaSq S K) K S ↔
      σSq = jointEstSigmaSq S K := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  let v : ι → ℝ := fun i ↦ (Real.sqrt (σSq i))⁻¹
  let u : ι → ℝ := fun i ↦ (jointEstSigma S K i)⁻¹
  have hSK := posDef_hadamard_of_posSemidef_diag_pos hS hdiag hK
  have hle := varInvCorrLogLik_sub_jointEstSigmaSq_le hS hdiag hK hσ
  have hvu : v = u := by
    by_contra hne
    have hpos := hSK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    change 0 < (v - u) ⬝ᵥ (S ⊙ K) *ᵥ (v - u) at hpos
    change varInvCorrLogLik σSq K S - varInvCorrLogLik (jointEstSigmaSq S K) K S ≤
      -((v - u) ⬝ᵥ (S ⊙ K) *ᵥ (v - u)) at hle
    linarith
  ext i
  have hvi : (v i)⁻¹ = (u i)⁻¹ := congrArg Inv.inv (congrFun hvu i)
  have hsq : ((v i)⁻¹) ^ 2 = ((u i)⁻¹) ^ 2 := congrArg (· ^ 2) hvi
  simpa only [v, u, inv_inv, Real.sq_sqrt (hσ i).le, jointEstSigmaSq_def] using hsq

/-- **Constant trace identity**: at any solution `\sigma` of `SigmaFOC S K`, the quadratic trace
term `\tr(S \sigma^{-1} K \sigma^{-1})` equals the dimension `p = Fintype.card \iota`. -/
theorem trace_eq_card_of_sigmaFOC {S K : Matrix ι ι ℝ} (hK : K.IsHermitian) {σ : ι → ℝ}
    (hσ : SigmaFOC S K σ) :
    (S * (diagonal (fun i ↦ (σ i)⁻¹) * K * diagonal (fun i ↦ (σ i)⁻¹))).trace =
      Fintype.card ι := by
  have htr :
      (S * (diagonal (fun i ↦ (σ i)⁻¹) * K * diagonal (fun i ↦ (σ i)⁻¹))).trace =
        ∑ i, (σ i)⁻¹ * ∑ j, S i j * K i j / σ j := by
    simp only [trace, diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hKji : K j i = K i j := by simpa [star_trivial] using (hK.apply j i).symm
    rw [hKji, div_eq_mul_inv]
    ring
  rw [htr]
  calc
    ∑ i, (σ i)⁻¹ * ∑ j, S i j * K i j / σ j
      = ∑ i, (σ i)⁻¹ * σ i := Finset.sum_congr rfl fun i _ ↦ by rw [← hσ.2 i]
    _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ inv_mul_cancel₀ (hσ.1 i).ne'
    _ = Fintype.card ι := by simp

/-- Simplified log-likelihood `varInvCorrLogLik` at any `SigmaFOC` solution `\sigma`. -/
theorem varInvCorrLogLik_of_sigmaFOC {S K : Matrix ι ι ℝ} (hK : K.IsHermitian) {σ : ι → ℝ}
    (hσ : SigmaFOC S K σ) :
    varInvCorrLogLik (fun i ↦ (σ i) ^ 2) K S =
      -(∑ i, Real.log ((σ i) ^ 2)) + Real.log K.det - Fintype.card ι := by
  have hsqrt : (fun i ↦ (Real.sqrt ((σ i) ^ 2))⁻¹) = fun i ↦ (σ i)⁻¹ := by
    ext i; rw [Real.sqrt_sq (hσ.1 i).le]
  rw [varInvCorrLogLik_def, hsqrt, trace_eq_card_of_sigmaFOC hK hσ]

/-- Profile log-likelihood `l(K \mid S, \sigma^2 = \hat{\sigma}^2(K))` at `jointEstSigmaSq`. -/
theorem varInvCorrLogLik_jointEstSigmaSq {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) :
    varInvCorrLogLik (jointEstSigmaSq S K) K S =
      -(∑ i, Real.log (jointEstSigmaSq S K i)) + Real.log K.det - Fintype.card ι := by
  have hsq : jointEstSigmaSq S K = fun i ↦ (jointEstSigma S K i) ^ 2 :=
    funext fun i ↦ jointEstSigmaSq_def S K i
  rw [hsq]
  exact varInvCorrLogLik_of_sigmaFOC hK.isHermitian (jointEstSigma_spec hS hdiag hK)

/-- Profile log-likelihood `l(\Delta \mid S, \sigma^2 = \hat{\sigma}^2(\Delta))` in the
partial-correlation parameterisation. -/
theorem varPartCorrLogLik_jointEstSigmaSq {S Δ : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hΔ : Δ.PosDef) :
    varPartCorrLogLik (jointEstSigmaSq S (invCorrOfPartCorr Δ)) Δ S =
      -(∑ i, Real.log (jointEstSigmaSq S (invCorrOfPartCorr Δ) i)) +
        (∑ i, Real.log (vif Δ i)) + Real.log Δ.det - Fintype.card ι := by
  rw [← varInvCorrLogLik_eq_varPartCorrLogLik _ hΔ S,
    varInvCorrLogLik_jointEstSigmaSq hS hdiag (invCorrOfPartCorr_posDef hΔ),
    log_det_invCorrOfPartCorr hΔ]
  ring

end JointOptimality

section JointDiagonalAndShrinkage

variable {ι : Type*} [Fintype ι]

/-- Characterization of when the marginal variance MLE `\sigma_i = \sqrt{S_{ii}}` solves
`SigmaFOC S K`: iff `(cov2cor S * K)_{ii} = 1` for all `i`. -/
theorem sigmaFOC_sqrt_diag_iff {S K : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < S i i)
    (hK : K.IsHermitian) :
    SigmaFOC S K (fun i ↦ Real.sqrt (S i i)) ↔ ∀ i, (cov2cor S * K) i i = 1 := by
  have hpos : ∀ i, 0 < Real.sqrt (S i i) := fun i ↦ Real.sqrt_pos.mpr (hdiag i)
  rw [sigmaFOC_iff, and_iff_right hpos]
  refine forall_congr' fun i ↦ ?_
  have hprod : (cov2cor S * K) i i =
      (Real.sqrt (S i i))⁻¹ * ∑ j, S i j * K i j / Real.sqrt (S j j) := by
    simp only [Matrix.mul_apply, cov2cor_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hKji : K j i = K i j := by simpa [star_trivial] using (hK.apply j i).symm
    rw [hKji, Real.sqrt_mul (hdiag i).le]; ring
  have hs : Real.sqrt (S i i) ≠ 0 := (hpos i).ne'
  rw [hprod]
  exact ⟨fun h ↦ by rw [← h, inv_mul_cancel₀ hs],
    fun h ↦ by rw [← mul_one (Real.sqrt (S i i)), ← h, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]⟩

/-- **General variance shrinkage bound**: if `S` is PSD with positive diagonal, `K` is PD,
`S_{ij} K_{ij} \le 0` for all `i \ne j` (absence of Simpson's paradox), and
`(cov2cor S * K)_{ii} \le 1` for all `i`, then `\hat{\sigma}^2(K)_i \le S_{ii}`. -/
theorem jointEstSigmaSq_le_diag_of_nonpos {S K : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hK : K.PosDef) (hnonpos : ∀ i j, i ≠ j → S i j * K i j ≤ 0)
    (hrow : ∀ i, (cov2cor S * K) i i ≤ 1) (i : ι) :
    jointEstSigmaSq S K i ≤ S i i := by
  let σ := jointEstSigma S K
  have hσ := jointEstSigma_spec hS hdiag hK
  let r : ι → ℝ := fun k ↦ Real.sqrt (S k k) / σ k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ div_pos (Real.sqrt_pos.mpr (hdiag k)) (hσ.1 k)
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.univ.exists_min_image r ⟨i, Finset.mem_univ i⟩
  let A : ι → ι → ℝ := fun j k ↦ cov2cor S j k * K j k
  have hfoc_r : (r i₀)⁻¹ = ∑ j, A i₀ j * r j := by
    have hs : Real.sqrt (S i₀ i₀) ≠ 0 := (Real.sqrt_pos.mpr (hdiag i₀)).ne'
    rw [show (r i₀)⁻¹ = (∑ j, S i₀ j * K i₀ j / σ j) / Real.sqrt (S i₀ i₀) from by
      have hσ2 : σ i₀ = ∑ j, S i₀ j * K i₀ j / σ j := hσ.2 i₀
      simp only [r, inv_div]; exact congrArg (· / _) hσ2, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [A, r, cov2cor_apply, Real.sqrt_mul (hdiag i₀).le]
    have hj : Real.sqrt (S j j) ≠ 0 := (Real.sqrt_pos.mpr (hdiag j)).ne'
    have hσj : σ j ≠ 0 := (hσ.1 j).ne'
    field_simp [hs, hj, hσj]
  have hA_nonpos : ∀ j, j ≠ i₀ → A i₀ j ≤ 0 := fun j hji ↦ by
    simp only [A, cov2cor_apply, div_mul_eq_mul_div]
    exact div_nonpos_of_nonpos_of_nonneg (hnonpos i₀ j hji.symm) (Real.sqrt_nonneg _)
  have hsum_le : ∑ j, A i₀ j * r j ≤ (∑ j, A i₀ j) * r i₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hji : j = i₀
    · subst hji; exact le_rfl
    · exact mul_le_mul_of_nonpos_left (hi₀_min j (Finset.mem_univ j)) (hA_nonpos j hji)
  have hA_sum : ∑ j, A i₀ j = (cov2cor S * K) i₀ i₀ := by
    simp only [A, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hKji : K j i₀ = K i₀ j := by simpa [star_trivial] using (hK.isHermitian.apply j i₀).symm
    rw [hKji]
  have hr_inv_le : (r i₀)⁻¹ ≤ r i₀ := by
    calc
      (r i₀)⁻¹ = ∑ j, A i₀ j * r j := hfoc_r
      _ ≤ (cov2cor S * K) i₀ i₀ * r i₀ := by rwa [← hA_sum]
      _ ≤ r i₀ := by simpa using mul_le_mul_of_nonneg_right (hrow i₀) (hr_pos i₀).le
  have hr_sq : 1 ≤ r i₀ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hr_inv_le (hr_pos i₀).le
    rwa [inv_mul_cancel₀ (hr_pos i₀).ne', ← sq] at h1
  have one_le_ri : 1 ≤ r i := (by nlinarith [hr_pos i₀] : 1 ≤ r i₀).trans
    (hi₀_min i (Finset.mem_univ i))
  have hσ_le : σ i ≤ Real.sqrt (S i i) := (one_le_div (hσ.1 i)).mp one_le_ri
  rw [jointEstSigmaSq_def]
  exact (pow_le_pow_left₀ (hσ.1 i).le hσ_le 2).trans_eq (Real.sq_sqrt (hdiag i).le)

section DiagonalSpecializations

variable [DecidableEq ι]

/-- At the global MLE `K = (cov2cor S)⁻¹`, `\sigma_i = \sqrt{S_{ii}}` satisfies `SigmaFOC`. -/
theorem sigmaFOC_sqrt_diag_inv_cov2cor {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    SigmaFOC S (cov2cor S)⁻¹ (fun i ↦ Real.sqrt (S i i)) := by
  have hC := PosDef.cov2cor_posDef hS
  refine (sigmaFOC_sqrt_diag_iff (fun _ ↦ hS.diag_pos) hC.inv.isHermitian).mpr fun i ↦ ?_
  rw [Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit, Matrix.one_apply_eq]

/-- At the independence model `K = 1`, `\sigma_i = \sqrt{S_{ii}}` satisfies `SigmaFOC`. -/
theorem sigmaFOC_sqrt_diag_one {S : Matrix ι ι ℝ} (hdiag : ∀ i, 0 < S i i) :
    SigmaFOC S 1 (fun i ↦ Real.sqrt (S i i)) :=
  (sigmaFOC_sqrt_diag_iff hdiag isHermitian_one).mpr fun i ↦ by
    simp [cov2cor_apply, Real.sqrt_mul_self (hdiag i).le, div_self (hdiag i).ne']

/-- Along any affine combination `a • (cov2cor S)⁻¹ + b • 1` with `a + b = 1`,
`\sigma_i = \sqrt{S_{ii}}` satisfies `SigmaFOC`. -/
theorem sigmaFOC_sqrt_diag_affine {S : Matrix ι ι ℝ} (hS : S.PosDef) {a b : ℝ}
    (hab : a + b = 1) :
    SigmaFOC S (a • (cov2cor S)⁻¹ + b • 1) (fun i ↦ Real.sqrt (S i i)) := by
  have hC := PosDef.cov2cor_posDef hS
  have hH : (a • (cov2cor S)⁻¹ + b • (1 : Matrix ι ι ℝ)).IsHermitian := by
    ext i j
    have hinv : (cov2cor S)⁻¹ j i = (cov2cor S)⁻¹ i j := by
      simpa [star_trivial] using (hC.inv.isHermitian.apply j i).symm
    have h1 : (1 : Matrix ι ι ℝ) j i = (1 : Matrix ι ι ℝ) i j := by
      simpa [star_trivial] using
        ((isHermitian_one : (1 : Matrix ι ι ℝ).IsHermitian).apply j i).symm
    simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hinv, h1]
  refine (sigmaFOC_sqrt_diag_iff (fun _ ↦ hS.diag_pos) hH).mpr fun i ↦ ?_
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    cov2cor_apply, Real.sqrt_mul_self (hS.diag_pos (i := i)).le,
    div_self (hS.diag_pos (i := i)).ne']
  exact hab

/-- A linear combination `a • (cov2cor S)⁻¹ + b • 1` satisfies `SigmaFOC` at
`\sigma_i = \sqrt{S_{ii}}` if and only if `a + b = 1` (for `S.PosDef` on a nonempty index
type). -/
theorem sigmaFOC_sqrt_diag_affine_iff [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a b : ℝ) :
    SigmaFOC S (a • (cov2cor S)⁻¹ + b • 1) (fun i ↦ Real.sqrt (S i i)) ↔ a + b = 1 := by
  constructor
  · intro hfoc
    have hC := PosDef.cov2cor_posDef hS
    have hH : (a • (cov2cor S)⁻¹ + b • (1 : Matrix ι ι ℝ)).IsHermitian := by
      ext i j
      have hinv : (cov2cor S)⁻¹ j i = (cov2cor S)⁻¹ i j := by
        simpa [star_trivial] using (hC.inv.isHermitian.apply j i).symm
      have h1 : (1 : Matrix ι ι ℝ) j i = (1 : Matrix ι ι ℝ) i j := by
        simpa [star_trivial] using
          ((isHermitian_one : (1 : Matrix ι ι ℝ).IsHermitian).apply j i).symm
      simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, hinv, h1]
    have hdiag := (sigmaFOC_sqrt_diag_iff (fun _ ↦ hS.diag_pos) hH).mp hfoc
      (Classical.arbitrary ι)
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit] at hdiag
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      cov2cor_apply, Real.sqrt_mul_self (hS.diag_pos (i := Classical.arbitrary ι)).le,
      div_self (hS.diag_pos (i := Classical.arbitrary ι)).ne'] at hdiag
    exact hdiag
  · exact sigmaFOC_sqrt_diag_affine hS

end DiagonalSpecializations

end JointDiagonalAndShrinkage

section JointFinTwo

private lemma finTwo_inv_corr {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsCorrelationMatrix R) :
    R⁻¹ 0 0 = (1 - R 0 1 ^ 2)⁻¹ ∧ R⁻¹ 0 1 = -R 0 1 * (1 - R 0 1 ^ 2)⁻¹ ∧
      R⁻¹ 1 0 = -R 0 1 * (1 - R 0 1 ^ 2)⁻¹ ∧ R⁻¹ 1 1 = (1 - R 0 1 ^ 2)⁻¹ ∧
      R 0 1 ^ 2 < 1 := by
  have hR10 : R 1 0 = R 0 1 := by
    simpa [star_trivial] using (hR.posDef.isHermitian.apply 1 0).symm
  have hdet_eq : R.det = 1 - R 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hR.diag 0, hR.diag 1, hR10]; ring
  have hdet_pos : 0 < 1 - R 0 1 ^ 2 := hdet_eq ▸ hR.posDef.det_pos
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 - R 0 1 ^ 2)⁻¹ • Matrix.of fun i j ↦ if i = j then 1 else -(R 0 1)
  have hK₀ : K₀ * R = 1 := by
    rw [Matrix.smul_mul]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hR.diag 0, hR.diag 1, hR10] <;>
      field_simp [hdet_pos.ne'] <;> ring
  have hinv : R⁻¹ = K₀ := Matrix.inv_eq_left_inv hK₀
  refine ⟨?_, ?_, ?_, ?_, by linarith⟩ <;> simp [hinv, K₀, mul_comm]

/-- **Exact `2×2` closed-form solution**: for a `2×2` PSD matrix `S` with positive diagonal and
correlation matrix `R` (`r = R_{01}`, `\rho = C_{01}`),
`\hat{\sigma}^2(R^{-1})_i = \frac{1 - \rho r}{1 - r^2} S_{ii}`. -/
theorem jointEstSigmaSq_finTwo {S R : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hR : IsCorrelationMatrix R) (i : Fin 2) :
    jointEstSigmaSq S R⁻¹ i =
      ((1 - cov2cor S 0 1 * R 0 1) / (1 - R 0 1 ^ 2)) * S i i := by
  obtain ⟨h00, h01, h10, h11, hr_lt⟩ := finTwo_inv_corr hR
  have hS10 : S 1 0 = S 0 1 := by
    simpa [star_trivial] using (hS.isHermitian.apply 1 0).symm
  have hS_det_nonneg : S 0 1 ^ 2 ≤ S 0 0 * S 1 1 := by
    let v : Fin 2 → ℝ := ![S 0 1, -S 0 0]
    have hq : 0 ≤ v ⬝ᵥ S *ᵥ v := by
      simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v
    have hquad : v ⬝ᵥ S *ᵥ v = S 0 0 * (S 0 0 * S 1 1 - S 0 1 ^ 2) := by
      simp only [v, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hS10]; ring
    rw [hquad] at hq
    nlinarith [hdiag 0]
  have hρ_sq : cov2cor S 0 1 ^ 2 ≤ 1 := by
    rw [cov2cor_apply, div_pow, Real.sq_sqrt (mul_pos (hdiag 0) (hdiag 1)).le]
    exact (div_le_one (mul_pos (hdiag 0) (hdiag 1))).mpr hS_det_nonneg
  have hρr_sq : (cov2cor S 0 1 * R 0 1) ^ 2 < 1 := by
    calc
      (cov2cor S 0 1 * R 0 1) ^ 2 = cov2cor S 0 1 ^ 2 * R 0 1 ^ 2 := by ring
      _ ≤ 1 * R 0 1 ^ 2 := mul_le_mul_of_nonneg_right hρ_sq (sq_nonneg _)
      _ < 1 := by linarith
  have hc_pos : 0 < (1 - cov2cor S 0 1 * R 0 1) / (1 - R 0 1 ^ 2) :=
    div_pos (by nlinarith) (by linarith)
  let c : ℝ := (1 - cov2cor S 0 1 * R 0 1) / (1 - R 0 1 ^ 2)
  let σ : Fin 2 → ℝ := fun k ↦ Real.sqrt (c * S k k)
  have hs0 : Real.sqrt (S 0 0) ≠ 0 := (Real.sqrt_pos.mpr (hdiag 0)).ne'
  have hs1 : Real.sqrt (S 1 1) ≠ 0 := (Real.sqrt_pos.mpr (hdiag 1)).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hdet_ne : 1 - R 0 1 ^ 2 ≠ 0 := by linarith
  have hfoc : SigmaFOC S R⁻¹ σ := by
    refine ⟨fun k ↦ Real.sqrt_pos.mpr (mul_pos hc_pos (hdiag k)), fun k ↦ ?_⟩
    have hσ0 : σ 0 = Real.sqrt c * Real.sqrt (S 0 0) := Real.sqrt_mul hc_pos.le (S 0 0)
    have hσ1 : σ 1 = Real.sqrt c * Real.sqrt (S 1 1) := Real.sqrt_mul hc_pos.le (S 1 1)
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk01 with rfl | rfl
    · rw [Fin.sum_univ_two, h00, h01, hσ0, hσ1]
      field_simp [hs0, hs1, hsc, hdet_ne]
      rw [Real.sq_sqrt hc_pos.le, Real.sq_sqrt (hdiag 0).le]
      simp only [cov2cor_apply, Real.sqrt_mul (hdiag 0).le]
      field_simp [hs0, hs1, hdet_ne]
      linear_combination (S 0 1 * R 0 1) * Real.mul_self_sqrt (hdiag 0).le
    · rw [Fin.sum_univ_two, h10, h11, hσ0, hσ1, hS10]
      field_simp [hs0, hs1, hsc, hdet_ne]
      rw [Real.sq_sqrt hc_pos.le, Real.sq_sqrt (hdiag 1).le]
      simp only [cov2cor_apply, Real.sqrt_mul (hdiag 0).le]
      field_simp [hs0, hs1, hdet_ne]
      linear_combination (S 0 1 * R 0 1) * Real.mul_self_sqrt (hdiag 1).le
  rw [jointEstSigmaSq_def, jointEstSigma_eq_of_sigmaFOC hS hdiag hR.posDef.inv hfoc]
  exact Real.sq_sqrt (mul_pos hc_pos (hdiag i)).le

/-- In the `2×2` case, `\hat{\sigma}^2(R^{-1})_i \le S_{ii}` iff `r (r - \rho) \le 0`. -/
theorem jointEstSigmaSq_finTwo_le_diag_iff {S R : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) (hR : IsCorrelationMatrix R) (i : Fin 2) :
    jointEstSigmaSq S R⁻¹ i ≤ S i i ↔ R 0 1 * (R 0 1 - cov2cor S 0 1) ≤ 0 := by
  obtain ⟨_, _, _, _, hr_lt⟩ := finTwo_inv_corr hR
  rw [jointEstSigmaSq_finTwo hS hdiag hR i]
  have h1 : 0 < 1 - R 0 1 ^ 2 := by linarith
  calc
    ((1 - cov2cor S 0 1 * R 0 1) / (1 - R 0 1 ^ 2)) * S i i ≤ S i i
      ↔ (1 - cov2cor S 0 1 * R 0 1) / (1 - R 0 1 ^ 2) ≤ 1 :=
        ⟨fun h ↦ le_of_mul_le_mul_right (by simpa only [one_mul] using h) (hdiag i),
          fun h ↦ by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (hdiag i).le⟩
    _ ↔ 1 - cov2cor S 0 1 * R 0 1 ≤ 1 - R 0 1 ^ 2 := div_le_one h1
    _ ↔ R 0 1 * (R 0 1 - cov2cor S 0 1) ≤ 0 := by constructor <;> intro h <;> linarith

end JointFinTwo

end JointEstimation

/-! ### 3. Section 6.3: Shrinkage Effects on `σ²` -/

section ShrinkageEffects

section PrecisionPenalties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General differentiable diagonal penalty characterization**: if `\Theta \succ 0` maximizes
`l(\Theta \mid S) - \sum_k \mathrm{pen}_D(\Theta_{kk}) - \mathrm{pen}_{\mathrm{off}}(\Theta)`
over positive-definite matrices, where `\mathrm{pen}_D` has derivative `d` at `\Theta_{ii}` and
`\mathrm{pen}_{\mathrm{off}}` depends only on off-diagonal entries, then
`(\Theta^{-1})_{ii} = S_{ii} + d`. -/
theorem prec_diag_inv_eq_add_deriv_of_isMax {S Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) (i : ι)
    {penD : ℝ → ℝ} {d : ℝ} (hpenD : HasDerivAt penD d (Θ i i))
    {penOff : Matrix ι ι ℝ → ℝ}
    (hpenOff : ∀ A B : Matrix ι ι ℝ, (∀ j k, j ≠ k → A j k = B j k) → penOff A = penOff B)
    (hmax : IsMaxOn (fun M ↦ precLogLik M S - (∑ k, penD (M k k)) - penOff M)
      {M : Matrix ι ι ℝ | M.PosDef} Θ) :
    Θ⁻¹ i i = S i i + d := by
  let v : ι → ℝ := Pi.single i (1 : ℝ)
  let E : Matrix ι ι ℝ := vecMulVec v v
  let γ : ℝ → Matrix ι ι ℝ := fun t ↦ Θ + t • E
  have hE_apply : ∀ j k, E j k = if j = i ∧ k = i then 1 else 0 := fun j k ↦ by
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [E, v, vecMulVec_apply, hj, hk]
  have hγ_herm : ∀ t : ℝ, (γ t).IsHermitian := fun t ↦ by
    ext j k
    have hΘjk : Θ k j = Θ j k := by simpa [star_trivial] using (hΘ.isHermitian.apply k j).symm
    have hEjk : E k j = E j k := by simp only [hE_apply, and_comm]
    simp only [γ, conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hΘjk, hEjk]
  let γsa : ℝ → selfAdjoint (Matrix ι ι ℝ) :=
    fun t ↦ ⟨γ t, isHermitian_iff_isSelfAdjoint.mp (hγ_herm t)⟩
  have hγ_cont : Continuous γsa :=
    continuous_induced_rng.mpr (continuous_const.add (continuous_id.smul continuous_const))
  have hev_pd : ∀ᶠ t : ℝ in nhds 0, (γ t).PosDef :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hγ_cont).mem_nhds
      (by simpa [γsa, γ] using hΘ)
  have hloc : IsLocalMax
      (fun t ↦ precLogLik (γ t) S - (∑ k, penD (γ t k k)) - penOff (γ t)) 0 :=
    Filter.mem_of_superset hev_pd fun t hpd ↦ by simpa [γ] using hmax hpd
  have hlog : HasDerivAt (fun t ↦ Real.log (γ t).det) (Θ⁻¹ i i) 0 := by
    have hv_dot : v ⬝ᵥ Θ⁻¹.mulVec v = Θ⁻¹ i i := by simp [v, dotProduct, mulVec, Pi.single_apply]
    exact hv_dot ▸ Matrix.hasDerivAt_log_det_add_smul_vecMulVec hΘ v
  have htr : HasDerivAt (fun t ↦ (S * γ t).trace) (S i i) 0 := by
    have hSE : (S * E).trace = S i i := by
      simp only [trace, diag_apply, Matrix.mul_apply, hE_apply]
      calc
        ∑ j, ∑ k, S j k * (if k = i ∧ j = i then (1 : ℝ) else 0)
          = ∑ j, if j = i then S j i else 0 := Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j = i <;> simp [hj]
        _ = S i i := by simp
    have hfun : (fun t ↦ (S * γ t).trace) = fun t ↦ (S * Θ).trace + S i i * t := funext fun t ↦ by
      rw [show γ t = Θ + t • E from rfl, Matrix.mul_add, Matrix.mul_smul, trace_add,
        trace_smul, smul_eq_mul, hSE, mul_comm]
    rw [hfun]
    simpa using ((hasDerivAt_id 0).const_mul (S i i)).const_add (S * Θ).trace
  have hpenD_k : ∀ k : ι, HasDerivAt (fun t ↦ penD (γ t k k)) (if k = i then d else 0) 0 :=
    fun k ↦ by
      by_cases hk : k = i
      · subst hk
        have hfun : (fun t ↦ penD (γ t k k)) = fun t ↦ penD (Θ k k + t) := by
          ext t; simp [γ, hE_apply]
        rw [hfun]
        simpa [Function.comp_def] using
          hpenD.comp_of_eq 0 ((hasDerivAt_id' 0).const_add (Θ k k)) (add_zero _).symm
      · have hfun : (fun t ↦ penD (γ t k k)) = fun _ ↦ penD (Θ k k) := by
          ext t; simp [γ, hE_apply, hk]
        simpa [hk, hfun] using hasDerivAt_const 0 (penD (Θ k k))
  have hpenD_deriv : HasDerivAt (fun t ↦ ∑ k, penD (γ t k k)) d 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hpenD_k k
  have hpenOff_deriv : HasDerivAt (fun t ↦ penOff (γ t)) 0 0 := by
    have hconst : (fun t ↦ penOff (γ t)) = fun _ ↦ penOff Θ := funext fun t ↦
      hpenOff (γ t) Θ fun j k hjk ↦ by
        have hE0 : E j k = 0 := by
          rw [hE_apply]; exact ite_eq_right_iff.mpr fun ⟨hj, hk⟩ ↦ absurd (hj.trans hk.symm) hjk
        simp [γ, hE0]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hprec : HasDerivAt (fun t ↦ precLogLik (γ t) S) (Θ⁻¹ i i - S i i) 0 := by
    simp_rw [precLogLik_def]; exact hlog.fun_sub htr
  have h0 := hloc.hasDerivAt_eq_zero ((hprec.fun_sub hpenD_deriv).fun_sub hpenOff_deriv)
  linarith

/-- **Off-diagonal penalty invariance (`(Θ⁻¹)_{ii} = S_{ii}`)** (Lauritzen & Zwiernik 2022):
for any penalised precision likelihood excluding diagonal penalties, the estimated marginal
variances equal the global MLE `S_{ii}`. -/
theorem prec_diag_inv_eq_of_isMax_offDiag {S Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) (i : ι)
    {penOff : Matrix ι ι ℝ → ℝ}
    (hpenOff : ∀ A B : Matrix ι ι ℝ, (∀ j k, j ≠ k → A j k = B j k) → penOff A = penOff B)
    (hmax : IsMaxOn (fun M ↦ precLogLik M S - penOff M) {M : Matrix ι ι ℝ | M.PosDef} Θ) :
    Θ⁻¹ i i = S i i := by
  have hpenD : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Θ i i) := hasDerivAt_const _ _
  have hmax' : IsMaxOn (fun M ↦ precLogLik M S - (∑ _k : ι, (0 : ℝ)) - penOff M)
      {M : Matrix ι ι ℝ | M.PosDef} Θ := by
    simpa only [Finset.sum_const_zero, sub_zero] using hmax
  simpa only [add_zero] using prec_diag_inv_eq_add_deriv_of_isMax hΘ i hpenD hpenOff hmax'

/-- **Conditional MLE preservation under `(\sigma^2, K)` penalisation**: if
`(\hat{\sigma}^2, \hat{K})` maximizes `l(\sigma^2, K \mid S) - \mathrm{pen}(K)` over
`\sigma^2 \succ 0` and `K \in D`, then `\hat{\sigma}^2 = \hat{\sigma}^2(\hat{K})`. -/
theorem jointEstSigmaSq_of_isMax_invCorrPen {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) {σSqHat : ι → ℝ} (hσ : ∀ i, 0 < σSqHat i)
    {KHat : Matrix ι ι ℝ} (hK : KHat.PosDef) {D : Set (Matrix ι ι ℝ)} (hK_mem : KHat ∈ D)
    (penTerm : Matrix ι ι ℝ → ℝ)
    (hmax : IsMaxOn
      (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ varInvCorrLogLik p.1 p.2 S - penTerm p.2)
      {p | (∀ i, 0 < p.1 i) ∧ p.2 ∈ D} (σSqHat, KHat)) :
    σSqHat = jointEstSigmaSq S KHat := by
  have hj_pos : ∀ i, 0 < jointEstSigmaSq S KHat i := fun i ↦ jointEstSigmaSq_pos hS hdiag hK i
  have hmem : (jointEstSigmaSq S KHat, KHat) ∈
      {p : (ι → ℝ) × Matrix ι ι ℝ | (∀ i, 0 < p.1 i) ∧ p.2 ∈ D} := ⟨hj_pos, hK_mem⟩
  have hle1 :
      varInvCorrLogLik (jointEstSigmaSq S KHat) KHat S ≤ varInvCorrLogLik σSqHat KHat S :=
    (sub_le_sub_iff_right (penTerm KHat)).mp (Set.mem_ofPred_eq.mp (hmax hmem))
  exact (varInvCorrLogLik_eq_jointEstSigmaSq_iff hS hdiag hK hσ).mp
    (le_antisymm (varInvCorrLogLik_le_jointEstSigmaSq hS hdiag hK hσ) hle1)

/-- **Conditional MLE preservation under `(\sigma^2, \Delta)` penalisation**: if
`(\hat{\sigma}^2, \hat{\Delta})` maximizes `l(\sigma^2, \Delta \mid S) - \mathrm{pen}(\Delta)`
over `\sigma^2 \succ 0` and `\Delta \in D`, then
`\hat{\sigma}^2 = \hat{\sigma}^2(K(\hat{\Delta}))`. -/
theorem jointEstSigmaSq_of_isMax_partCorrPen {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, 0 < S i i) {σSqHat : ι → ℝ} (hσ : ∀ i, 0 < σSqHat i)
    {ΔHat : Matrix ι ι ℝ} (hΔ : ΔHat.PosDef) {D : Set (Matrix ι ι ℝ)} (hΔ_mem : ΔHat ∈ D)
    (penTerm : Matrix ι ι ℝ → ℝ)
    (hmax : IsMaxOn
      (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ varPartCorrLogLik p.1 p.2 S - penTerm p.2)
      {p | (∀ i, 0 < p.1 i) ∧ p.2 ∈ D} (σSqHat, ΔHat)) :
    σSqHat = jointEstSigmaSq S (invCorrOfPartCorr ΔHat) := by
  let K := invCorrOfPartCorr ΔHat
  have hK : K.PosDef := invCorrOfPartCorr_posDef hΔ
  have hj_pos : ∀ i, 0 < jointEstSigmaSq S K i := fun i ↦ jointEstSigmaSq_pos hS hdiag hK i
  have hmem : (jointEstSigmaSq S K, ΔHat) ∈
      {p : (ι → ℝ) × Matrix ι ι ℝ | (∀ i, 0 < p.1 i) ∧ p.2 ∈ D} := ⟨hj_pos, hΔ_mem⟩
  have hle1 :
      varPartCorrLogLik (jointEstSigmaSq S K) ΔHat S ≤ varPartCorrLogLik σSqHat ΔHat S :=
    (sub_le_sub_iff_right (penTerm ΔHat)).mp (Set.mem_ofPred_eq.mp (hmax hmem))
  rw [← varInvCorrLogLik_eq_varPartCorrLogLik _ hΔ S,
    ← varInvCorrLogLik_eq_varPartCorrLogLik σSqHat hΔ S] at hle1
  exact (varInvCorrLogLik_eq_jointEstSigmaSq_iff hS hdiag hK hσ).mp
    (le_antisymm (varInvCorrLogLik_le_jointEstSigmaSq hS hdiag hK hσ) hle1)

end PrecisionPenalties

section GlassoShrinkage

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **GLASSO diagonal inflation (`(Θ⁻¹)_{ii} = S_{ii} + λ`)** (Friedman et al. 2008):
for `\Theta \succ 0` maximizing `l(\Theta \mid S) - \lambda \sum_k \Theta_{kk} - \sum_{j<k}
\mathrm{pen}(\Theta_{jk})`, we have `(\Theta^{-1})_{ii} = S_{ii} + \lambda`. -/
theorem prec_diag_inv_eq_add_of_isMax_glasso {S Θ : Matrix ι ι ℝ}
    (hΘ : Θ.PosDef) (i : ι) (lam : ℝ) (pen : ℝ → ℝ)
    (hmax : IsMaxOn (fun M ↦ precLogLik M S - (∑ k, lam * M k k) -
        ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), pen (M p.1 p.2))
      {M : Matrix ι ι ℝ | M.PosDef} Θ) :
    Θ⁻¹ i i = S i i + lam := by
  have hpenD : HasDerivAt (fun x ↦ lam * x) lam (Θ i i) :=
    ((hasDerivAt_id (Θ i i)).const_mul lam).congr_deriv (mul_one _)
  refine prec_diag_inv_eq_add_deriv_of_isMax hΘ i hpenD (penOff := fun M ↦
    ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), pen (M p.1 p.2)) ?_ hmax
  intro A B hAB
  exact Finset.sum_congr rfl fun p hp ↦ by rw [hAB p.1 p.2 (Finset.mem_filter.mp hp).2.ne]

end GlassoShrinkage

end ShrinkageEffects

end Papers.arxiv_2609_00288
