module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04660.IsoparametricCell
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# MCV 9-DOF Polynomial Reconstruction, VIA Recovery, and Least-Squares Derivatives

Formalization of the 9-DOF multi-moment constrained finite volume (MCV) polynomial reconstruction,
5-point reference quadrature and VIA-to-center recovery, least-squares gradient and Hessian
reconstructions, and Appendix C directional one-sided derivatives from Xiaoteng Zhang, Xun Wang,
Zhijun Shen, and Chao Yang, *"A third-order multi-moment cell-centered Lagrangian scheme for
hydrodynamics with an accurate 2D nodal solver"* (`main.tex`).

## Main declarations

- **MCV 9-DOF basis & $Q_2$ reconstruction**:
  `Papers.arxiv_2605_04660.IsoparametricMCV.mcvBasisCenter`..`mcvBasisEtaSq`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.mcvReconstruct`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.mcvReconstruct_refVertex`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.mcvReconstruct_zero`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasDerivAt_mcvReconstruct_axis_x`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasDerivAt_mcvReconstruct_axis_y`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasDerivAt_deriv_mcvReconstruct_axis_x`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasDerivAt_deriv_mcvReconstruct_axis_y`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.iteratedDeriv_two_mcvReconstruct_axis_x`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.iteratedDeriv_two_mcvReconstruct_axis_y`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.q2Eval`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.mcvReconstruct_q2Eval`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.mcvReconstruct_q2Eval_deriv`.
- **Quadrature & VIA recovery** (`Papers.arxiv_2605_04660.IsoparametricMCV`):
  `fivePointRefAvg`, `mcvCenterFromVIA`,
  `fivePointRefAvg_eq_avg_integral_of_totalDegree_le_three`,
  `mcvCenterFromVIA_integral_recovery`.
- **Least-squares & Appendix C derivatives**:
  `Papers.arxiv_2605_04660.IsoparametricMCV.linearLSQObj`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.surfaceLinearLSQObj`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.tbvLinearLSQObj`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.linearLSQObj_affine_min`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.tbvLinearLSQObj_affine_min`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadTaylorLSQObj`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadTaylorFun`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasFDerivAt_quadTaylorFun`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadTaylorLSQObj_quadratic_min`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.xLeftNeighbors`..`yRightNeighbors`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.oneSidedDerivXLeft`..`oneSidedDerivYRight`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.oneSidedDerivXLeft_const` (..`YRight_const`).

## Source correspondence
`main.tex`: Section 3.2 (eqs. 452–488); Section 6.1 (eq. 1833); Appendix C (lines 2814–2868).

## Formalization Notes
Line 440 writes $1/|\Omega|$ instead of $1/|\omega^i| = 1/(4 J^i_c)$ in the pullback VIA formula;
line 477 and `mcvCenterFromVIA_integral_recovery` use the exact $1/(4 J^i_c)$ normalization.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace IsoparametricMCV

open MeasureTheory intervalIntegral
open scoped Matrix

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  { toFun := fun ξ ↦ ξ i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)) }
@[simp] private lemma coordCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i v = v i := by rfl
private lemma hasFDerivAt_coord (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η i) (coordCLM i) ξ :=
  (coordCLM i).hasFDerivAt
private lemma integral_neg_one_one_pow (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ k = (1 - (-1 : ℝ) ^ (k + 1)) / (k + 1 : ℝ) := by
  rw [integral_pow, one_pow]
private lemma finset_sum_div_self_const {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (c : ℝ)
    (hden : ∑ j ∈ s, w j ≠ 0) (hf : ∀ j ∈ s, f j = c) :
    (∑ j ∈ s, f j * w j) / ∑ j ∈ s, w j = c := by
  have hnum : ∑ j ∈ s, f j * w j = c * ∑ j ∈ s, w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hf j hj]
  rw [hnum, mul_div_cancel_right₀ c hden]

/-! ### Section 2: MCV 9-DOF Basis Functions & $Q_2$ Reconstruction (Eqs. 452–471) -/

/-- Center value basis function $\psi_c(\xi, \eta) = 1 - \xi^2 \eta^2$. -/
def mcvBasisCenter (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - ξ 0 ^ 2 * ξ 1 ^ 2
/-- Vertex basis function $\psi_r(\xi, \eta) = \frac{1}{4}\xi\eta(\xi + \xi_r)(\eta + \eta_r)$. -/
def mcvBasisVertex (r : Fin 4) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * ξ 0 * ξ 1 * (ξ 0 + refVertex r 0) * (ξ 1 + refVertex r 1)
/-- First $\xi$-derivative basis function $\psi_\xi(\xi, \eta) = \xi (1 - \eta^2)$. -/
def mcvBasisXi (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := ξ 0 * (1 - ξ 1 ^ 2)
/-- First $\eta$-derivative basis function $\psi_\eta(\xi, \eta) = \eta (1 - \xi^2)$. -/
def mcvBasisEta (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := ξ 1 * (1 - ξ 0 ^ 2)
/-- Second $\xi$-derivative basis $\psi_{\xi^2}(\xi, \eta) = \frac{1}{2}\xi^2(1 - \eta^2)$. -/
def mcvBasisXiSq (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ξ 0 ^ 2 * (1 - ξ 1 ^ 2)
/-- Second $\eta$-derivative basis $\psi_{\eta^2}(\xi, \eta) = \frac{1}{2}\eta^2(1 - \xi^2)$. -/
def mcvBasisEtaSq (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ξ 1 ^ 2 * (1 - ξ 0 ^ 2)

section MCVAlgebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 9-DOF MCV polynomial reconstruction on $[-1, 1]^2$ (eq. 452). -/
def mcvReconstruct (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E)
    (ξ : EuclideanSpace ℝ (Fin 2)) : E :=
  mcvBasisCenter ξ • U_c + (∑ r : Fin 4, mcvBasisVertex r ξ • U_r r) +
    (mcvBasisXi ξ • U_xi + mcvBasisEta ξ • U_eta) +
    (mcvBasisXiSq ξ • U_xi2 + mcvBasisEtaSq ξ • U_eta2)
theorem mcvReconstruct_def (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E)
    (ξ : EuclideanSpace ℝ (Fin 2)) : mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 ξ =
      mcvBasisCenter ξ • U_c + (∑ r : Fin 4, mcvBasisVertex r ξ • U_r r) +
        (mcvBasisXi ξ • U_xi + mcvBasisEta ξ • U_eta) +
        (mcvBasisXiSq ξ • U_xi2 + mcvBasisEtaSq ξ • U_eta2) := by rfl
theorem mcvBasisVertex_refVertex (r s : Fin 4) :
    mcvBasisVertex r (refVertex s) = if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;> simp [mcvBasisVertex] <;> norm_num
@[simp] theorem mcvReconstruct_refVertex (U_c : E) (U_r : Fin 4 → E)
    (U_xi U_eta U_xi2 U_eta2 : E) (s : Fin 4) :
    mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (refVertex s) = U_r s := by
  rw [mcvReconstruct_def]
  fin_cases s <;> simp [mcvBasisVertex_refVertex, mcvBasisCenter, mcvBasisXi, mcvBasisEta,
    mcvBasisXiSq, mcvBasisEtaSq]
@[simp] theorem mcvReconstruct_zero (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E) :
    mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 0 = U_c := by
  simp [mcvReconstruct_def, mcvBasisCenter, mcvBasisVertex, mcvBasisXi, mcvBasisEta,
    mcvBasisXiSq, mcvBasisEtaSq]
/-- Restriction of `mcvReconstruct` to the $\xi$-axis `(t, 0)`. -/
theorem mcvReconstruct_axis_x (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E) (t : ℝ) :
    mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![t, 0]) =
      U_c + t • U_xi + ((1 / 2 : ℝ) * t ^ 2) • U_xi2 := by
  simp [mcvReconstruct_def, mcvBasisCenter, mcvBasisVertex, mcvBasisXi, mcvBasisEta,
    mcvBasisXiSq, mcvBasisEtaSq]
/-- Restriction of `mcvReconstruct` to the $\eta$-axis `(0, t)`. -/
theorem mcvReconstruct_axis_y (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E) (t : ℝ) :
    mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![0, t]) =
      U_c + t • U_eta + ((1 / 2 : ℝ) * t ^ 2) • U_eta2 := by
  simp [mcvReconstruct_def, mcvBasisCenter, mcvBasisVertex, mcvBasisXi, mcvBasisEta,
    mcvBasisXiSq, mcvBasisEtaSq]
/-- Evaluation of a bivariate $Q_2$ polynomial $\sum_{i,j=0}^2 \xi^i \eta^j c_{i,j}$. -/
@[expose]
def q2Eval (c : Fin 3 → Fin 3 → E) (ξ : EuclideanSpace ℝ (Fin 2)) : E :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((ξ 0) ^ (i : ℕ) * (ξ 1) ^ (j : ℕ)) • c i j
private lemma mcvBasis_monomial_reproduce (i j : Fin 3) (ξ : EuclideanSpace ℝ (Fin 2)) :
    mcvBasisCenter ξ * (if i = 0 ∧ j = 0 then 1 else 0) +
      (∑ r : Fin 4,
        mcvBasisVertex r ξ * ((refVertex r 0) ^ (i : ℕ) * (refVertex r 1) ^ (j : ℕ))) +
      (mcvBasisXi ξ * (if i = 1 ∧ j = 0 then 1 else 0) +
        mcvBasisEta ξ * (if i = 0 ∧ j = 1 then 1 else 0)) +
      (mcvBasisXiSq ξ * (if i = 2 ∧ j = 0 then 2 else 0) +
        mcvBasisEtaSq ξ * (if i = 0 ∧ j = 2 then 2 else 0)) =
    (ξ 0) ^ (i : ℕ) * (ξ 1) ^ (j : ℕ) := by
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        and_self, and_true, and_false, ↓reduceIte, Fin.sum_univ_four,
        mcvBasisCenter, mcvBasisVertex, mcvBasisXi, mcvBasisEta, mcvBasisXiSq, mcvBasisEtaSq,
        refVertex_zero_0, refVertex_zero_1, refVertex_one_0, refVertex_one_1,
        refVertex_two_0, refVertex_two_1, refVertex_three_0, refVertex_three_1]; ring
private lemma fin3_single_entry (c : Fin 3 → Fin 3 → E) (a b : Fin 3) (s : ℝ) :
    s • c a b = ∑ i : Fin 3, ∑ j : Fin 3, (if i = a ∧ j = b then s else 0) • c i j := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [Fin.sum_univ_three]
/-- Exact $Q_2$ polynomial reproduction by `mcvReconstruct` over any real vector space `E`. -/
theorem mcvReconstruct_q2Eval (c : Fin 3 → Fin 3 → E) (ξ : EuclideanSpace ℝ (Fin 2)) :
    mcvReconstruct (q2Eval c 0) (fun r ↦ q2Eval c (refVertex r))
      (c 1 0) (c 0 1) ((2 : ℝ) • c 2 0) ((2 : ℝ) • c 0 2) ξ = q2Eval c ξ := by
  have h0 : q2Eval c 0 = c 0 0 := by simp [q2Eval, Fin.sum_univ_three]
  rw [mcvReconstruct_def,
    show q2Eval c 0 = ∑ i : Fin 3, ∑ j : Fin 3, (if i = 0 ∧ j = 0 then (1 : ℝ) else 0) • c i j
      by rw [h0, ← fin3_single_entry c 0 0 1, one_smul],
    show c 1 0 = ∑ i : Fin 3, ∑ j : Fin 3, (if i = 1 ∧ j = 0 then (1 : ℝ) else 0) • c i j
      by simpa only [one_smul] using fin3_single_entry c 1 0 1,
    show c 0 1 = ∑ i : Fin 3, ∑ j : Fin 3, (if i = 0 ∧ j = 1 then (1 : ℝ) else 0) • c i j
      by simpa only [one_smul] using fin3_single_entry c 0 1 1,
    fin3_single_entry c 2 0 2, fin3_single_entry c 0 2 2]
  simp only [q2Eval, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 3)))]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 3)))]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; simp only [← add_smul]
  exact congrArg (· • c i j) (mcvBasis_monomial_reproduce i j ξ)
end MCVAlgebra

section MCVDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_quad_1d (u0 u1 u2 : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u0 + s • u1 + ((1 / 2 : ℝ) * s ^ 2) • u2) (u1 + t • u2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ u0 + s • u1) ((1 : ℝ) • u1) t :=
    ((hasDerivAt_id t).smul_const u1).const_add u0
  have h2 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • u2)
      (((1 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1))) • u2) t :=
    ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).smul_const u2
  convert h1.add h2 using 1
  rw [one_smul]; congr 1
  exact congrArg (· • u2) (by norm_num; ring : t = (1 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)))
private lemma hasDerivAt_deriv_quad_1d (u0 u1 u2 : E) :
    HasDerivAt (deriv fun s : ℝ ↦ u0 + s • u1 + ((1 / 2 : ℝ) * s ^ 2) • u2) u2 0 := by
  rw [show (deriv fun s : ℝ ↦ u0 + s • u1 + ((1 / 2 : ℝ) * s ^ 2) • u2) =
    fun s : ℝ ↦ u1 + s • u2 from funext fun s ↦ (hasDerivAt_quad_1d u0 u1 u2 s).deriv]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u2).const_add u1
private lemma iteratedDeriv_two_quad_1d (u0 u1 u2 : E) :
    iteratedDeriv 2 (fun s : ℝ ↦ u0 + s • u1 + ((1 / 2 : ℝ) * s ^ 2) • u2) 0 = u2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hasDerivAt_deriv_quad_1d u0 u1 u2).deriv

/-- First $\xi$-partial derivative of `mcvReconstruct` at $0$ equals `U_xi`. -/
theorem hasDerivAt_mcvReconstruct_axis_x (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E) :
    HasDerivAt (fun t : ℝ ↦
      mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![t, 0])) U_xi 0 := by
  rw [funext (mcvReconstruct_axis_x U_c U_r U_xi U_eta U_xi2 U_eta2)]
  simpa using hasDerivAt_quad_1d U_c U_xi U_xi2 0
/-- First $\eta$-partial derivative of `mcvReconstruct` at $0$ equals `U_eta`. -/
theorem hasDerivAt_mcvReconstruct_axis_y (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E) :
    HasDerivAt (fun t : ℝ ↦
      mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![0, t])) U_eta 0 := by
  rw [funext (mcvReconstruct_axis_y U_c U_r U_xi U_eta U_xi2 U_eta2)]
  simpa using hasDerivAt_quad_1d U_c U_eta U_eta2 0
/-- Second $\xi$-partial derivative (`HasDerivAt (deriv ...)`) at $0$ equals `U_xi2`. -/
theorem hasDerivAt_deriv_mcvReconstruct_axis_x (U_c : E) (U_r : Fin 4 → E)
    (U_xi U_eta U_xi2 U_eta2 : E) : HasDerivAt (deriv fun t : ℝ ↦
      mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![t, 0])) U_xi2 0 := by
  rw [funext (mcvReconstruct_axis_x U_c U_r U_xi U_eta U_xi2 U_eta2)]
  exact hasDerivAt_deriv_quad_1d U_c U_xi U_xi2
/-- Second $\eta$-partial derivative (`HasDerivAt (deriv ...)`) at $0$ equals `U_eta2`. -/
theorem hasDerivAt_deriv_mcvReconstruct_axis_y (U_c : E) (U_r : Fin 4 → E)
    (U_xi U_eta U_xi2 U_eta2 : E) : HasDerivAt (deriv fun t : ℝ ↦
      mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![0, t])) U_eta2 0 := by
  rw [funext (mcvReconstruct_axis_y U_c U_r U_xi U_eta U_xi2 U_eta2)]
  exact hasDerivAt_deriv_quad_1d U_c U_eta U_eta2
/-- Second $\xi$-partial derivative (`iteratedDeriv 2`) at $0$ equals `U_xi2`. -/
theorem iteratedDeriv_two_mcvReconstruct_axis_x (U_c : E) (U_r : Fin 4 → E)
    (U_xi U_eta U_xi2 U_eta2 : E) : iteratedDeriv 2 (fun t : ℝ ↦
      mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![t, 0])) 0 = U_xi2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_mcvReconstruct_axis_x U_c U_r U_xi U_eta U_xi2 U_eta2).deriv
/-- Second $\eta$-partial derivative (`iteratedDeriv 2`) at $0$ equals `U_eta2`. -/
theorem iteratedDeriv_two_mcvReconstruct_axis_y (U_c : E) (U_r : Fin 4 → E)
    (U_xi U_eta U_xi2 U_eta2 : E) : iteratedDeriv 2 (fun t : ℝ ↦
      mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2 (WithLp.toLp 2 ![0, t])) 0 = U_eta2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_mcvReconstruct_axis_y U_c U_r U_xi U_eta U_xi2 U_eta2).deriv

/-- Exact $Q_2$ reproduction using actual center first and second axis derivatives. -/
theorem mcvReconstruct_q2Eval_deriv (c : Fin 3 → Fin 3 → E) (ξ : EuclideanSpace ℝ (Fin 2)) :
    mcvReconstruct (q2Eval c 0) (fun r ↦ q2Eval c (refVertex r))
      (deriv (fun t : ℝ ↦ q2Eval c (WithLp.toLp 2 ![t, 0])) 0)
      (deriv (fun t : ℝ ↦ q2Eval c (WithLp.toLp 2 ![0, t])) 0)
      (iteratedDeriv 2 (fun t : ℝ ↦ q2Eval c (WithLp.toLp 2 ![t, 0])) 0)
      (iteratedDeriv 2 (fun t : ℝ ↦ q2Eval c (WithLp.toLp 2 ![0, t])) 0) ξ = q2Eval c ξ := by
  have hdx : (fun t : ℝ ↦ q2Eval c (WithLp.toLp 2 ![t, 0])) =
      fun t : ℝ ↦ c 0 0 + t • c 1 0 + ((1 / 2 : ℝ) * t ^ 2) • ((2 : ℝ) • c 2 0) :=
    funext fun t ↦ by simp only [q2Eval, Fin.sum_univ_three, Fin.isValue, smul_smul]; simp; module
  have hdy : (fun t : ℝ ↦ q2Eval c (WithLp.toLp 2 ![0, t])) =
      fun t : ℝ ↦ c 0 0 + t • c 0 1 + ((1 / 2 : ℝ) * t ^ 2) • ((2 : ℝ) • c 0 2) :=
    funext fun t ↦ by simp only [q2Eval, Fin.sum_univ_three, Fin.isValue, smul_smul]; simp; module
  rw [hdx, hdy,
    show deriv (fun t : ℝ ↦ c 0 0 + t • c 1 0 + ((1 / 2 : ℝ) * t ^ 2) • ((2 : ℝ) • c 2 0)) 0 =
      c 1 0 by simpa using (hasDerivAt_quad_1d (c 0 0) (c 1 0) ((2 : ℝ) • c 2 0) 0).deriv,
    show deriv (fun t : ℝ ↦ c 0 0 + t • c 0 1 + ((1 / 2 : ℝ) * t ^ 2) • ((2 : ℝ) • c 0 2)) 0 =
      c 0 1 by simpa using (hasDerivAt_quad_1d (c 0 0) (c 0 1) ((2 : ℝ) • c 0 2) 0).deriv,
    iteratedDeriv_two_quad_1d, iteratedDeriv_two_quad_1d]
  exact mcvReconstruct_q2Eval c ξ
end MCVDeriv

/-! ### Section 3: 5-Point Quadrature Rule & VIA-to-Center Recovery (Eqs. 477, 481) -/

/-- 5-point reference quadrature average $\frac{1}{12}(\sum_r f(\xi_r) + 8 f(0))$ on $[-1, 1]^2$.
-/
def fivePointRefAvg (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / 12 : ℝ) * ((∑ r : Fin 4, f (refVertex r)) + 8 * f 0)
/-- Recovery of cell-center value $U_c$ from VIA $U_{\mathrm{avg}}$ and vertex values $U_r$
(eq. 481; requires $J_c \ne 0$). -/
def mcvCenterFromVIA (J_c : ℝ) (J_r : Fin 4 → ℝ) (U_avg : ℝ) (U_r : Fin 4 → ℝ) : ℝ :=
  (1 / (8 * J_c)) * (12 * J_c * U_avg - ∑ r : Fin 4, J_r r * U_r r)

theorem fivePointRefAvg_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fivePointRefAvg f = (1 / 12 : ℝ) * ((∑ r : Fin 4, f (refVertex r)) + 8 * f 0) := by rfl
theorem mcvCenterFromVIA_def (J_c : ℝ) (J_r : Fin 4 → ℝ) (U_avg : ℝ) (U_r : Fin 4 → ℝ) :
    mcvCenterFromVIA J_c J_r U_avg U_r =
      (1 / (8 * J_c)) * (12 * J_c * U_avg - ∑ r : Fin 4, J_r r * U_r r) := by rfl

private lemma fivePointRefAvg_monomial {a b : ℕ} (hab : a + b ≤ 3) :
    fivePointRefAvg (fun ξ ↦ (ξ 0) ^ a * (ξ 1) ^ b) =
      (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, ξ ^ a * η ^ b := by
  have hint : ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, ξ ^ a * η ^ b =
      ((1 - (-1 : ℝ) ^ (a + 1)) / (a + 1 : ℝ)) * ((1 - (-1 : ℝ) ^ (b + 1)) / (b + 1 : ℝ)) := by
    simp_rw [intervalIntegral.integral_const_mul, integral_neg_one_one_pow,
      intervalIntegral.integral_mul_const, integral_neg_one_one_pow]
  rw [hint, fivePointRefAvg_def]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | exact absurd hab (by omega) |
      (simp only [Fin.sum_univ_four, PiLp.zero_apply, refVertex_zero_0, refVertex_zero_1,
        refVertex_one_0, refVertex_one_1, refVertex_two_0, refVertex_two_1,
        refVertex_three_0, refVertex_three_1]; norm_num)

/-- Exactness of `fivePointRefAvg` for every bivariate polynomial `p : MvPolynomial (Fin 2) ℝ`
of total degree at most `3`. -/
theorem fivePointRefAvg_eq_avg_integral_of_totalDegree_le_three
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ 3) :
    fivePointRefAvg (fun ξ ↦ MvPolynomial.eval ξ.ofLp p) =
      (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, MvPolynomial.eval ![ξ, η] p := by
  have heval : ∀ (x : Fin 2 → ℝ), MvPolynomial.eval x p =
      ∑ d ∈ p.support, p.coeff d * (x 0 ^ d 0 * x 1 ^ d 1) := fun x ↦ by
    conv_lhs => rw [p.as_sum]; rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  have hdeg : ∀ d ∈ p.support, d 0 + d 1 ≤ 3 := fun d hd ↦ by
    have hsum : d.sum (fun _ e ↦ e) ≤ p.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hsum; omega
  have hlhs : fivePointRefAvg (fun ξ ↦ MvPolynomial.eval ξ.ofLp p) =
      ∑ d ∈ p.support, p.coeff d * fivePointRefAvg (fun ξ ↦ (ξ 0) ^ d 0 * (ξ 1) ^ d 1) := by
    simp_rw [fivePointRefAvg_def, heval]; rw [Finset.sum_comm]
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; simp_rw [← Finset.mul_sum, h00, h01]; ring
  have heval_eta : ∀ ξ η : ℝ, MvPolynomial.eval ![ξ, η] p =
      ∑ d ∈ p.support, p.coeff d * (ξ ^ d 0 * η ^ d 1) := fun ξ η ↦ by
    rw [heval]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrhs : (1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, MvPolynomial.eval ![ξ, η] p =
      ∑ d ∈ p.support, p.coeff d *
        ((1 / 4 : ℝ) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, ξ ^ d 0 * η ^ d 1) := by
    have hinner : ∀ ξ : ℝ, ∫ η in (-1 : ℝ)..1, MvPolynomial.eval ![ξ, η] p =
        ∑ d ∈ p.support, p.coeff d * (ξ ^ d 0 * ∫ η in (-1 : ℝ)..1, η ^ d 1) := fun ξ ↦ by
      simp_rw [heval_eta]; rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp_rw [← mul_assoc]; rw [intervalIntegral.integral_const_mul]
      · exact fun d _ ↦
          (((continuous_pow (d 1)).const_mul _).const_mul _).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_congr fun ξ _ ↦ hinner ξ, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      have houter : ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, ξ ^ d 0 * η ^ d 1 =
          (∫ ξ in (-1 : ℝ)..1, ξ ^ d 0) * ∫ η in (-1 : ℝ)..1, η ^ d 1 := by
        simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, houter]; ring
    · exact fun d _ ↦ (((continuous_pow (d 0)).mul_const _).const_mul _).intervalIntegrable (-1) 1
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [fivePointRefAvg_monomial (hdeg d hd)]

/-- Algebraic representation of `isoJacobianDet c` as a degree-$\le 1$ polynomial. -/
def isoJacobianDetPoly (c : QuadCell) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (isoJacobianDet c 0) + MvPolynomial.C (isoJacobianDet c (WithLp.toLp 2 ![1, 0]) -
    isoJacobianDet c 0) * MvPolynomial.X 0 + MvPolynomial.C (isoJacobianDet c
      (WithLp.toLp 2 ![0, 1]) - isoJacobianDet c 0) * MvPolynomial.X 1
/-- `isoJacobianDetPoly c` has total degree at most `1`. -/
theorem totalDegree_isoJacobianDetPoly_le_one (c : QuadCell) :
    (isoJacobianDetPoly c).totalDegree ≤ 1 := by
  have hC : ∀ a b : ℝ, (MvPolynomial.C a - MvPolynomial.C b : MvPolynomial (Fin 2) ℝ).totalDegree =
      0 := fun a b ↦ by rw [← map_sub, MvPolynomial.totalDegree_C]
  rw [isoJacobianDetPoly]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (by simp) (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hC])))
  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hC])
@[simp] theorem eval_isoJacobianDetPoly (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval ξ.ofLp (isoJacobianDetPoly c) = isoJacobianDet c ξ := by
  simp only [isoJacobianDetPoly, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact (isoJacobianDet_eq_affine c ξ).symm

/-- Exact round-trip VIA-to-center recovery (eq. 481): for any polynomial `U` of total degree
at most `2` on $\Omega$ and any `QuadCell c` with `isoJacobianDet c 0 ≠ 0`, setting
`U_avg = (1 / (4 * J_c)) * ∫∫ U * J` recovers `U 0` identically. -/
theorem mcvCenterFromVIA_integral_recovery (c : QuadCell) (hc : isoJacobianDet c 0 ≠ 0)
    {U : MvPolynomial (Fin 2) ℝ} (hU : U.totalDegree ≤ 2) :
    let J_c := isoJacobianDet c 0
    let J_r := fun r : Fin 4 ↦ isoJacobianDet c (refVertex r)
    let U_avg := (1 / (4 * J_c)) * ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
      MvPolynomial.eval ![ξ, η] U * isoJacobianDet c (WithLp.toLp 2 ![ξ, η])
    mcvCenterFromVIA J_c J_r U_avg (fun r ↦ MvPolynomial.eval (refVertex r).ofLp U) =
      MvPolynomial.eval 0 U := by
  intro J_c J_r U_avg
  have hdeg : (U * isoJacobianDetPoly c).totalDegree ≤ 3 := by
    have h := MvPolynomial.totalDegree_mul U (isoJacobianDetPoly c)
    have hJ := totalDegree_isoJacobianDetPoly_le_one c; omega
  have hquad := fivePointRefAvg_eq_avg_integral_of_totalDegree_le_three hdeg
  rw [show (fivePointRefAvg fun ξ ↦ MvPolynomial.eval ξ.ofLp (U * isoJacobianDetPoly c)) =
      fivePointRefAvg fun ξ ↦ MvPolynomial.eval ξ.ofLp U * isoJacobianDet c ξ by
      simp only [fivePointRefAvg_def, map_mul, eval_isoJacobianDetPoly],
    show (∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        MvPolynomial.eval ![ξ, η] (U * isoJacobianDetPoly c)) =
      ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        MvPolynomial.eval ![ξ, η] U * isoJacobianDet c (WithLp.toLp 2 ![ξ, η]) from
      intervalIntegral.integral_congr fun ξ _ ↦ intervalIntegral.integral_congr fun η _ ↦ by
        rw [map_mul]; exact congrArg _ (eval_isoJacobianDetPoly c (WithLp.toLp 2 ![ξ, η]))] at hquad
  have hUavg : U_avg = (1 / J_c) *
      fivePointRefAvg (fun ξ ↦ MvPolynomial.eval ξ.ofLp U * isoJacobianDet c ξ) := by
    dsimp [U_avg]; rw [hquad]; ring
  rw [mcvCenterFromVIA_def, hUavg, fivePointRefAvg_def]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := rfl
  simp only [hzero, J_c, J_r]; simp_rw [mul_comm (MvPolynomial.eval (refVertex _).ofLp U)]
  field_simp [hc]; ring

/-! ### Section 4: Least-Squares Surface/TBV/Quadratic Gradients & Appendix C Derivatives -/

/-- General linear least-squares objective
$\sum_{k \in s} |u_0 + \langle g, x_k \rangle - v_k|^2$ (covering eqs. 488 and 1833). -/
def linearLSQObj {ι : Type*} (s : Finset ι) (pts : ι → EuclideanSpace ℝ (Fin 2))
    (vals : ι → ℝ) (u0 : ℝ) (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k ∈ s, (u0 + inner ℝ g (pts k) - vals k) ^ 2
/-- Surface gradient linear least-squares objective on $\{x^i_c, x^j_c, x^i_r, x^i_{r+1}\}$
(eq. 488). -/
def surfaceLinearLSQObj (x_ic x_jc x_ir x_ir1 : EuclideanSpace ℝ (Fin 2))
    (U_ic U_jc U_ir U_ir1 : ℝ) (u0 : ℝ) (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearLSQObj Finset.univ ![x_ic, x_jc, x_ir, x_ir1] ![U_ic, U_jc, U_ir, U_ir1] u0 g
/-- TBV linear reconstruction least-squares objective (eq. 1833). -/
def tbvLinearLSQObj {ι : Type*} (s : Finset ι) (x_b : ι → EuclideanSpace ℝ (Fin 2))
    (x_bi : EuclideanSpace ℝ (Fin 2)) (U_avg : ι → ℝ) (U_avgi : ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  linearLSQObj s (fun j ↦ x_b j - x_bi) U_avg U_avgi g

/-- Exact global minimization of `linearLSQObj` on affine data $v_k = a + \langle b, x_k \rangle$.
-/
theorem linearLSQObj_affine_min {ι : Type*} (s : Finset ι) (pts : ι → EuclideanSpace ℝ (Fin 2))
    (vals : ι → ℝ) {a : ℝ} {b : EuclideanSpace ℝ (Fin 2)}
    (haff : ∀ k ∈ s, vals k = a + inner ℝ b (pts k)) (u0 : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    linearLSQObj s pts vals a b = 0 ∧
      linearLSQObj s pts vals a b ≤ linearLSQObj s pts vals u0 g := by
  have hzero : linearLSQObj s pts vals a b = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [haff k hk, sub_self, sq, mul_zero]
  exact ⟨hzero, by rw [hzero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- Exact vanishing and global optimality of `tbvLinearLSQObj` on affine cell averages. -/
theorem tbvLinearLSQObj_affine_min {ι : Type*} (s : Finset ι)
    (x_b : ι → EuclideanSpace ℝ (Fin 2)) (x_bi : EuclideanSpace ℝ (Fin 2))
    (U_avg : ι → ℝ) (U_avgi : ℝ) {a : ℝ} {b : EuclideanSpace ℝ (Fin 2)}
    (hi : U_avgi = a + inner ℝ b x_bi) (haff : ∀ j ∈ s, U_avg j = a + inner ℝ b (x_b j))
    (g : EuclideanSpace ℝ (Fin 2)) :
    tbvLinearLSQObj s x_b x_bi U_avg U_avgi b = 0 ∧
      tbvLinearLSQObj s x_b x_bi U_avg U_avgi b ≤ tbvLinearLSQObj s x_b x_bi U_avg U_avgi g := by
  have hzero : tbvLinearLSQObj s x_b x_bi U_avg U_avgi b = 0 := by
    rw [tbvLinearLSQObj, linearLSQObj]
    refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [hi, haff j hj, inner_sub_right]; ring
  exact ⟨hzero, by rw [hzero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- Appendix C quadratic Taylor gradient least-squares objective (eq. 2817):
$\sum_{j \in s} \| g + H (x^j_c - x_r) - \mathrm{grad}_j \|^2$. -/
def quadTaylorLSQObj {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (grad_j : ι → EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2)) (H : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ j ∈ s, ‖g + WithLp.toLp 2 (H.mulVec (x_c j - x_r).ofLp) - grad_j j‖ ^ 2
/-- Quadratic Taylor polynomial centered at $x_r$:
$q_0 + \langle g_0, x - x_r \rangle + \frac{1}{2}\langle x - x_r, H_0 (x - x_r) \rangle$. -/
def quadTaylorFun (q0 : ℝ) (g0 : EuclideanSpace ℝ (Fin 2)) (H0 : Matrix (Fin 2) (Fin 2) ℝ)
    (x_r x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q0 + inner ℝ g0 (x - x_r) +
    (1 / 2 : ℝ) * inner ℝ (x - x_r) (WithLp.toLp 2 (H0.mulVec (x - x_r).ofLp))

/-- Fréchet derivative of `quadTaylorFun` at `x` when `H0` is symmetric (`H0.IsSymm`). -/
theorem hasFDerivAt_quadTaylorFun (q0 : ℝ) (g0 : EuclideanSpace ℝ (Fin 2))
    {H0 : Matrix (Fin 2) (Fin 2) ℝ} (hH0 : H0.IsSymm) (x_r x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadTaylorFun q0 g0 H0 x_r)
      (innerSL ℝ (g0 + WithLp.toLp 2 (H0.mulVec (x - x_r).ofLp))) x := by
  have hd0 := (hasFDerivAt_coord 0 x).sub_const (x_r 0)
  have hd1 := (hasFDerivAt_coord 1 x).sub_const (x_r 1)
  rw [show quadTaylorFun q0 g0 H0 x_r = fun y ↦ q0 + (g0 0 * (y 0 - x_r 0) + g0 1 * (y 1 - x_r 1)) +
      (1 / 2 : ℝ) * (H0 0 0 * (y 0 - x_r 0) * (y 0 - x_r 0) +
        (H0 0 1 + H0 1 0) * (y 0 - x_r 0) * (y 1 - x_r 1) +
        H0 1 1 * (y 1 - x_r 1) * (y 1 - x_r 1)) from funext fun y ↦ by
    simp only [quadTaylorFun, inner_e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.sub_apply]
    ring]
  have hlin := ((hd0.const_mul (g0 0)).add (hd1.const_mul (g0 1))).const_add q0
  have hq := (((hd0.const_mul (H0 0 0)).mul hd0).add
    ((hd0.const_mul (H0 0 1 + H0 1 0)).mul hd1)).add ((hd1.const_mul (H0 1 1)).mul hd1)
  convert hlin.add (hq.const_mul (1 / 2 : ℝ)) using 1
  have hsymm : H0 1 0 = H0 0 1 := congrFun (congrFun hH0 0) 1
  ext v; simp only [innerSL_apply_apply, inner_e2, add_apply, smul_apply, coordCLM_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsymm]
  ring
/-- Exact global minimization of `quadTaylorLSQObj` on quadratic Taylor gradient data. -/
theorem quadTaylorLSQObj_quadratic_min {ι : Type*} (s : Finset ι)
    (x_c : ι → EuclideanSpace ℝ (Fin 2)) (x_r : EuclideanSpace ℝ (Fin 2))
    (grad_j : ι → EuclideanSpace ℝ (Fin 2)) {g0 : EuclideanSpace ℝ (Fin 2)}
    {H0 : Matrix (Fin 2) (Fin 2) ℝ}
    (hquad : ∀ j ∈ s, grad_j j = g0 + WithLp.toLp 2 (H0.mulVec (x_c j - x_r).ofLp))
    (g : EuclideanSpace ℝ (Fin 2)) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    quadTaylorLSQObj s x_c x_r grad_j g0 H0 = 0 ∧
      quadTaylorLSQObj s x_c x_r grad_j g0 H0 ≤ quadTaylorLSQObj s x_c x_r grad_j g H := by
  have hzero : quadTaylorLSQObj s x_c x_r grad_j g0 H0 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hquad j hj, sub_self, norm_zero, sq, mul_zero]
  exact ⟨hzero, by rw [hzero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-- Left $x$-neighborhood $\mathcal{N}_{x,L}(x_r)$ (eq. 2843). -/
def xLeftNeighbors {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) : Finset ι := s.filter (fun j ↦ (x_c j - x_r) 0 < 0)
/-- Right $x$-neighborhood $\mathcal{N}_{x,R}(x_r)$ (eq. 2844). -/
def xRightNeighbors {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) : Finset ι := s.filter (fun j ↦ 0 < (x_c j - x_r) 0)
/-- Lower $y$-neighborhood $\mathcal{N}_{y,L}(x_r)$ (eq. 2866). -/
def yLeftNeighbors {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) : Finset ι := s.filter (fun j ↦ (x_c j - x_r) 1 < 0)
/-- Upper $y$-neighborhood $\mathcal{N}_{y,R}(x_r)$ (eq. 2867). -/
def yRightNeighbors {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) : Finset ι := s.filter (fun j ↦ 0 < (x_c j - x_r) 1)

/-- Appendix C left one-sided $x$-derivative $\hat{\varphi}_{x,L}$ (eq. 2828). -/
def oneSidedDerivXLeft {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (ux_j : ι → ℝ) : ℝ :=
  (∑ j ∈ xLeftNeighbors s x_c x_r, ux_j j * (x_c j - x_r) 0) /
    ∑ j ∈ xLeftNeighbors s x_c x_r, (x_c j - x_r) 0
/-- Appendix C right one-sided $x$-derivative $\hat{\varphi}_{x,R}$ (eq. 2834). -/
def oneSidedDerivXRight {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (ux_j : ι → ℝ) : ℝ :=
  (∑ j ∈ xRightNeighbors s x_c x_r, ux_j j * (x_c j - x_r) 0) /
    ∑ j ∈ xRightNeighbors s x_c x_r, (x_c j - x_r) 0
/-- Appendix C lower one-sided $y$-derivative $\hat{\varphi}_{y,L}$ (eq. 2851). -/
def oneSidedDerivYLeft {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (uy_j : ι → ℝ) : ℝ :=
  (∑ j ∈ yLeftNeighbors s x_c x_r, uy_j j * (x_c j - x_r) 1) /
    ∑ j ∈ yLeftNeighbors s x_c x_r, (x_c j - x_r) 1
/-- Appendix C upper one-sided $y$-derivative $\hat{\varphi}_{y,R}$ (eq. 2857). -/
def oneSidedDerivYRight {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (uy_j : ι → ℝ) : ℝ :=
  (∑ j ∈ yRightNeighbors s x_c x_r, uy_j j * (x_c j - x_r) 1) /
    ∑ j ∈ yRightNeighbors s x_c x_r, (x_c j - x_r) 1

theorem sum_xLeftNeighbors_lt_zero {ι : Type*} {s : Finset ι} {x_c : ι → EuclideanSpace ℝ (Fin 2)}
    {x_r : EuclideanSpace ℝ (Fin 2)} (hne : (xLeftNeighbors s x_c x_r).Nonempty) :
    ∑ j ∈ xLeftNeighbors s x_c x_r, (x_c j - x_r) 0 < 0 := neg_pos.mp (by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_pos (fun _ hj ↦ neg_pos.mpr (Finset.mem_filter.mp hj).2) hne)
theorem sum_xRightNeighbors_pos {ι : Type*} {s : Finset ι} {x_c : ι → EuclideanSpace ℝ (Fin 2)}
    {x_r : EuclideanSpace ℝ (Fin 2)} (hne : (xRightNeighbors s x_c x_r).Nonempty) :
    0 < ∑ j ∈ xRightNeighbors s x_c x_r, (x_c j - x_r) 0 :=
  Finset.sum_pos (fun _ hj ↦ (Finset.mem_filter.mp hj).2) hne
theorem sum_yLeftNeighbors_lt_zero {ι : Type*} {s : Finset ι} {x_c : ι → EuclideanSpace ℝ (Fin 2)}
    {x_r : EuclideanSpace ℝ (Fin 2)} (hne : (yLeftNeighbors s x_c x_r).Nonempty) :
    ∑ j ∈ yLeftNeighbors s x_c x_r, (x_c j - x_r) 1 < 0 := neg_pos.mp (by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_pos (fun _ hj ↦ neg_pos.mpr (Finset.mem_filter.mp hj).2) hne)
theorem sum_yRightNeighbors_pos {ι : Type*} {s : Finset ι} {x_c : ι → EuclideanSpace ℝ (Fin 2)}
    {x_r : EuclideanSpace ℝ (Fin 2)} (hne : (yRightNeighbors s x_c x_r).Nonempty) :
    0 < ∑ j ∈ yRightNeighbors s x_c x_r, (x_c j - x_r) 1 :=
  Finset.sum_pos (fun _ hj ↦ (Finset.mem_filter.mp hj).2) hne

/-- Constant-gradient reproduction for `oneSidedDerivXLeft` with nonzero-denominator guard. -/
theorem oneSidedDerivXLeft_const {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (ux_j : ι → ℝ) {c : ℝ}
    (hden : ∑ j ∈ xLeftNeighbors s x_c x_r, (x_c j - x_r) 0 ≠ 0)
    (hc : ∀ j ∈ xLeftNeighbors s x_c x_r, ux_j j = c) :
    oneSidedDerivXLeft s x_c x_r ux_j = c := finset_sum_div_self_const _ _ _ c hden hc
/-- Constant-gradient reproduction for `oneSidedDerivXRight` with nonzero-denominator guard. -/
theorem oneSidedDerivXRight_const {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (ux_j : ι → ℝ) {c : ℝ}
    (hden : ∑ j ∈ xRightNeighbors s x_c x_r, (x_c j - x_r) 0 ≠ 0)
    (hc : ∀ j ∈ xRightNeighbors s x_c x_r, ux_j j = c) :
    oneSidedDerivXRight s x_c x_r ux_j = c := finset_sum_div_self_const _ _ _ c hden hc
/-- Constant-gradient reproduction for `oneSidedDerivYLeft` with nonzero-denominator guard. -/
theorem oneSidedDerivYLeft_const {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (uy_j : ι → ℝ) {c : ℝ}
    (hden : ∑ j ∈ yLeftNeighbors s x_c x_r, (x_c j - x_r) 1 ≠ 0)
    (hc : ∀ j ∈ yLeftNeighbors s x_c x_r, uy_j j = c) :
    oneSidedDerivYLeft s x_c x_r uy_j = c := finset_sum_div_self_const _ _ _ c hden hc
/-- Constant-gradient reproduction for `oneSidedDerivYRight` with nonzero-denominator guard. -/
theorem oneSidedDerivYRight_const {ι : Type*} (s : Finset ι) (x_c : ι → EuclideanSpace ℝ (Fin 2))
    (x_r : EuclideanSpace ℝ (Fin 2)) (uy_j : ι → ℝ) {c : ℝ}
    (hden : ∑ j ∈ yRightNeighbors s x_c x_r, (x_c j - x_r) 1 ≠ 0)
    (hc : ∀ j ∈ yRightNeighbors s x_c x_r, uy_j j = c) :
    oneSidedDerivYRight s x_c x_r uy_j = c := finset_sum_div_self_const _ _ _ c hden hc

/-- Non-vacuity witness on a 4-cell stencil around `0` for constant gradients `(gx, gy)`. -/
theorem oneSidedDeriv_starStencil_witness (gx gy : ℝ) :
    let centers : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, -1],
      WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, 1]]
    oneSidedDerivXLeft Finset.univ centers 0 (fun _ ↦ gx) = gx ∧
      oneSidedDerivXRight Finset.univ centers 0 (fun _ ↦ gx) = gx ∧
      oneSidedDerivYLeft Finset.univ centers 0 (fun _ ↦ gy) = gy ∧
      oneSidedDerivYRight Finset.univ centers 0 (fun _ ↦ gy) = gy := by
  intro centers
  exact ⟨oneSidedDerivXLeft_const _ _ _ _ (sum_xLeftNeighbors_lt_zero
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [centers]⟩⟩).ne (fun _ _ ↦ rfl),
    oneSidedDerivXRight_const _ _ _ _ (sum_xRightNeighbors_pos
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp [centers]⟩⟩).ne' (fun _ _ ↦ rfl),
    oneSidedDerivYLeft_const _ _ _ _ (sum_yLeftNeighbors_lt_zero
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [centers]⟩⟩).ne (fun _ _ ↦ rfl),
    oneSidedDerivYRight_const _ _ _ _ (sum_yRightNeighbors_pos
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by simp [centers]⟩⟩).ne' (fun _ _ ↦ rfl)⟩

end IsoparametricMCV

end Papers.arxiv_2605_04660

end
