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

public import Papers.arxiv_2605_04660.EulerGoverning
public import Papers.arxiv_2605_04660.IsoparametricReconstruction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Pullback Edge Derivatives, Center Formulas, and Moving-Frame Spectral Radii

Formalization of the 5-point VIA equivalence, isoparametric pullback edge and center derivative
formulas, and moving-frame 2D Euler spectral radii from Sections 3.2 and 3.4 of Xiaoteng Zhang,
Xun Wang, Zhijun Shen, and Chao Yang, *A third-order multi-moment cell-centered Lagrangian scheme
for hydrodynamics with an accurate 2D nodal solver* (`main.tex`).

## Main declarations

- **Sec. 3.2 (5-point VIA & pullback derivatives)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.fivePointVIA`,
  `Papers.arxiv_2605_04660.LagrangianMCV.fivePointVIA_mcvCenterFromVIA`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvCenterFromVIA_fivePointVIA`,
  `Papers.arxiv_2605_04660.LagrangianMCV.fivePointVIA_eq_iff`,
  `Papers.arxiv_2605_04660.LagrangianMCV.fivePointVIA_eq_fivePointRefAvg`,
  `Papers.arxiv_2605_04660.LagrangianMCV.refEdgeMidpoint`,
  `Papers.arxiv_2605_04660.LagrangianMCV.refQuadCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isPositiveQuad_refQuadCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isoMap_refEdgeMidpoint`,
  `Papers.arxiv_2605_04660.LagrangianMCV.isoMap_refQuadCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.pullbackField`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hasFDerivAt_pullbackField`,
  `Papers.arxiv_2605_04660.LagrangianMCV.refPullbackDerivXi`,
  `Papers.arxiv_2605_04660.LagrangianMCV.refPullbackDerivEta`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvCenterFirstDeriv`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvCenterSecondDeriv`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvCenterFirstDeriv_p2`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvCenterSecondDeriv_p2`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvReconstruct_centerDeriv_p2`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvCenterFirstDeriv_affine`.
- **Sec. 3.4 (Moving-frame spectral radii)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingSpectralRadius`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingSpectralRadius_nonneg`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingSpectralRadius_pos`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingSpectralRadius_eq_sup_abs_eigenvalues`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eigenvalue_mem_eulerMovingEigenvalues`,
  `Papers.arxiv_2605_04660.LagrangianMCV.abs_eigenvalue_le_eulerMovingSpectralRadius`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingFluxJacobian_single_zero`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingFluxJacobian_single_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingSpectralRadius_single_zero`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eulerMovingSpectralRadius_single_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.abs_eigenvalue_le_eulerMovingSpectralRadius_x`,
  `Papers.arxiv_2605_04660.LagrangianMCV.abs_eigenvalue_le_eulerMovingSpectralRadius_y`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (lines 475–515);
  - Section 3.4 (lines 614–633).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Filter
open scoped Matrix

private abbrev euclCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma q2Eval_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (coeff : Fin 3 → Fin 3 → E) (ξ : EuclideanSpace ℝ (Fin 2)) :
    IsoparametricMCV.q2Eval coeff ξ =
      ∑ i : Fin 3, ∑ j : Fin 3, ((ξ 0) ^ (i : ℕ) * (ξ 1) ^ (j : ℕ)) • coeff i j := by rfl

/-! ### 1. Section 3.2: 5-Point VIA Equivalence, Pullback Edge & Center Derivatives -/

/-- Five-point quadrature formula for the volume-integrated average (VIA) on a quadrilateral
cell: `U_avg = (1 / (12 * J_c)) * (∑ r, J_r r * U_r r + 8 * J_c * U_c)`. -/
def fivePointVIA (J_c : ℝ) (J_r U_r : Fin 4 → ℝ) (U_c : ℝ) : ℝ :=
  (1 / (12 * J_c)) * (∑ r : Fin 4, J_r r * U_r r + 8 * J_c * U_c)
theorem fivePointVIA_def (J_c : ℝ) (J_r U_r : Fin 4 → ℝ) (U_c : ℝ) :
    fivePointVIA J_c J_r U_r U_c =
      (1 / (12 * J_c)) * (∑ r : Fin 4, J_r r * U_r r + 8 * J_c * U_c) := by rfl

/-- Exact algebraic round-trip from `fivePointVIA` back to `U_c` via
`IsoparametricMCV.mcvCenterFromVIA` when `J_c ≠ 0`. -/
theorem fivePointVIA_mcvCenterFromVIA {J_c : ℝ} (hJ : J_c ≠ 0) (J_r U_r : Fin 4 → ℝ)
    (U_c : ℝ) :
    IsoparametricMCV.mcvCenterFromVIA J_c J_r (fivePointVIA J_c J_r U_r U_c) U_r = U_c := by
  rw [IsoparametricMCV.mcvCenterFromVIA_def, fivePointVIA_def]; field_simp [hJ]; ring

/-- Exact algebraic round-trip from `IsoparametricMCV.mcvCenterFromVIA` back to `U_avg` via
`fivePointVIA` when `J_c ≠ 0`. -/
theorem mcvCenterFromVIA_fivePointVIA {J_c : ℝ} (hJ : J_c ≠ 0) (J_r U_r : Fin 4 → ℝ)
    (U_avg : ℝ) :
    fivePointVIA J_c J_r U_r (IsoparametricMCV.mcvCenterFromVIA J_c J_r U_avg U_r) = U_avg := by
  rw [fivePointVIA_def, IsoparametricMCV.mcvCenterFromVIA_def]; field_simp [hJ]; ring

/-- Algebraic equivalence between the forward five-point VIA formula and the inverse center-value
recovery formula when `J_c ≠ 0`. -/
theorem fivePointVIA_eq_iff {J_c : ℝ} (hJ : J_c ≠ 0) (J_r U_r : Fin 4 → ℝ) (U_avg U_c : ℝ) :
    U_avg = fivePointVIA J_c J_r U_r U_c ↔
      U_c = IsoparametricMCV.mcvCenterFromVIA J_c J_r U_avg U_r :=
  ⟨fun h ↦ h ▸ (fivePointVIA_mcvCenterFromVIA hJ J_r U_r U_c).symm,
   fun h ↦ h ▸ (mcvCenterFromVIA_fivePointVIA hJ J_r U_r U_avg).symm⟩

/-- Bridge between `fivePointVIA` and `IsoparametricMCV.fivePointRefAvg` applied to the
Jacobian-weighted pullback `ξ ↦ U ξ * isoJacobianDet c ξ`. -/
theorem fivePointVIA_eq_fivePointRefAvg (c : IsoparametricMCV.QuadCell)
    (hc : IsoparametricMCV.isoJacobianDet c 0 ≠ 0) (U : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fivePointVIA (IsoparametricMCV.isoJacobianDet c 0)
        (fun r ↦ IsoparametricMCV.isoJacobianDet c (IsoparametricMCV.refVertex r))
        (fun r ↦ U (IsoparametricMCV.refVertex r)) (U 0) =
      (1 / IsoparametricMCV.isoJacobianDet c 0) *
        IsoparametricMCV.fivePointRefAvg
          (fun ξ ↦ U ξ * IsoparametricMCV.isoJacobianDet c ξ) := by
  rw [fivePointVIA_def, IsoparametricMCV.fivePointRefAvg_def]
  simp_rw [mul_comm (IsoparametricMCV.isoJacobianDet c (IsoparametricMCV.refVertex _))]
  field_simp [hc]

/-- Reference edge midpoint `(1 / 2) • (refVertex r + refVertex (r + 1))` on `[-1, 1]^2`
(0-based ordering: `0 = (0,-1)` bottom, `1 = (1,0)` right, `2 = (0,1)` top, `3 = (-1,0)` left). -/
def refEdgeMidpoint (r : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (IsoparametricMCV.refVertex r + IsoparametricMCV.refVertex (r + 1))
theorem refEdgeMidpoint_def (r : Fin 4) :
    refEdgeMidpoint r =
      (1 / 2 : ℝ) • (IsoparametricMCV.refVertex r + IsoparametricMCV.refVertex (r + 1)) := by rfl
@[simp, grind =] theorem refEdgeMidpoint_zero_0 : refEdgeMidpoint 0 0 = 0 := by
  simp [refEdgeMidpoint_def]
@[simp, grind =] theorem refEdgeMidpoint_zero_1 : refEdgeMidpoint 0 1 = -1 := by
  simp [refEdgeMidpoint_def]; norm_num
@[simp, grind =] theorem refEdgeMidpoint_one_0 : refEdgeMidpoint 1 0 = 1 := by
  simp [refEdgeMidpoint_def]; norm_num
@[simp, grind =] theorem refEdgeMidpoint_one_1 : refEdgeMidpoint 1 1 = 0 := by
  simp [refEdgeMidpoint_def]
@[simp, grind =] theorem refEdgeMidpoint_two_0 : refEdgeMidpoint 2 0 = 0 := by
  simp [refEdgeMidpoint_def]
@[simp, grind =] theorem refEdgeMidpoint_two_1 : refEdgeMidpoint 2 1 = 1 := by
  simp [refEdgeMidpoint_def]; norm_num
@[simp, grind =] theorem refEdgeMidpoint_three_0 : refEdgeMidpoint 3 0 = -1 := by
  simp [refEdgeMidpoint_def]; norm_num
@[simp, grind =] theorem refEdgeMidpoint_three_1 : refEdgeMidpoint 3 1 = 0 := by
  simp [refEdgeMidpoint_def]

/-- Vector coordinates of `refEdgeMidpoint r` for `r = 0, 1, 2, 3`. -/
theorem refEdgeMidpoint_zero : refEdgeMidpoint 0 = WithLp.toLp 2 ![0, -1] := by
  ext i; fin_cases i <;> simp
theorem refEdgeMidpoint_one : refEdgeMidpoint 1 = WithLp.toLp 2 ![1, 0] := by
  ext i; fin_cases i <;> simp
theorem refEdgeMidpoint_two : refEdgeMidpoint 2 = WithLp.toLp 2 ![0, 1] := by
  ext i; fin_cases i <;> simp
theorem refEdgeMidpoint_three : refEdgeMidpoint 3 = WithLp.toLp 2 ![-1, 0] := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem isoMap_refEdgeMidpoint (c : IsoparametricMCV.QuadCell) (r : Fin 4) :
    IsoparametricMCV.isoMap c (refEdgeMidpoint r) = c.midpointPolygon ℝ r := by
  rw [refEdgeMidpoint_def, IsoparametricMCV.isoMap_edgeMidpoint]

/-- The reference square `[-1, 1]^2` viewed as a `QuadCell`. -/
def refQuadCell : IsoparametricMCV.QuadCell := ⟨IsoparametricMCV.refVertex⟩
theorem refQuadCell_def : refQuadCell = ⟨IsoparametricMCV.refVertex⟩ := by rfl

/-- `refQuadCell` is a positive quadrilateral with signed area `4`. -/
theorem isPositiveQuad_refQuadCell : IsoparametricMCV.IsPositiveQuad refQuadCell := by
  rw [IsoparametricMCV.isPositiveQuad_iff]
  refine ⟨?_, fun r ↦ ?_⟩
  · simp only [IsoparametricMCV.quadCell_signedArea_eq, refQuadCell_def, Fin.sum_univ_four]
    norm_num
  · rw [IsoparametricMCV.quadCell_edgeLength_eq, IsoparametricMCV.quadCell_edgeVec_eq,
      refQuadCell_def, norm_pos_iff]
    intro h; fin_cases r
    · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h; simp at h0
    · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h; simp at h1
    · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h; simp at h0; linarith
    · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h; simp at h1; linarith

@[simp, grind =] theorem isoMap_refQuadCell (ξ : EuclideanSpace ℝ (Fin 2)) :
    IsoparametricMCV.isoMap refQuadCell ξ = ξ := by
  rw [IsoparametricMCV.isoMap_def, refQuadCell_def]
  ext i; fin_cases i <;> · simp [Fin.sum_univ_four, IsoparametricMCV.isoShape_def]; ring

/-- Pullback of a physical-space field `f` to the reference square `[-1, 1]^2` via `isoMap c`. -/
def pullbackField {F : Type*} (c : IsoparametricMCV.QuadCell)
    (f : EuclideanSpace ℝ (Fin 2) → F) : EuclideanSpace ℝ (Fin 2) → F :=
  f ∘ IsoparametricMCV.isoMap c
theorem pullbackField_def {F : Type*} (c : IsoparametricMCV.QuadCell)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    pullbackField c f = f ∘ IsoparametricMCV.isoMap c := by rfl
@[simp, grind =] theorem pullbackField_apply {F : Type*} (c : IsoparametricMCV.QuadCell)
    (f : EuclideanSpace ℝ (Fin 2) → F) (ξ : EuclideanSpace ℝ (Fin 2)) :
    pullbackField c f ξ = f (IsoparametricMCV.isoMap c ξ) := by rfl
@[simp, grind =] theorem pullbackField_refQuadCell {F : Type*}
    (f : EuclideanSpace ℝ (Fin 2) → F) : pullbackField refQuadCell f = f := by ext ξ; simp

/-- Chain rule for `pullbackField c f` using `IsoparametricMCV.hasFDerivAt_isoMap`. -/
theorem hasFDerivAt_pullbackField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : IsoparametricMCV.QuadCell) {f : EuclideanSpace ℝ (Fin 2) → F}
    {f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] F} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' (IsoparametricMCV.isoMap c ξ)) :
    HasFDerivAt (pullbackField c f) (f'.comp (IsoparametricMCV.isoJacobianCLM c ξ)) ξ :=
  hf.comp ξ (IsoparametricMCV.hasFDerivAt_isoMap c ξ)

/-- Reference $\xi$-partial derivative `U^i_{\xi r}` of the pulled-back field at
`refEdgeMidpoint r`. -/
def refPullbackDerivXi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : IsoparametricMCV.QuadCell) (f : EuclideanSpace ℝ (Fin 2) → F) (r : Fin 4) : F :=
  fderiv ℝ (pullbackField c f) (refEdgeMidpoint r) (EuclideanSpace.single 0 1)

/-- Reference $\eta$-partial derivative `U^i_{\eta r}` of the pulled-back field at
`refEdgeMidpoint r`. -/
def refPullbackDerivEta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : IsoparametricMCV.QuadCell) (f : EuclideanSpace ℝ (Fin 2) → F) (r : Fin 4) : F :=
  fderiv ℝ (pullbackField c f) (refEdgeMidpoint r) (EuclideanSpace.single 1 1)
theorem refPullbackDerivXi_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : IsoparametricMCV.QuadCell) (f : EuclideanSpace ℝ (Fin 2) → F) (r : Fin 4) :
    refPullbackDerivXi c f r =
      fderiv ℝ (pullbackField c f) (refEdgeMidpoint r) (EuclideanSpace.single 0 1) := by rfl
theorem refPullbackDerivEta_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : IsoparametricMCV.QuadCell) (f : EuclideanSpace ℝ (Fin 2) → F) (r : Fin 4) :
    refPullbackDerivEta c f r =
      fderiv ℝ (pullbackField c f) (refEdgeMidpoint r) (EuclideanSpace.single 1 1) := by rfl

/-- Evaluation of `refPullbackDerivXi` via `HasFDerivAt` on the physical field at
`c.midpointPolygon ℝ r`. -/
theorem refPullbackDerivXi_eq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : IsoparametricMCV.QuadCell) {f : EuclideanSpace ℝ (Fin 2) → F}
    {f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] F} {r : Fin 4}
    (hf : HasFDerivAt f f' (c.midpointPolygon ℝ r)) :
    refPullbackDerivXi c f r = f' (IsoparametricMCV.isoJacobianCLM c
      (refEdgeMidpoint r) (EuclideanSpace.single 0 1)) := by
  rw [← isoMap_refEdgeMidpoint c r] at hf
  rw [refPullbackDerivXi_def, (hasFDerivAt_pullbackField c hf).fderiv]; rfl

/-- Evaluation of `refPullbackDerivEta` via `HasFDerivAt` on the physical field at
`c.midpointPolygon ℝ r`. -/
theorem refPullbackDerivEta_eq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : IsoparametricMCV.QuadCell) {f : EuclideanSpace ℝ (Fin 2) → F}
    {f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] F} {r : Fin 4}
    (hf : HasFDerivAt f f' (c.midpointPolygon ℝ r)) :
    refPullbackDerivEta c f r = f' (IsoparametricMCV.isoJacobianCLM c
      (refEdgeMidpoint r) (EuclideanSpace.single 1 1)) := by
  rw [← isoMap_refEdgeMidpoint c r] at hf
  rw [refPullbackDerivEta_def, (hasFDerivAt_pullbackField c hf).fderiv]; rfl

/-- Cell-center first derivative reconstruction `(U_ξ, U_η)` from the four edge-midpoint
derivatives (`(1 / 4) • ∑ r, U_{ξ,r}`, `(1 / 4) • ∑ r, U_{η,r}`). -/
def mcvCenterFirstDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) : E × E :=
  ((1 / 4 : ℝ) • ∑ r : Fin 4, U_xi r, (1 / 4 : ℝ) • ∑ r : Fin 4, U_eta r)

/-- Cell-center second derivative reconstruction `(U_{ξ^2}, U_{η^2})` using 0-based `Fin 4`
edge indexing (`0 = bottom η=-1`, `1 = right ξ=1`, `2 = top η=1`, `3 = left ξ=-1`):
`((1 / 2) • (U_{ξ,1} - U_{ξ,3}), (1 / 2) • (U_{η,2} - U_{η,0}))`. -/
def mcvCenterSecondDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) : E × E :=
  ((1 / 2 : ℝ) • (U_xi 1 - U_xi 3), (1 / 2 : ℝ) • (U_eta 2 - U_eta 0))
theorem mcvCenterFirstDeriv_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) :
    mcvCenterFirstDeriv U_xi U_eta =
      ((1 / 4 : ℝ) • ∑ r : Fin 4, U_xi r, (1 / 4 : ℝ) • ∑ r : Fin 4, U_eta r) := by rfl
theorem mcvCenterSecondDeriv_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) :
    mcvCenterSecondDeriv U_xi U_eta =
      ((1 / 2 : ℝ) • (U_xi 1 - U_xi 3), (1 / 2 : ℝ) • (U_eta 2 - U_eta 0)) := by rfl
@[simp, grind =] theorem mcvCenterFirstDeriv_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) :
    (mcvCenterFirstDeriv U_xi U_eta).1 = (1 / 4 : ℝ) • ∑ r : Fin 4, U_xi r := by rfl
@[simp, grind =] theorem mcvCenterFirstDeriv_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) :
    (mcvCenterFirstDeriv U_xi U_eta).2 = (1 / 4 : ℝ) • ∑ r : Fin 4, U_eta r := by rfl
@[simp, grind =] theorem mcvCenterSecondDeriv_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) :
    (mcvCenterSecondDeriv U_xi U_eta).1 = (1 / 2 : ℝ) • (U_xi 1 - U_xi 3) := by rfl
@[simp, grind =] theorem mcvCenterSecondDeriv_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_xi U_eta : Fin 4 → E) :
    (mcvCenterSecondDeriv U_xi U_eta).2 = (1 / 2 : ℝ) • (U_eta 2 - U_eta 0) := by rfl

private lemma hasFDerivAt_q2Eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (coeff : Fin 3 → Fin 3 → F) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (IsoparametricMCV.q2Eval coeff)
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((((i : ℕ) : ℝ) * ξ 0 ^ ((i : ℕ) - 1) * ξ 1 ^ (j : ℕ)) • euclCoordCLM 0 +
          ((ξ 0 ^ (i : ℕ) * ((j : ℕ) : ℝ) * ξ 1 ^ ((j : ℕ) - 1)) •
            euclCoordCLM 1)).smulRight (coeff i j)) ξ := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (euclCoordCLM 0) ξ :=
    PiLp.hasFDerivAt_apply 2 ξ 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (euclCoordCLM 1) ξ :=
    PiLp.hasFDerivAt_apply 2 ξ 1
  have hterm : ∀ i j : Fin 3,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ((y 0) ^ (i : ℕ) * (y 1) ^ (j : ℕ)) • coeff i j)
        (((((i : ℕ) : ℝ) * ξ 0 ^ ((i : ℕ) - 1) * ξ 1 ^ (j : ℕ)) • euclCoordCLM 0 +
          ((ξ 0 ^ (i : ℕ) * ((j : ℕ) : ℝ) * ξ 1 ^ ((j : ℕ) - 1)) •
            euclCoordCLM 1)).smulRight (coeff i j)) ξ := by
    intro i j
    have hxi := (hasDerivAt_pow (i : ℕ) (ξ 0)).comp_hasFDerivAt ξ h0
    have hyj := (hasDerivAt_pow (j : ℕ) (ξ 1)).comp_hasFDerivAt ξ h1
    refine ((hxi.mul hyj).smul_const (coeff i j)).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply, Function.comp_apply]; module
  have hfn := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ ↦ hterm i j
  exact hfn.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (q2Eval_eq coeff y).symm)

private lemma refPullbackDerivXi_refQuadCell_q2 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (coeff : Fin 3 → Fin 3 → F) (r : Fin 4) :
    refPullbackDerivXi refQuadCell (IsoparametricMCV.q2Eval coeff) r =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (((i : ℕ) : ℝ) * (refEdgeMidpoint r 0) ^ ((i : ℕ) - 1) *
          (refEdgeMidpoint r 1) ^ (j : ℕ)) • coeff i j := by
  rw [refPullbackDerivXi_def, pullbackField_refQuadCell, (hasFDerivAt_q2Eval coeff _).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul,
    PiLp.proj_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero]

private lemma refPullbackDerivEta_refQuadCell_q2 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (coeff : Fin 3 → Fin 3 → F) (r : Fin 4) :
    refPullbackDerivEta refQuadCell (IsoparametricMCV.q2Eval coeff) r =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((refEdgeMidpoint r 0) ^ (i : ℕ) * ((j : ℕ) : ℝ) *
          (refEdgeMidpoint r 1) ^ ((j : ℕ) - 1)) • coeff i j := by
  rw [refPullbackDerivEta_def, pullbackField_refQuadCell, (hasFDerivAt_q2Eval coeff _).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul,
    PiLp.proj_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    zero_add]

/-- Exact recovery of center first derivatives `(c 1 0, c 0 1)` by `mcvCenterFirstDeriv` on
all bivariate polynomials of total degree `≤ 2` (`coeff 1 2 = 0` and `coeff 2 1 = 0`). -/
theorem mcvCenterFirstDeriv_p2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (coeff : Fin 3 → Fin 3 → F) (h12 : coeff 1 2 = 0) (h21 : coeff 2 1 = 0) :
    mcvCenterFirstDeriv
      (refPullbackDerivXi refQuadCell (IsoparametricMCV.q2Eval coeff))
      (refPullbackDerivEta refQuadCell (IsoparametricMCV.q2Eval coeff)) =
      (coeff 1 0, coeff 0 1) := by
  ext1 <;> simp only [mcvCenterFirstDeriv_fst, mcvCenterFirstDeriv_snd,
    refPullbackDerivXi_refQuadCell_q2, refPullbackDerivEta_refQuadCell_q2,
    Fin.sum_univ_four, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  · simp [h12]; module
  · simp [h21]; module

/-- Exact recovery of center second derivatives `(2 • c 2 0, 2 • c 0 2)` by
`mcvCenterSecondDeriv` on all bivariate polynomials of total degree `≤ 2` (and all `Q_2`). -/
theorem mcvCenterSecondDeriv_p2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (coeff : Fin 3 → Fin 3 → F) :
    mcvCenterSecondDeriv
      (refPullbackDerivXi refQuadCell (IsoparametricMCV.q2Eval coeff))
      (refPullbackDerivEta refQuadCell (IsoparametricMCV.q2Eval coeff)) =
      ((2 : ℝ) • coeff 2 0, (2 : ℝ) • coeff 0 2) := by
  ext1 <;> simp only [mcvCenterSecondDeriv_fst, mcvCenterSecondDeriv_snd,
    refPullbackDerivXi_refQuadCell_q2, refPullbackDerivEta_refQuadCell_q2,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  · simp; module
  · simp; module

/-- Plugging the cell-center derivative formulas into `IsoparametricMCV.mcvReconstruct` exactly
reproduces every bivariate polynomial of total degree `≤ 2`. -/
theorem mcvReconstruct_centerDeriv_p2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (coeff : Fin 3 → Fin 3 → F) (h12 : coeff 1 2 = 0) (h21 : coeff 2 1 = 0)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    let d1 := mcvCenterFirstDeriv
      (refPullbackDerivXi refQuadCell (IsoparametricMCV.q2Eval coeff))
      (refPullbackDerivEta refQuadCell (IsoparametricMCV.q2Eval coeff))
    let d2 := mcvCenterSecondDeriv
      (refPullbackDerivXi refQuadCell (IsoparametricMCV.q2Eval coeff))
      (refPullbackDerivEta refQuadCell (IsoparametricMCV.q2Eval coeff))
    IsoparametricMCV.mcvReconstruct (IsoparametricMCV.q2Eval coeff 0)
      (fun r ↦ IsoparametricMCV.q2Eval coeff (IsoparametricMCV.refVertex r))
      d1.1 d1.2 d2.1 d2.2 ξ = IsoparametricMCV.q2Eval coeff ξ := by
  dsimp only; rw [mcvCenterFirstDeriv_p2 coeff h12 h21, mcvCenterSecondDeriv_p2 coeff]
  exact IsoparametricMCV.mcvReconstruct_q2Eval coeff ξ

/-- On any quadrilateral `c` and affine physical field `f`, `mcvCenterFirstDeriv` recovers the
exact pullback gradient at `0`. -/
theorem mcvCenterFirstDeriv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : IsoparametricMCV.QuadCell) (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] F) :
    mcvCenterFirstDeriv (refPullbackDerivXi c f) (refPullbackDerivEta c f) =
      (fderiv ℝ (pullbackField c f) 0 (EuclideanSpace.single 0 1),
       fderiv ℝ (pullbackField c f) 0 (EuclideanSpace.single 1 1)) := by
  have hiso_deriv : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (IsoparametricMCV.isoMap c)
        (∑ r : Fin 4,
          (((1 / 4 : ℝ) * IsoparametricMCV.refVertex r 0 *
              (1 + IsoparametricMCV.refVertex r 1 * ξ 1)) • euclCoordCLM 0 +
           ((1 / 4 : ℝ) * (1 + IsoparametricMCV.refVertex r 0 * ξ 0) *
              IsoparametricMCV.refVertex r 1) • euclCoordCLM 1).smulRight (c r)) ξ :=
    fun ξ ↦ (HasFDerivAt.fun_sum fun r _ ↦ by
      have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (euclCoordCLM 0) ξ :=
        PiLp.hasFDerivAt_apply 2 ξ 0
      have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (euclCoordCLM 1) ξ :=
        PiLp.hasFDerivAt_apply 2 ξ 1
      have h0 := (hc0.const_mul (IsoparametricMCV.refVertex r 0)).const_add 1
      have h1 := (hc1.const_mul (IsoparametricMCV.refVertex r 1)).const_add 1
      have hsh : HasFDerivAt (IsoparametricMCV.isoShape r)
          (((1 / 4 : ℝ) * IsoparametricMCV.refVertex r 0 *
              (1 + IsoparametricMCV.refVertex r 1 * ξ 1)) • euclCoordCLM 0 +
           ((1 / 4 : ℝ) * (1 + IsoparametricMCV.refVertex r 0 * ξ 0) *
              IsoparametricMCV.refVertex r 1) • euclCoordCLM 1) ξ := by
        refine ((h0.mul h1).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun η ↦ by
            simp only [IsoparametricMCV.isoShape_def, Pi.mul_apply]; ring) |>.congr_fderiv ?_
        ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
      exact hsh.smul_const (c r)).congr_of_eventuallyEq
        (Eventually.of_forall fun η ↦ IsoparametricMCV.isoMap_def c η)
  have hiso_eq : ∀ ξ e,
      IsoparametricMCV.isoJacobianCLM c ξ e =
        ∑ r : Fin 4,
          (((1 / 4 : ℝ) * IsoparametricMCV.refVertex r 0 *
              (1 + IsoparametricMCV.refVertex r 1 * ξ 1)) * e 0 +
           ((1 / 4 : ℝ) * (1 + IsoparametricMCV.refVertex r 0 * ξ 0) *
              IsoparametricMCV.refVertex r 1) * e 1) • c r := fun ξ e ↦ by
    have huniq := (IsoparametricMCV.hasFDerivAt_isoMap c ξ).unique (hiso_deriv ξ)
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ L e)
      huniq
    simpa only [sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
      smul_eq_mul, PiLp.proj_apply] using happ
  have hlin : ∀ ξ, f.linear (IsoparametricMCV.isoJacobianCLM c ξ (EuclideanSpace.single 0 1)) =
      f.linear (IsoparametricMCV.isoJacobianCLM c 0 (EuclideanSpace.single 0 1)) +
        ξ 1 • f.linear ((1 / 4 : ℝ) • (c 0 - c 1 + c 2 - c 3)) := fun ξ ↦ by
    have hvec : IsoparametricMCV.isoJacobianCLM c ξ (EuclideanSpace.single 0 1) =
        IsoparametricMCV.isoJacobianCLM c 0 (EuclideanSpace.single 0 1) +
          ξ 1 • ((1 / 4 : ℝ) • (c 0 - c 1 + c 2 - c 3)) := by
      simp only [hiso_eq, Fin.sum_univ_four, PiLp.zero_apply, PiLp.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, IsoparametricMCV.refVertex_zero_0,
        IsoparametricMCV.refVertex_zero_1, IsoparametricMCV.refVertex_one_0,
        IsoparametricMCV.refVertex_one_1, IsoparametricMCV.refVertex_two_0,
        IsoparametricMCV.refVertex_two_1, IsoparametricMCV.refVertex_three_0,
        IsoparametricMCV.refVertex_three_1]
      module
    rw [hvec, map_add, map_smul]
  have hlinE : ∀ ξ, f.linear (IsoparametricMCV.isoJacobianCLM c ξ (EuclideanSpace.single 1 1)) =
      f.linear (IsoparametricMCV.isoJacobianCLM c 0 (EuclideanSpace.single 1 1)) +
        ξ 0 • f.linear ((1 / 4 : ℝ) • (c 0 - c 1 + c 2 - c 3)) := fun ξ ↦ by
    have hvec : IsoparametricMCV.isoJacobianCLM c ξ (EuclideanSpace.single 1 1) =
        IsoparametricMCV.isoJacobianCLM c 0 (EuclideanSpace.single 1 1) +
          ξ 0 • ((1 / 4 : ℝ) • (c 0 - c 1 + c 2 - c 3)) := by
      simp only [hiso_eq, Fin.sum_univ_four, PiLp.zero_apply, PiLp.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, IsoparametricMCV.refVertex_zero_0,
        IsoparametricMCV.refVertex_zero_1, IsoparametricMCV.refVertex_one_0,
        IsoparametricMCV.refVertex_one_1, IsoparametricMCV.refVertex_two_0,
        IsoparametricMCV.refVertex_two_1, IsoparametricMCV.refVertex_three_0,
        IsoparametricMCV.refVertex_three_1]
      module
    rw [hvec, map_add, map_smul]
  let fCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] F := f.linear.toContinuousLinearMap
  have hf_all : ∀ x, HasFDerivAt f fCLM x := fun x ↦ by
    have hdiff := (fCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add (f x)
    refine hdiff.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
    · change f y = f x + fCLM (y - x)
      rw [← sub_add_cancel y x, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, add_comm]
      simp [fCLM]
    · ext v; simp
  have hzero : HasFDerivAt (pullbackField c f)
      (fCLM.comp (IsoparametricMCV.isoJacobianCLM c 0)) 0 :=
    hasFDerivAt_pullbackField c (hf_all (IsoparametricMCV.isoMap c 0))
  have hxi : ∀ r, refPullbackDerivXi c f r = f.linear
      (IsoparametricMCV.isoJacobianCLM c (refEdgeMidpoint r) (EuclideanSpace.single 0 1)) :=
    fun r ↦ refPullbackDerivXi_eq_of_hasFDerivAt c (hf_all (c.midpointPolygon ℝ r))
  have heta : ∀ r, refPullbackDerivEta c f r = f.linear
      (IsoparametricMCV.isoJacobianCLM c (refEdgeMidpoint r) (EuclideanSpace.single 1 1)) :=
    fun r ↦ refPullbackDerivEta_eq_of_hasFDerivAt c (hf_all (c.midpointPolygon ℝ r))
  rw [hzero.fderiv]
  have hleft :
      (mcvCenterFirstDeriv (refPullbackDerivXi c f) (refPullbackDerivEta c f)).1 =
        (fCLM.comp (IsoparametricMCV.isoJacobianCLM c 0)) (EuclideanSpace.single 0 1) := by
    rw [mcvCenterFirstDeriv_fst, Fin.sum_univ_four, hxi 0, hxi 1, hxi 2, hxi 3,
      hlin (refEdgeMidpoint 0), hlin (refEdgeMidpoint 1), hlin (refEdgeMidpoint 2),
      hlin (refEdgeMidpoint 3), refEdgeMidpoint_zero_1, refEdgeMidpoint_one_1,
      refEdgeMidpoint_two_1, refEdgeMidpoint_three_1]
    change (1 / 4 : ℝ) • _ = f.linear (IsoparametricMCV.isoJacobianCLM c 0
      (EuclideanSpace.single 0 1))
    module
  have hright :
      (mcvCenterFirstDeriv (refPullbackDerivXi c f) (refPullbackDerivEta c f)).2 =
        (fCLM.comp (IsoparametricMCV.isoJacobianCLM c 0)) (EuclideanSpace.single 1 1) := by
    rw [mcvCenterFirstDeriv_snd, Fin.sum_univ_four, heta 0, heta 1, heta 2, heta 3,
      hlinE (refEdgeMidpoint 0), hlinE (refEdgeMidpoint 1), hlinE (refEdgeMidpoint 2),
      hlinE (refEdgeMidpoint 3), refEdgeMidpoint_zero_0, refEdgeMidpoint_one_0,
      refEdgeMidpoint_two_0, refEdgeMidpoint_three_0]
    change (1 / 4 : ℝ) • _ = f.linear (IsoparametricMCV.isoJacobianCLM c 0
      (EuclideanSpace.single 1 1))
    module
  exact Prod.ext hleft hright

/-! ### 2. Section 3.4: Spectral Radius of Moving-Frame 2D Euler Jacobians -/

/-- Spectral radius of the moving-frame 2D Euler directional flux Jacobian along unit normal `n`
and mesh velocity `v_tilde`: `|⟨v - v_tilde, n⟩| + c`. -/
def eulerMovingSpectralRadius (γ : ℝ) (U : Fin 4 → ℝ)
    (n v_tilde : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |inner ℝ (Euler2D.eulerVelocity U - v_tilde) n| +
    Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U)
theorem eulerMovingSpectralRadius_def (γ : ℝ) (U : Fin 4 → ℝ)
    (n v_tilde : EuclideanSpace ℝ (Fin 2)) :
    eulerMovingSpectralRadius γ U n v_tilde =
      |inner ℝ (Euler2D.eulerVelocity U - v_tilde) n| +
        Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U) := by rfl

/-- Nonnegativity of `eulerMovingSpectralRadius`. -/
theorem eulerMovingSpectralRadius_nonneg (γ : ℝ) (U : Fin 4 → ℝ)
    (n v_tilde : EuclideanSpace ℝ (Fin 2)) : 0 ≤ eulerMovingSpectralRadius γ U n v_tilde := by
  rw [eulerMovingSpectralRadius_def, Euler2D.soundSpeed_def]
  exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Positivity of `eulerMovingSpectralRadius` under positive `γ`, density, and pressure. -/
theorem eulerMovingSpectralRadius_pos {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < Euler2D.eulerDensity U) (hP : 0 < Euler2D.eulerPressure γ U)
    (n v_tilde : EuclideanSpace ℝ (Fin 2)) : 0 < eulerMovingSpectralRadius γ U n v_tilde :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) (Euler2D.soundSpeed_pos γ _ _ hγ hρ hP)

/-- Exact identification of `eulerMovingSpectralRadius` with the supremum magnitude of the four
eigenvalues `λ i` corresponding to the right eigenvectors `Euler2D.eulerRightEigenvectors`. -/
theorem eulerMovingSpectralRadius_eq_sup_abs_eigenvalues {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < Euler2D.eulerDensity U) (hP : 0 < Euler2D.eulerPressure γ U)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    let c := Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U)
    let lam : Fin 4 → ℝ :=
      fun i ↦ inner ℝ (Euler2D.eulerVelocity U) n - inner ℝ v_tilde n + ![-c, 0, 0, c] i
    (∀ i : Fin 4, Euler2D.eulerRightEigenvectors γ U n i ≠ 0 ∧
      (Euler2D.eulerMovingFluxJacobian γ U n v_tilde) *ᵥ
          Euler2D.eulerRightEigenvectors γ U n i =
        lam i • Euler2D.eulerRightEigenvectors γ U n i) ∧
      eulerMovingSpectralRadius γ U n v_tilde =
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ |lam i|) := by
  intro c lam
  have hlin := Euler2D.linearIndependent_eulerRightEigenvectors hγ hρ hP hn
  refine ⟨fun i ↦ ⟨hlin.ne_zero i,
    Euler2D.eulerMovingFluxJacobian_eigenvector hγ hρ hP hn v_tilde i⟩, ?_⟩
  have hc : 0 < c := Euler2D.soundSpeed_pos γ _ _ hγ hρ hP
  set u : ℝ := inner ℝ (Euler2D.eulerVelocity U) n - inner ℝ v_tilde n
  rw [eulerMovingSpectralRadius_def,
    show inner ℝ (Euler2D.eulerVelocity U - v_tilde) n = u from inner_sub_left _ _ _]
  refine le_antisymm ?_ ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_)
  · rcases le_or_gt 0 u with hu0 | hu0
    · calc |u| + c = |u + c| := by rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith)]
        _ = |lam 3| := by simp [lam, u]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ |lam i|) :=
            Finset.le_sup' (f := fun i : Fin 4 ↦ |lam i|) (Finset.mem_univ 3)
    · calc |u| + c = |u - c| := by rw [abs_of_neg hu0, abs_of_neg (by linarith)]; ring
        _ = |lam 0| := by rw [show u - c = lam 0 by simp [lam, u]; ring]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ |lam i|) :=
            Finset.le_sup' (f := fun i : Fin 4 ↦ |lam i|) (Finset.mem_univ 0)
  · fin_cases i
    · change |lam 0| ≤ |u| + c
      rw [show lam 0 = u - c by simp [lam, u]; ring]
      calc |u - c| ≤ |u| + |-c| := abs_add_le _ _
        _ = |u| + c := by rw [abs_neg, abs_of_pos hc]
    · change |lam 1| ≤ |u| + c
      rw [show lam 1 = u by simp [lam, u]]; linarith [abs_nonneg u, hc]
    · change |lam 2| ≤ |u| + c
      rw [show lam 2 = u by simp [lam, u]]; linarith [abs_nonneg u, hc]
    · change |lam 3| ≤ |u| + c
      rw [show lam 3 = u + c by simp [lam, u]]
      calc |u + c| ≤ |u| + |c| := abs_add_le _ _
        _ = |u| + c := by rw [abs_of_pos hc]

/-- Every real eigenvalue `μ` of `Euler2D.eulerMovingFluxJacobian γ U n v_tilde` belongs to the
four explicit eigenvalues `λ i` (`i : Fin 4`). -/
theorem eigenvalue_mem_eulerMovingEigenvalues {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < Euler2D.eulerDensity U) (hP : 0 < Euler2D.eulerPressure γ U)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (v_tilde : EuclideanSpace ℝ (Fin 2))
    {μ : ℝ} {w : Fin 4 → ℝ} (hw : w ≠ 0)
    (heig : (Euler2D.eulerMovingFluxJacobian γ U n v_tilde) *ᵥ w = μ • w) :
    ∃ i : Fin 4, μ = inner ℝ (Euler2D.eulerVelocity U) n - inner ℝ v_tilde n +
      ![-Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U), 0, 0,
        Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U)] i := by
  classical
  have hlin := Euler2D.linearIndependent_eulerRightEigenvectors hγ hρ hP hn
  let b := basisOfPiSpaceOfLinearIndependent hlin
  have hrepr : w = ∑ i : Fin 4, b.repr w i • Euler2D.eulerRightEigenvectors γ U n i := by
    simpa [b] using (b.sum_repr w).symm
  have hne : ∃ i₀ : Fin 4, b.repr w i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hw; rw [hrepr]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hnone i, zero_smul]
  obtain ⟨i₀, hi₀⟩ := hne
  let lam : Fin 4 → ℝ := fun i ↦ inner ℝ (Euler2D.eulerVelocity U) n - inner ℝ v_tilde n +
    ![-Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U), 0, 0,
      Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U)] i
  have hMw : (Euler2D.eulerMovingFluxJacobian γ U n v_tilde) *ᵥ w =
      ∑ i : Fin 4, (b.repr w i * lam i) • Euler2D.eulerRightEigenvectors γ U n i := by
    conv_lhs => rw [hrepr]; rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul,
      Euler2D.eulerMovingFluxJacobian_eigenvector hγ hρ hP hn v_tilde i, smul_smul]
  have hμw : μ • w =
      ∑ i : Fin 4, (μ * b.repr w i) • Euler2D.eulerRightEigenvectors γ U n i := by
    conv_lhs => rw [hrepr]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  have hdiff : ∑ i : Fin 4, (μ * b.repr w i - b.repr w i * lam i) •
      Euler2D.eulerRightEigenvectors γ U n i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hμw, ← hMw, heig, sub_self]
  have hcoord := Fintype.linearIndependent_iff.mp hlin _ hdiff i₀
  exact ⟨i₀, mul_right_cancel₀ hi₀ (by linarith)⟩

/-- Every real eigenvalue `μ` of `Euler2D.eulerMovingFluxJacobian γ U n v_tilde` satisfies
`|μ| ≤ eulerMovingSpectralRadius γ U n v_tilde`. -/
theorem abs_eigenvalue_le_eulerMovingSpectralRadius {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < Euler2D.eulerDensity U) (hP : 0 < Euler2D.eulerPressure γ U)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (v_tilde : EuclideanSpace ℝ (Fin 2))
    {μ : ℝ} {w : Fin 4 → ℝ} (hw : w ≠ 0)
    (heig : (Euler2D.eulerMovingFluxJacobian γ U n v_tilde) *ᵥ w = μ • w) :
    |μ| ≤ eulerMovingSpectralRadius γ U n v_tilde := by
  obtain ⟨i, rfl⟩ := eigenvalue_mem_eulerMovingEigenvalues hγ hρ hP hn v_tilde hw heig
  rw [(eulerMovingSpectralRadius_eq_sup_abs_eigenvalues hγ hρ hP hn v_tilde).2]
  exact Finset.le_sup' (f := fun j : Fin 4 ↦ |inner ℝ (Euler2D.eulerVelocity U) n -
    inner ℝ v_tilde n + ![-Euler2D.soundSpeed γ (Euler2D.eulerDensity U)
      (Euler2D.eulerPressure γ U), 0, 0,
      Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U)] j|)
    (Finset.mem_univ i)

/-- Specialization of `Euler2D.eulerMovingFluxJacobian` to `n = e₀` yields
`𝔸 = ∂F/∂U - v_tilde₀ I₄`. -/
theorem eulerMovingFluxJacobian_single_zero (γ : ℝ) (U : Fin 4 → ℝ)
    (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    Euler2D.eulerMovingFluxJacobian γ U (EuclideanSpace.single 0 1) v_tilde =
      Euler2D.eulerFluxJacobianX γ U - v_tilde 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [Euler2D.eulerMovingFluxJacobian_def]; simp

/-- Specialization of `Euler2D.eulerMovingFluxJacobian` to `n = e₁` yields
`𝔹 = ∂G/∂U - v_tilde₁ I₄`. -/
theorem eulerMovingFluxJacobian_single_one (γ : ℝ) (U : Fin 4 → ℝ)
    (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    Euler2D.eulerMovingFluxJacobian γ U (EuclideanSpace.single 1 1) v_tilde =
      Euler2D.eulerFluxJacobianY γ U - v_tilde 1 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [Euler2D.eulerMovingFluxJacobian_def]; simp

/-- Specialization `S_𝔸 = |v_x - v_tilde_x| + c` along `n = e₀`. -/
theorem eulerMovingSpectralRadius_single_zero (γ : ℝ) (U : Fin 4 → ℝ)
    (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    eulerMovingSpectralRadius γ U (EuclideanSpace.single 0 1) v_tilde =
      |Euler2D.eulerVelocity U 0 - v_tilde 0| +
        Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U) := by
  rw [eulerMovingSpectralRadius_def, EuclideanSpace.inner_single_right]; simp

/-- Specialization `S_𝔹 = |v_y - v_tilde_y| + c` along `n = e₁`. -/
theorem eulerMovingSpectralRadius_single_one (γ : ℝ) (U : Fin 4 → ℝ)
    (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    eulerMovingSpectralRadius γ U (EuclideanSpace.single 1 1) v_tilde =
      |Euler2D.eulerVelocity U 1 - v_tilde 1| +
        Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U) := by
  rw [eulerMovingSpectralRadius_def, EuclideanSpace.inner_single_right]; simp

/-- Eigenvalue bound `|μ| ≤ |v_x - v_tilde_x| + c` for the `x`-direction moving Jacobian `𝔸`. -/
theorem abs_eigenvalue_le_eulerMovingSpectralRadius_x {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < Euler2D.eulerDensity U) (hP : 0 < Euler2D.eulerPressure γ U)
    (v_tilde : EuclideanSpace ℝ (Fin 2)) {μ : ℝ} {w : Fin 4 → ℝ} (hw : w ≠ 0)
    (heig : (Euler2D.eulerFluxJacobianX γ U -
        v_tilde 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ w = μ • w) :
    |μ| ≤ |Euler2D.eulerVelocity U 0 - v_tilde 0| +
      Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U) := by
  have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [← eulerMovingSpectralRadius_single_zero]
  refine abs_eigenvalue_le_eulerMovingSpectralRadius hγ hρ hP hn v_tilde hw ?_
  rwa [eulerMovingFluxJacobian_single_zero]

/-- Eigenvalue bound `|μ| ≤ |v_y - v_tilde_y| + c` for the `y`-direction moving Jacobian `𝔹`. -/
theorem abs_eigenvalue_le_eulerMovingSpectralRadius_y {γ : ℝ} (hγ : 0 < γ) {U : Fin 4 → ℝ}
    (hρ : 0 < Euler2D.eulerDensity U) (hP : 0 < Euler2D.eulerPressure γ U)
    (v_tilde : EuclideanSpace ℝ (Fin 2)) {μ : ℝ} {w : Fin 4 → ℝ} (hw : w ≠ 0)
    (heig : (Euler2D.eulerFluxJacobianY γ U -
        v_tilde 1 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ w = μ • w) :
    |μ| ≤ |Euler2D.eulerVelocity U 1 - v_tilde 1| +
      Euler2D.soundSpeed γ (Euler2D.eulerDensity U) (Euler2D.eulerPressure γ U) := by
  have hn : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  rw [← eulerMovingSpectralRadius_single_one]
  refine abs_eigenvalue_le_eulerMovingSpectralRadius hγ hρ hP hn v_tilde hw ?_
  rwa [eulerMovingFluxJacobian_single_one]

end LagrangianMCV

end Papers.arxiv_2605_04660

end
