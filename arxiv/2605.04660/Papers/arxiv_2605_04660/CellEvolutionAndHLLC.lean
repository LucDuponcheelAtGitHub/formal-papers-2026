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

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Papers.arxiv_2605_04660.EulerGoverning
public import Papers.arxiv_2605_04660.IsoparametricReconstruction

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Semi-Discrete VIA/PV Evolution and 1D HLLC Approximate Riemann Solver

Formalization of Sections 3.3, 3.4, and 4.1 of Zhang, Wang, Shen, and Yang, *A third-order
multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D nodal solver*
(`main.tex`), covering:
1. **Semi-discrete VIA evolution (Sec. 3.3)**: `viaVolRHS`, `viaMomRHS`, `viaEnergyRHS`, and GCL /
   specific-volume rate compatibility (`viaVolRHS_eq_hasDerivAt_signedArea`,
   `viaVolRHS_specificVolume_hasDerivAt`).
2. **Semi-discrete PV evolution & midpoint evaluation (Sec. 3.4)**: `pvLinearRHS`,
   `pvNumericalRHS`, `pvNumericalRHS_smooth`, `pvLinearRHS_eq_neg_fderiv`, and
   `mcvReconstruct_edgeMidpoint`.
3. **1D HLLC approximate Riemann solver (Sec. 4.1)**: `hllc1DState`, `hllc1DFlux`,
   `hllcAcousticStarVel`, `hllcAcousticStarPres`, `hllc1DStarDensityLeft`/`Right`,
   `hllc1DStarEnergyLeft`/`Right`, `hllc1DStarFlux`, `hllc1DRiemannSol`, Rankine–Hugoniot
   identities, uniqueness (`eq_hllc1D_of_rankineHugoniot`), and bridge to
   `NumericalAnalysis.FiniteVolume`.

## Main declarations

- **Semi-discrete VIA evolution**: `Papers.arxiv_2605_04660.LagrangianMCV.viaVolRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.viaMomRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.viaEnergyRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.viaVolRHS_eq_hasDerivAt_signedArea`,
  `Papers.arxiv_2605_04660.LagrangianMCV.viaVolRHS_specificVolume_hasDerivAt`.
- **Semi-discrete PV evolution & midpoint evaluation**:
  `Papers.arxiv_2605_04660.LagrangianMCV.pvLinearRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.pvNumericalRHS`,
  `Papers.arxiv_2605_04660.LagrangianMCV.pvNumericalRHS_smooth`,
  `Papers.arxiv_2605_04660.LagrangianMCV.pvNumericalRHS_line625_erratum_counterexample`,
  `Papers.arxiv_2605_04660.LagrangianMCV.pvLinearRHS_eq_neg_fderiv`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvMidpointVal`,
  `Papers.arxiv_2605_04660.LagrangianMCV.mcvReconstruct_edgeMidpoint`.
- **1D HLLC approximate Riemann solver**:
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DState`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllcAcousticStarVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllcAcousticStarPres`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllcAcousticStarPres_eq_right`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarDensityLeft`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarDensityRight`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarEnergyLeft`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarEnergyRight`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarFlux_eq_hllc1DFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DRiemannSol`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DFlux_rankineHugoniot_left`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DFlux_rankineHugoniot_right`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eq_hllc1D_of_rankineHugoniot`,
  `Papers.arxiv_2605_04660.LagrangianMCV.hllc1DStarFlux_eq_paperLib`.

## Source correspondence

- `main.tex`: Sec. 3.3 (eqs. 559–572, 598–600); Sec. 3.4 (eqs.
  606–633, 639); Sec. 4.1 (eqs. 662–706).

## Formalization Notes

- Line 625 places `1 / 2` outside `[A û_x - S_A (û_{x,R} - û_{x,L})]` instead of on the jump;
  `pvNumericalRHS` applies `1 / 2` to the jump, and
  `pvNumericalRHS_line625_erratum_counterexample` exhibits the factor-of-`1 / 2` discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Euler2D IsoparametricMCV NumericalAnalysis.FiniteVolume EuclideanGeometry
open scoped Matrix

/-! ### 1. Semi-Discrete VIA Evolution (Sec. 3.3, Eqs. 559–572, 598–600) -/

section VIAEvolution

/-- Semi-discrete VIA volume / specific-volume right-hand side (eq. 559). -/
def viaVolRHS (L_edge : Fin 4 → ℝ) (n_edge v_tilde : Fin 4 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin 4, L_edge r * inner ℝ (v_tilde r + v_tilde (r + 1)) (n_edge r)

theorem viaVolRHS_def (L_edge : Fin 4 → ℝ) (n_edge v_tilde : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    viaVolRHS L_edge n_edge v_tilde =
      (1 / 2 : ℝ) * ∑ r : Fin 4, L_edge r * inner ℝ (v_tilde r + v_tilde (r + 1)) (n_edge r) :=
  by rfl

/-- Semi-discrete VIA momentum right-hand side (eq. 562). -/
def viaMomRHS (L_edge : Fin 4 → ℝ) (n_edge : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (P_L P_R : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • ∑ r : Fin 4, (L_edge r * (P_L r + P_R r)) • n_edge r

theorem viaMomRHS_def (L_edge : Fin 4 → ℝ) (n_edge : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (P_L P_R : Fin 4 → ℝ) : viaMomRHS L_edge n_edge P_L P_R =
      -(1 / 2 : ℝ) • ∑ r : Fin 4, (L_edge r * (P_L r + P_R r)) • n_edge r := by rfl

/-- Semi-discrete VIA total-energy right-hand side (eq. 567). -/
def viaEnergyRHS (L_edge : Fin 4 → ℝ) (n_edge v_tilde : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (P_L P_R : Fin 4 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ r : Fin 4,
    L_edge r * inner ℝ (P_L r • v_tilde r + P_R r • v_tilde (r + 1)) (n_edge r)

theorem viaEnergyRHS_def (L_edge : Fin 4 → ℝ) (n_edge v_tilde : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (P_L P_R : Fin 4 → ℝ) : viaEnergyRHS L_edge n_edge v_tilde P_L P_R =
      -(1 / 2 : ℝ) * ∑ r : Fin 4,
        L_edge r * inner ℝ (P_L r • v_tilde r + P_R r • v_tilde (r + 1)) (n_edge r) := by rfl

/-- Compatibility of `viaVolRHS` with `IsoparametricMCV.hasDerivAt_signedArea` (eq. 598,
line 600). -/
theorem viaVolRHS_eq_hasDerivAt_signedArea
    {x : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)} {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ∀ r : Fin 4, HasDerivAt (fun s ↦ x s r) (v r) t)
    (hedge : ∀ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r ≠ 0) :
    HasDerivAt (fun s ↦ (⟨x s⟩ : QuadCell).signedArea EuclideanGeometry.stdPlaneOrientation)
      (viaVolRHS (⟨x t⟩ : QuadCell).edgeLength (quadOutwardNormal ⟨x t⟩) v) t := by
  simpa only [viaVolRHS_def] using hasDerivAt_signedArea hx hedge

/-- Specific-volume rate compatibility (eq. 559, line 600): when constant cell mass `m ≠ 0`
satisfies `m = ρ s * (⟨x s⟩ : QuadCell).signedArea EuclideanGeometry.stdPlaneOrientation`,
`m * (1 / ρ s)` has derivative `viaVolRHS` and `1 / ρ s` has derivative `viaVolRHS / m`. -/
theorem viaVolRHS_specificVolume_hasDerivAt
    {x : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)} {v : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ → ℝ} {m t : ℝ} (hx : ∀ r : Fin 4, HasDerivAt (fun s ↦ x s r) (v r) t)
    (hedge : ∀ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r ≠ 0)
    (hm : ∀ s, m = ρ s * (⟨x s⟩ : QuadCell).signedArea EuclideanGeometry.stdPlaneOrientation)
    (hm0 : m ≠ 0) :
    HasDerivAt (fun s ↦ m * (1 / ρ s))
        (viaVolRHS (⟨x t⟩ : QuadCell).edgeLength (quadOutwardNormal ⟨x t⟩) v) t ∧
      HasDerivAt (fun s ↦ 1 / ρ s)
        (viaVolRHS (⟨x t⟩ : QuadCell).edgeLength (quadOutwardNormal ⟨x t⟩) v / m) t := by
  have harea := viaVolRHS_eq_hasDerivAt_signedArea hx hedge
  have hρ_eq : ∀ s, m * (1 / ρ s) =
      (⟨x s⟩ : QuadCell).signedArea EuclideanGeometry.stdPlaneOrientation := fun s ↦ by
    have hρs : ρ s ≠ 0 := left_ne_zero_of_mul (by rw [← hm s]; exact hm0)
    rw [hm s]; field_simp [hρs]
  have hspec_eq : ∀ s, 1 / ρ s =
      (⟨x s⟩ : QuadCell).signedArea EuclideanGeometry.stdPlaneOrientation / m := fun s ↦ by
    have := hρ_eq s; field_simp [hm0] at this ⊢; linarith
  exact ⟨harea.congr_of_eventuallyEq (Filter.Eventually.of_forall hρ_eq),
    (harea.div_const m).congr_of_eventuallyEq (Filter.Eventually.of_forall hspec_eq)⟩

end VIAEvolution

/-! ### 2. Semi-Discrete PV Evolution and Midpoint Evaluation (Sec. 3.4, Eqs. 606–633, 639) -/

section PVEvolution

/-- Linearized semi-discrete PV evolution right-hand side (eq. 619):
`-(A *ᵥ u_x + B *ᵥ u_y)` via `Euler2D.eulerMovingFluxJacobian` along coordinate axes. -/
def pvLinearRHS (γ : ℝ) (U : Fin 4 → ℝ) (v_tilde : EuclideanSpace ℝ (Fin 2))
    (ux uy : Fin 4 → ℝ) : Fin 4 → ℝ :=
  -(eulerMovingFluxJacobian γ U (EuclideanSpace.single 0 1) v_tilde *ᵥ ux +
    eulerMovingFluxJacobian γ U (EuclideanSpace.single 1 1) v_tilde *ᵥ uy)

theorem pvLinearRHS_def (γ : ℝ) (U : Fin 4 → ℝ) (v_tilde : EuclideanSpace ℝ (Fin 2))
    (ux uy : Fin 4 → ℝ) : pvLinearRHS γ U v_tilde ux uy =
      -(eulerMovingFluxJacobian γ U (EuclideanSpace.single 0 1) v_tilde *ᵥ ux +
        eulerMovingFluxJacobian γ U (EuclideanSpace.single 1 1) v_tilde *ᵥ uy) := by rfl

/-- Local Lax–Friedrichs semi-discrete PV evolution right-hand side (repaired eq. 625). -/
def pvNumericalRHS (γ : ℝ) (U : Fin 4 → ℝ) (v_tilde : EuclideanSpace ℝ (Fin 2))
    (sA sB : ℝ) (ux uy uxL uxR uyL uyR : Fin 4 → ℝ) : Fin 4 → ℝ :=
  -((eulerMovingFluxJacobian γ U (EuclideanSpace.single 0 1) v_tilde *ᵥ ux -
      (1 / 2 : ℝ) • (sA • (uxR - uxL))) +
    (eulerMovingFluxJacobian γ U (EuclideanSpace.single 1 1) v_tilde *ᵥ uy -
      (1 / 2 : ℝ) • (sB • (uyR - uyL))))

theorem pvNumericalRHS_def (γ : ℝ) (U : Fin 4 → ℝ) (v_tilde : EuclideanSpace ℝ (Fin 2))
    (sA sB : ℝ) (ux uy uxL uxR uyL uyR : Fin 4 → ℝ) :
    pvNumericalRHS γ U v_tilde sA sB ux uy uxL uxR uyL uyR =
      -((eulerMovingFluxJacobian γ U (EuclideanSpace.single 0 1) v_tilde *ᵥ ux -
          (1 / 2 : ℝ) • (sA • (uxR - uxL))) +
        (eulerMovingFluxJacobian γ U (EuclideanSpace.single 1 1) v_tilde *ᵥ uy -
          (1 / 2 : ℝ) • (sB • (uyR - uyL)))) := by rfl

/-- For smooth one-sided derivatives (`uxL = uxR`, `uyL = uyR`), `pvNumericalRHS` collapses to
`pvLinearRHS`. -/
theorem pvNumericalRHS_smooth (γ : ℝ) (U : Fin 4 → ℝ) (v_tilde : EuclideanSpace ℝ (Fin 2))
    (sA sB : ℝ) (ux uy : Fin 4 → ℝ) {uxL uxR uyL uyR : Fin 4 → ℝ}
    (hx : uxL = uxR) (hy : uyL = uyR) :
    pvNumericalRHS γ U v_tilde sA sB ux uy uxL uxR uyL uyR = pvLinearRHS γ U v_tilde ux uy := by
  rw [pvNumericalRHS_def, pvLinearRHS_def, hx, hy, sub_self, sub_self]; simp

/-- Literal eq. (625) puts `1 / 2` outside `[A û_x - S_A (û_{x,R} - û_{x,L})]` and yields
`(1 / 2) • pvLinearRHS ≠ pvLinearRHS` on smooth non-stationary states. -/
theorem pvNumericalRHS_line625_erratum_counterexample :
    let γ : ℝ := 2; let U : Fin 4 → ℝ := ![1, 0, 0, 1]
    let v_tilde : EuclideanSpace ℝ (Fin 2) := 0
    let ux : Fin 4 → ℝ := ![0, 1, 0, 0]; let uy : Fin 4 → ℝ := 0
    let lit625 := -((1 / 2 : ℝ) • (eulerMovingFluxJacobian γ U (EuclideanSpace.single 0 1)
      v_tilde *ᵥ ux - (1 : ℝ) • (ux - ux)) + (1 / 2 : ℝ) • (eulerMovingFluxJacobian γ U
      (EuclideanSpace.single 1 1) v_tilde *ᵥ uy - (1 : ℝ) • (uy - uy)))
    lit625 = (1 / 2 : ℝ) • pvLinearRHS γ U v_tilde ux uy ∧
      lit625 ≠ pvLinearRHS γ U v_tilde ux uy := by
  intro γ U v_tilde ux uy lit625
  have hhalf : lit625 = (1 / 2 : ℝ) • pvLinearRHS γ U v_tilde ux uy := by
    dsimp [lit625, pvLinearRHS]; simp [smul_add, smul_neg]
  refine ⟨hhalf, fun hne ↦ ?_⟩; have h0 := congrFun hne 0
  have hlin : pvLinearRHS γ U v_tilde ux uy 0 = -1 := by
    simp [pvLinearRHS_def, eulerMovingFluxJacobian_def, eulerFluxJacobianX_def, γ, U, ux, uy,
      v_tilde]
  rw [hhalf, Pi.smul_apply, smul_eq_mul, hlin] at h0; norm_num at h0

/-- Chain-rule equivalence between `pvLinearRHS` and the spatial conservative flux form
eq. (606): `pvLinearRHS = -((∂_x F - ṽ_0 ∂_x U) + (∂_y G - ṽ_1 ∂_y U))`. -/
theorem pvLinearRHS_eq_neg_fderiv (γ : ℝ) {U : EuclideanSpace ℝ (Fin 2) → (Fin 4 → ℝ)}
    {U' : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 4 → ℝ)} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : HasFDerivAt U U' x) (hx0 : U x 0 ≠ 0) (v_tilde : EuclideanSpace ℝ (Fin 2)) :
    let ux := U' (EuclideanSpace.single 0 1); let uy := U' (EuclideanSpace.single 1 1)
    pvLinearRHS γ (U x) v_tilde ux uy =
      -((fderiv ℝ (fun y ↦ eulerFluxX γ (U y)) x (EuclideanSpace.single 0 1) - v_tilde 0 • ux) +
        (fderiv ℝ (fun y ↦ eulerFluxY γ (U y)) x (EuclideanSpace.single 1 1) -
          v_tilde 1 • uy)) := by
  intro ux uy
  have hFx := (hasFDerivAt_eulerFluxX γ hx0).comp x hU
  have hGy := (hasFDerivAt_eulerFluxY γ hx0).comp x hU
  have hfx : fderiv ℝ (fun y ↦ eulerFluxX γ (U y)) x (EuclideanSpace.single 0 1) =
      eulerFluxJacobianX γ (U x) *ᵥ ux := by
    change fderiv ℝ (eulerFluxX γ ∘ U) x (EuclideanSpace.single 0 1) = _
    rw [hFx.fderiv]; rfl
  have hgy : fderiv ℝ (fun y ↦ eulerFluxY γ (U y)) x (EuclideanSpace.single 1 1) =
      eulerFluxJacobianY γ (U x) *ᵥ uy := by
    change fderiv ℝ (eulerFluxY γ ∘ U) x (EuclideanSpace.single 1 1) = _
    rw [hGy.fderiv]; rfl
  have hA : eulerMovingFluxJacobian γ (U x) (EuclideanSpace.single 0 1) v_tilde *ᵥ ux =
      eulerFluxJacobianX γ (U x) *ᵥ ux - v_tilde 0 • ux := by
    rw [eulerMovingFluxJacobian_def]; simp [Matrix.smul_mulVec, Matrix.sub_mulVec]
  have hB : eulerMovingFluxJacobian γ (U x) (EuclideanSpace.single 1 1) v_tilde *ᵥ uy =
      eulerFluxJacobianY γ (U x) *ᵥ uy - v_tilde 1 • uy := by
    rw [eulerMovingFluxJacobian_def]; simp [Matrix.smul_mulVec, Matrix.sub_mulVec]
  rw [pvLinearRHS_def, hfx, hgy, hA, hB]

/-- Closed-form edge-midpoint value of the 9-DOF MCV reconstruction along reference edge `r`
(eq. 639). -/
def mcvMidpointVal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_c U_xi U_eta U_xi2 U_eta2 : E) (r : Fin 4) : E :=
  ![U_c - U_eta + (1 / 2 : ℝ) • U_eta2, U_c + U_xi + (1 / 2 : ℝ) • U_xi2,
    U_c + U_eta + (1 / 2 : ℝ) • U_eta2, U_c - U_xi + (1 / 2 : ℝ) • U_xi2] r

theorem mcvMidpointVal_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_c U_xi U_eta U_xi2 U_eta2 : E) (r : Fin 4) : mcvMidpointVal U_c U_xi U_eta U_xi2 U_eta2 r =
      ![U_c - U_eta + (1 / 2 : ℝ) • U_eta2, U_c + U_xi + (1 / 2 : ℝ) • U_xi2,
        U_c + U_eta + (1 / 2 : ℝ) • U_eta2, U_c - U_xi + (1 / 2 : ℝ) • U_xi2] r := by rfl

/-- Evaluation of `IsoparametricMCV.mcvReconstruct` at each reference edge midpoint
`(1 / 2) • (refVertex r + refVertex (r + 1))` equals `mcvMidpointVal` (eq. 639). -/
theorem mcvReconstruct_edgeMidpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U_c : E) (U_r : Fin 4 → E) (U_xi U_eta U_xi2 U_eta2 : E) (r : Fin 4) :
    mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2
        ((1 / 2 : ℝ) • (refVertex r + refVertex (r + 1))) =
      mcvMidpointVal U_c U_xi U_eta U_xi2 U_eta2 r := by
  fin_cases r
  · have hm : (1 / 2 : ℝ) • (refVertex 0 + refVertex (0 + 1)) = WithLp.toLp 2 ![0, -1] := by
      ext i; fin_cases i; { simp }; simp; norm_num
    change mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2
        ((1 / 2 : ℝ) • (refVertex 0 + refVertex (0 + 1))) =
      mcvMidpointVal U_c U_xi U_eta U_xi2 U_eta2 0
    rw [hm, mcvReconstruct_axis_y, mcvMidpointVal_def]
    simp only [Matrix.cons_val_zero, neg_one_smul, neg_sq]; module
  · have hm : (1 / 2 : ℝ) • (refVertex 1 + refVertex (1 + 1)) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i; { simp; norm_num }; simp
    change mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2
        ((1 / 2 : ℝ) • (refVertex 1 + refVertex (1 + 1))) =
      mcvMidpointVal U_c U_xi U_eta U_xi2 U_eta2 1
    rw [hm, mcvReconstruct_axis_x, mcvMidpointVal_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_smul, one_pow, mul_one]
  · have hm : (1 / 2 : ℝ) • (refVertex 2 + refVertex (2 + 1)) = WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i; { simp }; simp; norm_num
    change mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2
        ((1 / 2 : ℝ) • (refVertex 2 + refVertex (2 + 1))) =
      mcvMidpointVal U_c U_xi U_eta U_xi2 U_eta2 2
    rw [hm, mcvReconstruct_axis_y, mcvMidpointVal_def]
    simp only [Matrix.cons_val, one_smul, one_pow, mul_one]
  · have hm : (1 / 2 : ℝ) • (refVertex 3 + refVertex (3 + 1)) = WithLp.toLp 2 ![-1, 0] := by
      ext i; fin_cases i; { simp; norm_num }; simp
    change mcvReconstruct U_c U_r U_xi U_eta U_xi2 U_eta2
        ((1 / 2 : ℝ) • (refVertex 3 + refVertex (3 + 1))) =
      mcvMidpointVal U_c U_xi U_eta U_xi2 U_eta2 3
    rw [hm, mcvReconstruct_axis_x, mcvMidpointVal_def]
    simp only [Matrix.cons_val, neg_one_smul, neg_sq]; module

end PVEvolution

/-! ### 3. 1D HLLC Approximate Riemann Solver (Sec. 4.1, Eqs. 662–706) -/

section HLLC1D

/-- 1D normal-tangent conservative Euler state `(ρ, ρ u, ρ v, ρ E)` (lines 656–657). -/
def hllc1DState (ρ u v E : ℝ) : Fin 4 → ℝ := ![ρ, ρ * u, ρ * v, ρ * E]

theorem hllc1DState_def (ρ u v E : ℝ) : hllc1DState ρ u v E = ![ρ, ρ * u, ρ * v, ρ * E] := by rfl
@[simp, grind =] theorem hllc1DState_zero (ρ u v E : ℝ) : hllc1DState ρ u v E 0 = ρ := by rfl
@[simp, grind =] theorem hllc1DState_one (ρ u v E : ℝ) : hllc1DState ρ u v E 1 = ρ * u := by rfl
@[simp, grind =] theorem hllc1DState_two (ρ u v E : ℝ) : hllc1DState ρ u v E 2 = ρ * v := by rfl
@[simp, grind =] theorem hllc1DState_three (ρ u v E : ℝ) : hllc1DState ρ u v E 3 = ρ * E := by rfl

/-- 1D normal-tangent physical Euler flux `(ρ u, ρ u² + P, ρ u v, (ρ E + P) u)`. -/
def hllc1DFlux (ρ u v E P : ℝ) : Fin 4 → ℝ := ![ρ * u, ρ * u ^ 2 + P, ρ * u * v, (ρ * E + P) * u]

theorem hllc1DFlux_def (ρ u v E P : ℝ) :
    hllc1DFlux ρ u v E P = ![ρ * u, ρ * u ^ 2 + P, ρ * u * v, (ρ * E + P) * u] := by rfl
@[simp, grind =] theorem hllc1DFlux_zero (ρ u v E P : ℝ) : hllc1DFlux ρ u v E P 0 = ρ * u := by rfl
@[simp, grind =] theorem hllc1DFlux_one (ρ u v E P : ℝ) :
    hllc1DFlux ρ u v E P 1 = ρ * u ^ 2 + P := by rfl
@[simp, grind =] theorem hllc1DFlux_two (ρ u v E P : ℝ) :
    hllc1DFlux ρ u v E P 2 = ρ * u * v := by rfl
@[simp, grind =] theorem hllc1DFlux_three (ρ u v E P : ℝ) :
    hllc1DFlux ρ u v E P 3 = (ρ * E + P) * u := by rfl

/-- Acoustic contact velocity `\tilde{u}` (eq. 693). -/
def hllcAcousticStarVel (αL αR uL uR PL PR : ℝ) : ℝ :=
  (αL * uL + αR * uR + PL - PR) / (αL + αR)

theorem hllcAcousticStarVel_def (αL αR uL uR PL PR : ℝ) :
    hllcAcousticStarVel αL αR uL uR PL PR = (αL * uL + αR * uR + PL - PR) / (αL + αR) := by rfl

/-- Acoustic contact pressure `\tilde{P}` (eq. 694). -/
def hllcAcousticStarPres (αL αR uL uR PL PR : ℝ) : ℝ :=
  PL - αL * (hllcAcousticStarVel αL αR uL uR PL PR - uL)

theorem hllcAcousticStarPres_def (αL αR uL uR PL PR : ℝ) :
    hllcAcousticStarPres αL αR uL uR PL PR =
      PL - αL * (hllcAcousticStarVel αL αR uL uR PL PR - uL) := by rfl

/-- Right-state pressure equivalence `\tilde{P} = P_R + α_R (\tilde{u} - u_R)` when
`α_L + α_R ≠ 0`. -/
theorem hllcAcousticStarPres_eq_right {αL αR : ℝ} (hα : αL + αR ≠ 0) (uL uR PL PR : ℝ) :
    hllcAcousticStarPres αL αR uL uR PL PR =
      PR + αR * (hllcAcousticStarVel αL αR uL uR PL PR - uR) := by
  rw [hllcAcousticStarPres_def, hllcAcousticStarVel_def]; field_simp [hα]; ring

/-- Left star-region density `\tilde{ρ}_L` from mass Rankine–Hugoniot jump (eqs. 680, 711). -/
def hllc1DStarDensityLeft (ρL αL uL uStar : ℝ) : ℝ := (ρL * αL) / (ρL * (uStar - uL) + αL)

theorem hllc1DStarDensityLeft_def (ρL αL uL uStar : ℝ) :
    hllc1DStarDensityLeft ρL αL uL uStar = (ρL * αL) / (ρL * (uStar - uL) + αL) := by rfl

/-- Right star-region density `\tilde{ρ}_R` from mass Rankine–Hugoniot jump (eqs. 680, 712). -/
def hllc1DStarDensityRight (ρR αR uR uStar : ℝ) : ℝ := (ρR * αR) / (ρR * (uR - uStar) + αR)

theorem hllc1DStarDensityRight_def (ρR αR uR uStar : ℝ) :
    hllc1DStarDensityRight ρR αR uR uStar = (ρR * αR) / (ρR * (uR - uStar) + αR) := by rfl

/-- Left star-region total energy `\tilde{E}_L = E_L + (P_L u_L - \tilde{P}\tilde{u}) / α_L`. -/
def hllc1DStarEnergyLeft (EL PL uL αL pStar uStar : ℝ) : ℝ := EL + (PL * uL - pStar * uStar) / αL

theorem hllc1DStarEnergyLeft_def (EL PL uL αL pStar uStar : ℝ) :
    hllc1DStarEnergyLeft EL PL uL αL pStar uStar = EL + (PL * uL - pStar * uStar) / αL := by rfl

/-- Right star-region total energy `\tilde{E}_R = E_R + (\tilde{P}\tilde{u} - P_R u_R) / α_R`.
-/
def hllc1DStarEnergyRight (ER PR uR αR pStar uStar : ℝ) : ℝ := ER + (pStar * uStar - PR * uR) / αR

theorem hllc1DStarEnergyRight_def (ER PR uR αR pStar uStar : ℝ) :
    hllc1DStarEnergyRight ER PR uR αR pStar uStar = ER + (pStar * uStar - PR * uR) / αR := by rfl

/-- Star-region HLLC numerical flux `\tilde{F}_K = \tilde{u}\tilde{U}_K + (0, \tilde{P}, 0,
\tilde{u}\tilde{P})^\top` (eq. 674). -/
def hllc1DStarFlux (ρStar uStar vK EStar PStar : ℝ) : Fin 4 → ℝ :=
  uStar • hllc1DState ρStar uStar vK EStar + ![0, PStar, 0, uStar * PStar]

theorem hllc1DStarFlux_def (ρStar uStar vK EStar PStar : ℝ) :
    hllc1DStarFlux ρStar uStar vK EStar PStar =
      uStar • hllc1DState ρStar uStar vK EStar + ![0, PStar, 0, uStar * PStar] := by rfl
@[simp, grind =] theorem hllc1DStarFlux_zero (ρStar uStar vK EStar PStar : ℝ) :
    hllc1DStarFlux ρStar uStar vK EStar PStar 0 = uStar * ρStar := by simp [hllc1DStarFlux_def]
@[simp, grind =] theorem hllc1DStarFlux_one (ρStar uStar vK EStar PStar : ℝ) :
    hllc1DStarFlux ρStar uStar vK EStar PStar 1 = uStar * (ρStar * uStar) + PStar := by
  simp [hllc1DStarFlux_def]
@[simp, grind =] theorem hllc1DStarFlux_two (ρStar uStar vK EStar PStar : ℝ) :
    hllc1DStarFlux ρStar uStar vK EStar PStar 2 = uStar * (ρStar * vK) := by
  simp [hllc1DStarFlux_def]
@[simp, grind =] theorem hllc1DStarFlux_three (ρStar uStar vK EStar PStar : ℝ) :
    hllc1DStarFlux ρStar uStar vK EStar PStar 3 = uStar * (ρStar * EStar) + uStar * PStar := by
  simp [hllc1DStarFlux_def]

/-- Equivalence of `hllc1DStarFlux` with `hllc1DFlux` evaluated at the star state. -/
theorem hllc1DStarFlux_eq_hllc1DFlux (ρStar uStar vK EStar PStar : ℝ) :
    hllc1DStarFlux ρStar uStar vK EStar PStar = hllc1DFlux ρStar uStar vK EStar PStar := by
  ext i; fin_cases i <;> simp <;> ring

/-- Piecewise 4-state HLLC Riemann solution `(U, F)(x / t)` (eq. 662). -/
def hllc1DRiemannSol (ρL uL vL EL PL αL ρR uR vR ER PR αR : ℝ) (ξ : ℝ) :
    (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  let sL := uL - αL / ρL; let sR := uR + αR / ρR
  let uStar := hllcAcousticStarVel αL αR uL uR PL PR
  let pStar := hllcAcousticStarPres αL αR uL uR PL PR
  let rhoStarL := hllc1DStarDensityLeft ρL αL uL uStar
  let rhoStarR := hllc1DStarDensityRight ρR αR uR uStar
  let eStarL := hllc1DStarEnergyLeft EL PL uL αL pStar uStar
  let eStarR := hllc1DStarEnergyRight ER PR uR αR pStar uStar
  if ξ ≤ sL then (hllc1DState ρL uL vL EL, hllc1DFlux ρL uL vL EL PL)
  else if ξ ≤ uStar then
    (hllc1DState rhoStarL uStar vL eStarL, hllc1DStarFlux rhoStarL uStar vL eStarL pStar)
  else if ξ ≤ sR then
    (hllc1DState rhoStarR uStar vR eStarR, hllc1DStarFlux rhoStarR uStar vR eStarR pStar)
  else (hllc1DState ρR uR vR ER, hllc1DFlux ρR uR vR ER PR)

theorem hllc1DRiemannSol_def (ρL uL vL EL PL αL ρR uR vR ER PR αR : ℝ) (ξ : ℝ) :
    hllc1DRiemannSol ρL uL vL EL PL αL ρR uR vR ER PR αR ξ =
      let sL := uL - αL / ρL; let sR := uR + αR / ρR
      let uStar := hllcAcousticStarVel αL αR uL uR PL PR
      let pStar := hllcAcousticStarPres αL αR uL uR PL PR
      let rhoStarL := hllc1DStarDensityLeft ρL αL uL uStar
      let rhoStarR := hllc1DStarDensityRight ρR αR uR uStar
      let eStarL := hllc1DStarEnergyLeft EL PL uL αL pStar uStar
      let eStarR := hllc1DStarEnergyRight ER PR uR αR pStar uStar
      if ξ ≤ sL then (hllc1DState ρL uL vL EL, hllc1DFlux ρL uL vL EL PL)
      else if ξ ≤ uStar then
        (hllc1DState rhoStarL uStar vL eStarL, hllc1DStarFlux rhoStarL uStar vL eStarL pStar)
      else if ξ ≤ sR then
        (hllc1DState rhoStarR uStar vR eStarR, hllc1DStarFlux rhoStarR uStar vR eStarR pStar)
      else (hllc1DState ρR uR vR ER, hllc1DFlux ρR uR vR ER PR) := by rfl

/-- Full 4-component left Rankine–Hugoniot jump identity `F_L - \tilde{F}_L = S_L (U_L -
\tilde{U}_L)` for `S_L = u_L - α_L / ρ_L` (eq. 680). -/
theorem hllc1DFlux_rankineHugoniot_left {ρL uL vL EL PL αL uR PR αR : ℝ}
    (hρL : ρL ≠ 0) (hαL : αL ≠ 0)
    (hdenL : ρL * (hllcAcousticStarVel αL αR uL uR PL PR - uL) + αL ≠ 0) :
    let uStar := hllcAcousticStarVel αL αR uL uR PL PR
    let pStar := hllcAcousticStarPres αL αR uL uR PL PR
    let rhoStarL := hllc1DStarDensityLeft ρL αL uL uStar
    let eStarL := hllc1DStarEnergyLeft EL PL uL αL pStar uStar
    hllc1DFlux ρL uL vL EL PL - hllc1DStarFlux rhoStarL uStar vL eStarL pStar =
      (uL - αL / ρL) • (hllc1DState ρL uL vL EL - hllc1DState rhoStarL uStar vL eStarL) := by
  intro uStar pStar rhoStarL eStarL
  have hpL : pStar = PL - αL * (uStar - uL) := hllcAcousticStarPres_def αL αR uL uR PL PR
  have hmassL : rhoStarL * (ρL * (uStar - uL) + αL) = ρL * αL := by
    dsimp [rhoStarL]; rw [hllc1DStarDensityLeft_def, div_mul_cancel₀ _ hdenL]
  have heL_mul : αL * (eStarL - EL) = PL * uL - pStar * uStar := by
    dsimp [eStarL]; rw [hllc1DStarEnergyLeft_def]; field_simp [hαL]; ring
  have hdivL : ρL * (uL - αL / ρL) = ρL * uL - αL := by field_simp [hρL]
  ext i; fin_cases i
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_zero, hllc1DStarFlux_zero, hllc1DState_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρL * (ρL * uL - uStar * rhoStarL -
      (uL - αL / ρL) * (ρL - rhoStarL)) = 0 by
      linear_combination -(ρL - rhoStarL) * hdivL - hmassL)).resolve_left hρL)
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_one, hllc1DStarFlux_one, hllc1DState_one]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρL * (ρL * uL ^ 2 + PL -
      (uStar * (rhoStarL * uStar) + pStar) -
      (uL - αL / ρL) * (ρL * uL - rhoStarL * uStar)) = 0 by
      rw [hpL]; linear_combination -(ρL * uL - rhoStarL * uStar) * hdivL -
        uStar * hmassL)).resolve_left hρL)
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_two, hllc1DStarFlux_two, hllc1DState_two]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρL * (ρL * uL * vL - uStar * (rhoStarL * vL) -
      (uL - αL / ρL) * (ρL * vL - rhoStarL * vL)) = 0 by
      linear_combination -(ρL * vL - rhoStarL * vL) * hdivL - vL * hmassL)).resolve_left hρL)
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_three, hllc1DStarFlux_three, hllc1DState_three]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρL * ((ρL * EL + PL) * uL -
      (uStar * (rhoStarL * eStarL) + uStar * pStar) -
      (uL - αL / ρL) * (ρL * EL - rhoStarL * eStarL)) = 0 by
      linear_combination -(ρL * EL - rhoStarL * eStarL) * hdivL -
        eStarL * hmassL - ρL * heL_mul)).resolve_left hρL)

/-- Full 4-component right Rankine–Hugoniot jump identity `F_R - \tilde{F}_R = S_R (U_R -
\tilde{U}_R)` for `S_R = u_R + α_R / ρ_R` (eq. 680). -/
theorem hllc1DFlux_rankineHugoniot_right {uL PL αL ρR uR vR ER PR αR : ℝ}
    (hρR : ρR ≠ 0) (hαR : αR ≠ 0) (hα : αL + αR ≠ 0)
    (hdenR : ρR * (uR - hllcAcousticStarVel αL αR uL uR PL PR) + αR ≠ 0) :
    let uStar := hllcAcousticStarVel αL αR uL uR PL PR
    let pStar := hllcAcousticStarPres αL αR uL uR PL PR
    let rhoStarR := hllc1DStarDensityRight ρR αR uR uStar
    let eStarR := hllc1DStarEnergyRight ER PR uR αR pStar uStar
    hllc1DFlux ρR uR vR ER PR - hllc1DStarFlux rhoStarR uStar vR eStarR pStar =
      (uR + αR / ρR) • (hllc1DState ρR uR vR ER - hllc1DState rhoStarR uStar vR eStarR) := by
  intro uStar pStar rhoStarR eStarR
  have hpR : pStar = PR + αR * (uStar - uR) := hllcAcousticStarPres_eq_right hα uL uR PL PR
  have hmassR : rhoStarR * (ρR * (uR - uStar) + αR) = ρR * αR := by
    dsimp [rhoStarR]; rw [hllc1DStarDensityRight_def, div_mul_cancel₀ _ hdenR]
  have heR_mul : αR * (eStarR - ER) = pStar * uStar - PR * uR := by
    dsimp [eStarR]; rw [hllc1DStarEnergyRight_def]; field_simp [hαR]; ring
  have hdivR : ρR * (uR + αR / ρR) = ρR * uR + αR := by field_simp [hρR]
  ext i; fin_cases i
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_zero, hllc1DStarFlux_zero, hllc1DState_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρR * (ρR * uR - uStar * rhoStarR -
      (uR + αR / ρR) * (ρR - rhoStarR)) = 0 by
      linear_combination -(ρR - rhoStarR) * hdivR + hmassR)).resolve_left hρR)
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_one, hllc1DStarFlux_one, hllc1DState_one]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρR * (ρR * uR ^ 2 + PR -
      (uStar * (rhoStarR * uStar) + pStar) -
      (uR + αR / ρR) * (ρR * uR - rhoStarR * uStar)) = 0 by
      rw [hpR]; linear_combination -(ρR * uR - rhoStarR * uStar) * hdivR +
        uStar * hmassR)).resolve_left hρR)
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_two, hllc1DStarFlux_two, hllc1DState_two]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρR * (ρR * uR * vR - uStar * (rhoStarR * vR) -
      (uR + αR / ρR) * (ρR * vR - rhoStarR * vR)) = 0 by
      linear_combination -(ρR * vR - rhoStarR * vR) * hdivR + vR * hmassR)).resolve_left hρR)
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hllc1DFlux_three, hllc1DStarFlux_three, hllc1DState_three]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ρR * ((ρR * ER + PR) * uR -
      (uStar * (rhoStarR * eStarR) + uStar * pStar) -
      (uR + αR / ρR) * (ρR * ER - rhoStarR * eStarR)) = 0 by
      linear_combination -(ρR * ER - rhoStarR * eStarR) * hdivR +
        eStarR * hmassR + ρR * heR_mul)).resolve_left hρR)

/-- Uniqueness of all 1D HLLC star states from the 4-component left and right Rankine–Hugoniot
jump relations (eqs. 680, 693–694). -/
theorem eq_hllc1D_of_rankineHugoniot {ρL uL vL EL PL αL ρR uR vR ER PR αR : ℝ}
    (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hα : αL + αR ≠ 0)
    {uStar pStar rhoStarL rhoStarR vStarL vStarR eStarL eStarR : ℝ}
    (hL : hllc1DFlux ρL uL vL EL PL - hllc1DStarFlux rhoStarL uStar vStarL eStarL pStar =
      (uL - αL / ρL) • (hllc1DState ρL uL vL EL - hllc1DState rhoStarL uStar vStarL eStarL))
    (hR : hllc1DFlux ρR uR vR ER PR - hllc1DStarFlux rhoStarR uStar vStarR eStarR pStar =
      (uR + αR / ρR) • (hllc1DState ρR uR vR ER - hllc1DState rhoStarR uStar vStarR eStarR)) :
    uStar = hllcAcousticStarVel αL αR uL uR PL PR ∧
      pStar = hllcAcousticStarPres αL αR uL uR PL PR ∧
      rhoStarL = hllc1DStarDensityLeft ρL αL uL uStar ∧
      rhoStarR = hllc1DStarDensityRight ρR αR uR uStar ∧
      vStarL = vL ∧ vStarR = vR ∧
      eStarL = hllc1DStarEnergyLeft EL PL uL αL pStar uStar ∧
      eStarR = hllc1DStarEnergyRight ER PR uR αR pStar uStar := by
  have hL_i (i : Fin 4) := congrFun hL i; have hR_i (i : Fin 4) := congrFun hR i
  have hL0 := hL_i 0; have hL1 := hL_i 1; have hL2 := hL_i 2; have hL3 := hL_i 3
  have hR0 := hR_i 0; have hR1 := hR_i 1; have hR2 := hR_i 2; have hR3 := hR_i 3
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hllc1DFlux_zero, hllc1DFlux_one,
    hllc1DFlux_two, hllc1DFlux_three, hllc1DStarFlux_zero, hllc1DStarFlux_one, hllc1DStarFlux_two,
    hllc1DStarFlux_three, hllc1DState_zero, hllc1DState_one, hllc1DState_two,
    hllc1DState_three] at hL0 hL1 hL2 hL3 hR0 hR1 hR2 hR3
  have hmassL : rhoStarL * (ρL * (uStar - uL) + αL) = ρL * αL := by
    field_simp [hρL] at hL0; linarith
  have hmassR : rhoStarR * (ρR * (uR - uStar) + αR) = ρR * αR := by
    field_simp [hρR] at hR0; linarith
  have hdenL : ρL * (uStar - uL) + αL ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at hmassL; exact mul_ne_zero hρL hαL hmassL.symm
  have hdenR : ρR * (uR - uStar) + αR ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at hmassR; exact mul_ne_zero hρR hαR hmassR.symm
  have hrhoL : rhoStarL = hllc1DStarDensityLeft ρL αL uL uStar := by
    rw [hllc1DStarDensityLeft_def, eq_div_iff hdenL]; exact hmassL
  have hrhoR : rhoStarR = hllc1DStarDensityRight ρR αR uR uStar := by
    rw [hllc1DStarDensityRight_def, eq_div_iff hdenR]; exact hmassR
  have hpL : pStar = PL - αL * (uStar - uL) := by
    rw [hrhoL, hllc1DStarDensityLeft_def] at hL1
    have h1 := congrArg (· * (ρL * (uStar - uL) + αL)) hL1
    field_simp [hdenL, hρL] at h1
    have hfac : (ρL * (uStar - uL) + αL) * (pStar - (PL - αL * (uStar - uL))) = 0 := by
      linear_combination -h1
    linarith [(mul_eq_zero.mp hfac).resolve_left hdenL]
  have hpR : pStar = PR + αR * (uStar - uR) := by
    rw [hrhoR, hllc1DStarDensityRight_def] at hR1
    have h1 := congrArg (· * (ρR * (uR - uStar) + αR)) hR1
    field_simp [hdenR, hρR] at h1
    have hfac : (ρR * (uR - uStar) + αR) * (pStar - (PR + αR * (uStar - uR))) = 0 := by
      linear_combination -h1
    linarith [(mul_eq_zero.mp hfac).resolve_left hdenR]
  have hu : uStar = hllcAcousticStarVel αL αR uL uR PL PR := by
    rw [hllcAcousticStarVel_def, eq_div_iff hα]; linarith
  have hp : pStar = hllcAcousticStarPres αL αR uL uR PL PR := by
    rw [hllcAcousticStarPres_def, ← hu]; exact hpL
  have hvL : vStarL = vL := by
    field_simp [hρL] at hL2
    have hfac : αL * (ρL * (uStar - uL) + αL) * (vL - vStarL) = 0 := by
      rw [hrhoL, hllc1DStarDensityLeft_def] at hL2; field_simp [hdenL] at hL2; linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hαL hdenL)]
  have hvR : vStarR = vR := by
    field_simp [hρR] at hR2
    have hfac : αR * (ρR * (uR - uStar) + αR) * (vR - vStarR) = 0 := by
      rw [hrhoR, hllc1DStarDensityRight_def] at hR2; field_simp [hdenR] at hR2; linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hαR hdenR)]
  have heL : eStarL = hllc1DStarEnergyLeft EL PL uL αL pStar uStar := by
    have hL3' := congrArg (· * ρL) hL3; field_simp [hρL] at hL3'
    have hL0' := congrArg (· * ρL) hL0; field_simp [hρL] at hL0'
    have hdiff : ρL * (αL * (eStarL - EL) - (PL * uL - pStar * uStar)) = 0 := by
      linear_combination (eStarL - EL) * (-hmassL) + EL * hL0' - hL3'
    have h1 : αL * (eStarL - EL) - (PL * uL - pStar * uStar) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hρL
    rw [hllc1DStarEnergyLeft_def]; field_simp [hαL]; linarith
  have heR : eStarR = hllc1DStarEnergyRight ER PR uR αR pStar uStar := by
    have hR3' := congrArg (· * ρR) hR3; field_simp [hρR] at hR3'
    have hR0' := congrArg (· * ρR) hR0; field_simp [hρR] at hR0'
    have hdiff : ρR * (αR * (eStarR - ER) - (pStar * uStar - PR * uR)) = 0 := by
      linear_combination -(eStarR - ER) * hmassR - ER * hR0' + hR3'
    have h1 : αR * (eStarR - ER) - (pStar * uStar - PR * uR) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hρR
    rw [hllc1DStarEnergyRight_def]; field_simp [hαR]; linarith
  exact ⟨hu, hp, hrhoL, hrhoR, hvL, hvR, heL, heR⟩

/-- Exact bridge from `hllc1DStarFlux` and `hllc1DRiemannSol` at `ξ = 0` to
`NumericalAnalysis.FiniteVolume.hllcStarFlux` and `NumericalAnalysis.FiniteVolume.hllcFlux`. -/
theorem hllc1DStarFlux_eq_paperLib {ρL uL vL EL PL αL ρR uR vR ER PR αR : ℝ}
    (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) (hαL : αL ≠ 0) (hαR : αR ≠ 0) (hα : αL + αR ≠ 0)
    (hdenL : ρL * (hllcAcousticStarVel αL αR uL uR PL PR - uL) + αL ≠ 0)
    (hdenR : ρR * (uR - hllcAcousticStarVel αL αR uL uR PL PR) + αR ≠ 0) :
    let sL := uL - αL / ρL; let sR := uR + αR / ρR
    let uStar := hllcAcousticStarVel αL αR uL uR PL PR
    let pStar := hllcAcousticStarPres αL αR uL uR PL PR
    let UL := hllc1DState ρL uL vL EL; let UR := hllc1DState ρR uR vR ER
    let FL := hllc1DFlux ρL uL vL EL PL; let FR := hllc1DFlux ρR uR vR ER PR
    let UStarL := hllc1DState (hllc1DStarDensityLeft ρL αL uL uStar) uStar vL
      (hllc1DStarEnergyLeft EL PL uL αL pStar uStar)
    let UStarR := hllc1DState (hllc1DStarDensityRight ρR αR uR uStar) uStar vR
      (hllc1DStarEnergyRight ER PR uR αR pStar uStar)
    let FStarL := hllc1DStarFlux (hllc1DStarDensityLeft ρL αL uL uStar) uStar vL
      (hllc1DStarEnergyLeft EL PL uL αL pStar uStar) pStar
    let FStarR := hllc1DStarFlux (hllc1DStarDensityRight ρR αR uR uStar) uStar vR
      (hllc1DStarEnergyRight ER PR uR αR pStar uStar) pStar
    FStarL = hllcStarFlux sL UL FL UStarL ∧ FStarR = hllcStarFlux sR UR FR UStarR ∧
      (hllc1DRiemannSol ρL uL vL EL PL αL ρR uR vR ER PR αR 0).2 =
        hllcFlux sL uStar sR UL UR FL FR UStarL UStarR := by
  intro sL sR uStar pStar UL UR FL FR UStarL UStarR FStarL FStarR
  have hrhL := @hllc1DFlux_rankineHugoniot_left ρL uL vL EL PL αL uR PR αR hρL hαL hdenL
  have hrhR := @hllc1DFlux_rankineHugoniot_right uL PL αL ρR uR vR ER PR αR hρR hαR hα hdenR
  have hFL : FStarL = hllcStarFlux sL UL FL UStarL := by
    rw [hllcStarFlux_def]; change _ = FL + sL • (UStarL - UL)
    have h : FL - FStarL = sL • (UL - UStarL) := hrhL
    ext i; have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢; linarith
  have hFR : FStarR = hllcStarFlux sR UR FR UStarR := by
    rw [hllcStarFlux_def]; change _ = FR + sR • (UStarR - UR)
    have h : FR - FStarR = sR • (UR - UStarR) := hrhR
    ext i; have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢; linarith
  refine ⟨hFL, hFR, ?_⟩
  rw [hllc1DRiemannSol_def, hllcFlux_def]
  change (if (0 : ℝ) ≤ sL then (UL, FL) else if (0 : ℝ) ≤ uStar then (UStarL, FStarL)
    else if (0 : ℝ) ≤ sR then (UStarR, FStarR) else (UR, FR)).2 =
    if (0 : ℝ) ≤ sL then FL else if (0 : ℝ) ≤ uStar then hllcStarFlux sL UL FL UStarL
    else if sR ≤ 0 then FR else hllcStarFlux sR UR FR UStarR
  by_cases hsL : (0 : ℝ) ≤ sL
  · simp [hsL]
  · simp only [hsL, ↓reduceIte]; by_cases hu : (0 : ℝ) ≤ uStar
    · simp only [hu, ↓reduceIte]; exact hFL
    · simp only [hu, ↓reduceIte]; by_cases hsR : (0 : ℝ) ≤ sR
      · rcases eq_or_lt_of_le hsR with h0 | hpos
        · simp [hFR, ← h0, hllcStarFlux_zero_speed]
        · simp only [hsR, ↓reduceIte, not_le.mpr hpos]; exact hFR
      · simp [hsR, (not_le.mp hsR).le]

end HLLC1D

end LagrangianMCV

end Papers.arxiv_2605_04660

end
