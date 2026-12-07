module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K R Tyada, "Curvature Preserving Fractal
   Interpolation Functions: A Hybrid Geometric Approach", arXiv:2602.01707 (v1),
   https://arxiv.org/abs/2602.01707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Smoothness
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Cubic Fractal Interpolation Functions and Curvature Penalty (`arXiv:2602.01707v1`, Section 3)

Formalizes Section 3 of K. R. Tyada, *Curvature Preserving Fractal Interpolation
Functions: A Hybrid Geometric Approach* (`arXiv:2602.01707v1`), under standard Lean axioms,
covering:

1. **General Framework of $C^1$ Cubic FIFs (Section 3.1)**:
   the Bernstein--Hermite cubic perturbation coefficients $U_s, V_s, W_s, X_s$, verification of
   $C^0$ and $C^1$ join-up conditions, existence and $C^1([x_0, x_M])$ regularity of the Cubic
   FIF `cubicFIF`, nodal value/derivative interpolation $F(x_k) = y_k$ and $D_I F(x_k) = d_k$,
   the explicit Bernstein representation at $\lambda = 0$ (`cubicFIF_zero_eq_bernstein`), and
   reduction to the classical clamped cubic spline (`cubicFIF_zero_eqOn_clampedCubicSpline`).
2. **Curvature-Preserving CFIF and Penalty Functional (Sections 3.2--3.3)**:
   signed and unsigned curvature $\kappa_F$, the $L^2$ curvature deviation penalty functional
   $J(\lambda) = \int_{x_0}^{x_M} (\kappa_F(t) - \kappa_S(t))^2\,dt$, disproofs of the literal
   paper ansatz $F(L_s(t)) = \lambda_s F(t) + S(t) + \delta_s(t)$ under both pullback and
   subinterval chord interpretations of $L_s^\sharp$, the $C^2$-endpoint-matching quintic Hermite
   base polynomial `quinticHermitePoly` / `cpBasePoly`, the interpolation-consistent $C^2$
   $\alpha$-fractal cubic spline perturbation `cpCubicFIF` with proved first- and second-derivative
   functional equations, and continuity of `signedCurvature I (cpCubicFIF ...)`.

## Main declarations

- `Papers.arxiv_2602_01707.cfifCoeffU`, `Papers.arxiv_2602_01707.cfifCoeffV`,
  `Papers.arxiv_2602_01707.cfifCoeffW`, `Papers.arxiv_2602_01707.cfifCoeffX`,
  `Papers.arxiv_2602_01707.cfifVerticalPerturb`,
  `Papers.arxiv_2602_01707.isFIFSmoothJoined_one_cfif`
- `Papers.arxiv_2602_01707.cubicFIF`, `Papers.arxiv_2602_01707.cubicFIF_properties`,
  `Papers.arxiv_2602_01707.cubicFIF_zero_eqOn_clampedCubicSpline`,
  `Papers.arxiv_2602_01707.cubicFIF_zero_eq_bernstein`
- `Papers.arxiv_2602_01707.signedCurvature`, `Papers.arxiv_2602_01707.unsignedCurvature`,
  `Papers.arxiv_2602_01707.curvaturePenalty`,
  `Papers.arxiv_2602_01707.continuousOn_signedCurvature_of_contDiffOn_two`,
  `Papers.arxiv_2602_01707.continuousOn_signedCurvature_cpCubicFIF`
- `Papers.arxiv_2602_01707.paperChordInterp`, `Papers.arxiv_2602_01707.paperCorrectionDelta`,
  `Papers.arxiv_2602_01707.not_isFIFEndpointJoined_paperDelta_counterexample`,
  `Papers.arxiv_2602_01707.not_exists_solution_paperNewF_pullback`,
  `Papers.arxiv_2602_01707.not_exists_solution_paperNewF_chord`
- `Papers.arxiv_2602_01707.quinticHermitePoly`, `Papers.arxiv_2602_01707.cpBasePoly`,
  `Papers.arxiv_2602_01707.cpVerticalPerturb`, `Papers.arxiv_2602_01707.cpCubicFIF`,
  `Papers.arxiv_2602_01707.continuousOn_cpCubicFIF`,
  `Papers.arxiv_2602_01707.cpCubicFIF_node`,
  `Papers.arxiv_2602_01707.cpCubicFIF_fifSubMap_eq`,
  `Papers.arxiv_2602_01707.cpCubicFIF_zero_eqOn_spline`,
  `Papers.arxiv_2602_01707.contDiffOn_two_cpCubicFIF`,
  `Papers.arxiv_2602_01707.derivWithin_cpCubicFIF_fifSubMap_eq`,
  `Papers.arxiv_2602_01707.iteratedDerivWithin_two_cpCubicFIF_fifSubMap_eq`

## Source correspondence

- `ICMC_2026_paper_ID-55.tex` (`arXiv:2602.01707v1`):
  - Equations (8)--(9) (Section 3.1, lines 127--135): `cfifCoeffU`, `cfifCoeffV`, `cfifCoeffW`,
    `cfifCoeffX`, `cfifVerticalPerturb`, `cubicFIF`, `cubicFIF_properties`
  - Section 3.1 Remark (lines 139--145): `cubicFIF_zero_eq_bernstein`,
    `cubicFIF_zero_eqOn_clampedCubicSpline`
  - Eq. (10) & Remark 2 (Section 3.2, lines 151--169): `paperChordInterp`,
    `paperCorrectionDelta`, `not_isFIFEndpointJoined_paperDelta_counterexample`,
    `not_exists_solution_paperNewF_pullback`, `not_exists_solution_paperNewF_chord`,
    `quinticHermitePoly`, `cpBasePoly`, `cpVerticalPerturb`, `cpCubicFIF`, `cpCubicFIF_node`,
    `contDiffOn_two_cpCubicFIF`, `derivWithin_cpCubicFIF_fifSubMap_eq`,
    `iteratedDerivWithin_two_cpCubicFIF_fifSubMap_eq`
  - Section 3.3 Penalty Functional (lines 173--178): `signedCurvature`, `unsignedCurvature`,
    `curvaturePenalty`, `curvaturePenalty_nonneg`, `continuousOn_signedCurvature_cpCubicFIF`,
    `curvaturePenalty_cpCubicFIF_zero_eq_zero`, `isMinOn_curvaturePenalty_cpCubicFIF_zero`

## Formalization notes

- Section 3.2 (Eq. (10), lines 151--169): combining $F(L_s(x)) = \lambda_s F(x) + S(x) +
  \delta_s(x)$ with $\delta_s(x) = (1 - \lambda_s)[S(x) - L_s^\sharp(x)]$ fails endpoint join-up
  (`not_isFIFEndpointJoined_paperDelta_counterexample`) and admits no solution
  $F : \mathbb{R} \to \mathbb{R}$ under either the pullback chord interpretation
  (`not_exists_solution_paperNewF_pullback`) or the literal subinterval chord interpretation
  (`not_exists_solution_paperNewF_chord`). Replacing the vertical perturbation by the
  $\alpha$-fractal spline perturbation $F(L_s(x)) = \lambda_s F(x) + S(L_s(x)) - \lambda_s B(x)$
  with $C^2$-endpoint-matching quintic Hermite base polynomial `cpBasePoly` (`cpCubicFIF`) restores
  exact nodal interpolation $F(x_k) = y_k$, $C^2([x_0, x_M])$ regularity for $|\lambda_s| < a_s^2$,
  continuous signed curvature, and reduction to $S$ at $\lambda = 0$.
-/

public section

namespace Papers.arxiv_2602_01707

open Set Dynamics NumericalAnalysis PaperLib.CubicSpline
open scoped Polynomial

section CubicFIFSection

variable {M : ℕ}

/-- Bernstein coefficient $U_s = y_s - \lambda_s y_0$ of Section 3.1 (line 133). -/
@[expose] def cfifCoeffU (y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) : ℝ :=
  y s.castSucc - lam s * y 0

lemma cfifCoeffU_def (y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    cfifCoeffU y lam s = y s.castSucc - lam s * y 0 := rfl

/-- Bernstein coefficient $V_s = 3(y_s - \lambda_s y_0) + \ell(a_s d_s - \lambda_s d_0)$ of
Section 3.1 (line 133), where $\ell = x_M - x_0$ and $a_s = \mathrm{fifScaleCoeff}\,x\,s$. -/
@[expose] noncomputable def cfifCoeffV (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ)
    (s : Fin M) : ℝ :=
  3 * (y s.castSucc - lam s * y 0) +
    (x (Fin.last M) - x 0) * (fifScaleCoeff x s * d s.castSucc - lam s * d 0)

lemma cfifCoeffV_def (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    cfifCoeffV x y d lam s =
      3 * (y s.castSucc - lam s * y 0) +
        (x (Fin.last M) - x 0) * (fifScaleCoeff x s * d s.castSucc - lam s * d 0) := rfl

/-- Bernstein coefficient $W_s = 3(y_{s+1} - \lambda_s y_M) - \ell(a_s d_{s+1} - \lambda_s d_M)$
of Section 3.1 (line 134). -/
@[expose] noncomputable def cfifCoeffW (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ)
    (s : Fin M) : ℝ :=
  3 * (y s.succ - lam s * y (Fin.last M)) -
    (x (Fin.last M) - x 0) * (fifScaleCoeff x s * d s.succ - lam s * d (Fin.last M))

lemma cfifCoeffW_def (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    cfifCoeffW x y d lam s =
      3 * (y s.succ - lam s * y (Fin.last M)) -
        (x (Fin.last M) - x 0) * (fifScaleCoeff x s * d s.succ - lam s * d (Fin.last M)) := rfl

/-- Bernstein coefficient $X_s = y_{s+1} - \lambda_s y_M$ of Section 3.1 (line 134). -/
@[expose] def cfifCoeffX (y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) : ℝ :=
  y s.succ - lam s * y (Fin.last M)

lemma cfifCoeffX_def (y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    cfifCoeffX y lam s = y s.succ - lam s * y (Fin.last M) := rfl

/-- Cubic Bernstein--Hermite vertical perturbation
$H_s(t) = U_s(1 - \theta)^3 + V_s\theta(1 - \theta)^2 + W_s\theta^2(1 - \theta) + X_s\theta^3$,
where $\theta = (t - x_0)/(x_M - x_0)$ (Equation (8) of Section 3.1). -/
@[expose] noncomputable def cfifVerticalPerturb (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ)
    (s : Fin M) (t : ℝ) : ℝ :=
  let θ := (t - x 0) / (x (Fin.last M) - x 0)
  cfifCoeffU y lam s * (1 - θ) ^ 3 +
    cfifCoeffV x y d lam s * θ * (1 - θ) ^ 2 +
    cfifCoeffW x y d lam s * θ ^ 2 * (1 - θ) +
    cfifCoeffX y lam s * θ ^ 3

lemma cfifVerticalPerturb_def (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ)
    (s : Fin M) (t : ℝ) :
    cfifVerticalPerturb x y d lam s t =
      let θ := (t - x 0) / (x (Fin.last M) - x 0)
      cfifCoeffU y lam s * (1 - θ) ^ 3 +
        cfifCoeffV x y d lam s * θ * (1 - θ) ^ 2 +
        cfifCoeffW x y d lam s * θ ^ 2 * (1 - θ) +
        cfifCoeffX y lam s * θ ^ 3 := rfl

/-- Every `cfifVerticalPerturb` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_cfifVerticalPerturb (x y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    ContDiff ℝ ⊤ (cfifVerticalPerturb x y d lam s) := by
  unfold cfifVerticalPerturb
  fun_prop

variable [NeZero M]

/-- Decomposition of `cfifVerticalPerturb` as the difference of the subinterval cubic Hermite
interpolant evaluated at $L_s(t)$ and $\lambda_s$ times the global boundary cubic Hermite
interpolant evaluated at $t$. -/
theorem cfifVerticalPerturb_eq_sub_hermite {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) (t : ℝ) :
    cfifVerticalPerturb x y d lam s t =
      (hermitePoly (x s.castSucc) (x s.succ) (y s.castSucc) (y s.succ)
        (d s.castSucc) (d s.succ)).eval (fifSubMap x s t) -
      lam s * (hermitePoly (x 0) (x (Fin.last M)) (y 0) (y (Fin.last M))
        (d 0) (d (Fin.last M))).eval t := by
  have hlen : x (Fin.last M) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  let θ := (t - x 0) / (x (Fin.last M) - x 0)
  have ht_eq : t = x 0 + θ * (x (Fin.last M) - x 0) := by
    dsimp only [θ]; field_simp [hlen]; ring
  have hL_eq : fifSubMap x s t = x s.castSucc + θ * (x s.succ - x s.castSucc) := by
    rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]
    dsimp only [θ]; field_simp [hlen]; ring
  have h_gl := eval_hermitePoly_cardinal (a := x 0) (b := x (Fin.last M))
    (hx (Fin.lt_def.mpr (NeZero.pos M))).ne (y 0) (y (Fin.last M)) (d 0) (d (Fin.last M)) θ
  have h_loc := eval_hermitePoly_cardinal (a := x s.castSucc) (b := x s.succ)
    (hx s.castSucc_lt_succ).ne (y s.castSucc) (y s.succ) (d s.castSucc) (d s.succ) θ
  rw [← ht_eq] at h_gl
  rw [← hL_eq] at h_loc
  rw [cfifVerticalPerturb_def, h_loc, h_gl]
  change cfifCoeffU y lam s * (1 - θ) ^ 3 + cfifCoeffV x y d lam s * θ * (1 - θ) ^ 2 +
      cfifCoeffW x y d lam s * θ ^ 2 * (1 - θ) + cfifCoeffX y lam s * θ ^ 3 = _
  dsimp only [cfifCoeffU, cfifCoeffV, cfifCoeffW, cfifCoeffX]
  rw [fifScaleCoeff_apply]
  clear_value θ
  field_simp [hlen]
  ring

/-- Left-endpoint value $H_s(x_0) = y_s - \lambda_s y_0$ of `cfifVerticalPerturb`. -/
theorem cfifVerticalPerturb_zero {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    cfifVerticalPerturb x y d lam s (x 0) = y s.castSucc - lam s * y 0 := by
  rw [cfifVerticalPerturb_eq_sub_hermite hx, fifSubMap_zero,
    eval_hermitePoly_left _ _ _ _ _ _, eval_hermitePoly_left _ _ _ _ _ _]

/-- Right-endpoint value $H_s(x_M) = y_{s+1} - \lambda_s y_M$ of `cfifVerticalPerturb`. -/
theorem cfifVerticalPerturb_last {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    cfifVerticalPerturb x y d lam s (x (Fin.last M)) = y s.succ - lam s * y (Fin.last M) := by
  rw [cfifVerticalPerturb_eq_sub_hermite hx, fifSubMap_last hx s,
    eval_hermitePoly_right _ _ _ _ _, eval_hermitePoly_right _ _ _ _ _]
  · exact (hx (Fin.lt_def.mpr (NeZero.pos M))).ne
  · exact (hx s.castSucc_lt_succ).ne

/-- Order-$0$ endpoint join-up holds for the Cubic FIF perturbation `cfifVerticalPerturb`. -/
theorem isFIFEndpointJoined_cfif {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) :
    IsFIFEndpointJoined x y lam (cfifVerticalPerturb x y d lam) := by
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [cfifVerticalPerturb_zero hx]; ring
  · rw [cfifVerticalPerturb_last hx]; ring

/-- First derivative of `cfifVerticalPerturb` on $[x_0, x_M]$ via the chain rule on
`cfifVerticalPerturb_eq_sub_hermite`. -/
theorem derivWithin_cfifVerticalPerturb {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    derivWithin (cfifVerticalPerturb x y d lam s) (Icc (x 0) (x (Fin.last M))) t =
      fifScaleCoeff x s *
        (hermitePoly (x s.castSucc) (x s.succ) (y s.castSucc) (y s.succ)
          (d s.castSucc) (d s.succ)).derivative.eval (fifSubMap x s t) -
      lam s *
        (hermitePoly (x 0) (x (Fin.last M)) (y 0) (y (Fin.last M))
          (d 0) (d (Fin.last M))).derivative.eval t := by
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  let P_loc := hermitePoly (x s.castSucc) (x s.succ) (y s.castSucc) (y s.succ)
    (d s.castSucc) (d s.succ)
  let P_gl := hermitePoly (x 0) (x (Fin.last M)) (y 0) (y (Fin.last M)) (d 0) (d (Fin.last M))
  have hfn : cfifVerticalPerturb x y d lam s =
      fun u ↦ P_loc.eval (fifSubMap x s u) - lam s * P_gl.eval u :=
    funext (cfifVerticalPerturb_eq_sub_hermite hx y d lam s)
  have hd_sub : HasDerivAt (fifSubMap x s) (fifScaleCoeff x s) t := by
    rw [fifSubMap_def]
    simpa using ((hasDerivAt_id t).const_mul (fifScaleCoeff x s)).add_const (fifShiftCoeff x s)
  have hd_loc : HasDerivAt (fun u ↦ P_loc.eval (fifSubMap x s u))
      (P_loc.derivative.eval (fifSubMap x s t) * fifScaleCoeff x s) t :=
    (P_loc.hasDerivAt (fifSubMap x s t)).comp t hd_sub
  have hd_gl : HasDerivAt (fun u ↦ lam s * P_gl.eval u)
      (lam s * P_gl.derivative.eval t) t :=
    (P_gl.hasDerivAt t).const_mul (lam s)
  rw [hfn]
  exact ((hd_loc.sub hd_gl).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt t ht)).trans
    (by ring)

/-- Left-endpoint derivative identity $H_s'(x_0) = a_s d_s - \lambda_s d_0$ (Section 3.1,
line 131). -/
theorem derivWithin_cfifVerticalPerturb_zero {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    derivWithin (cfifVerticalPerturb x y d lam s) (Icc (x 0) (x (Fin.last M))) (x 0) =
      fifScaleCoeff x s * d s.castSucc - lam s * d 0 := by
  have hle : x 0 ≤ x (Fin.last M) := hx.monotone (Fin.zero_le _)
  rw [derivWithin_cfifVerticalPerturb hx y d lam s (left_mem_Icc.mpr hle), fifSubMap_zero,
    eval_derivative_hermitePoly_left _ _ _ _ _ _, eval_derivative_hermitePoly_left _ _ _ _ _ _]

/-- Right-endpoint derivative identity $H_s'(x_M) = a_s d_{s+1} - \lambda_s d_M$ (Section 3.1,
line 131). -/
theorem derivWithin_cfifVerticalPerturb_last {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    derivWithin (cfifVerticalPerturb x y d lam s) (Icc (x 0) (x (Fin.last M)))
        (x (Fin.last M)) =
      fifScaleCoeff x s * d s.succ - lam s * d (Fin.last M) := by
  have hle : x 0 ≤ x (Fin.last M) := hx.monotone (Fin.zero_le _)
  rw [derivWithin_cfifVerticalPerturb hx y d lam s (right_mem_Icc.mpr hle), fifSubMap_last hx s,
    eval_derivative_hermitePoly_right _ _ _ _ _, eval_derivative_hermitePoly_right _ _ _ _ _]
  · exact (hx (Fin.lt_def.mpr (NeZero.pos M))).ne
  · exact (hx s.castSucc_lt_succ).ne

/-- Barnsley--Harrington $C^1$ join-up holds for `cfifVerticalPerturb` whenever
$|\lambda_s| < a_s$ for all $s \in \mathrm{Fin}\,M$, with nodal first derivatives
`fifDerivNode x y lam (cfifVerticalPerturb x y d lam) 1 = d`. -/
theorem isFIFSmoothJoined_one_cfif {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 1 x lam) :
    IsFIFSmoothJoined 1 x y lam (cfifVerticalPerturb x y d lam) ∧
      fifDerivNode x y lam (cfifVerticalPerturb x y d lam) 1 = d := by
  have hnodeL : fifDerivNodeLeft x lam (cfifVerticalPerturb x y d lam) 1 = d 0 := by
    let s₀ : Fin M := ⟨0, NeZero.pos M⟩
    have ha_pos : 0 < fifScaleCoeff x s₀ := fifScaleCoeff_pos hx s₀
    have hlam0 : |lam s₀| < fifScaleCoeff x s₀ := by
      simpa using hlam s₀
    have hsub : fifScaleCoeff x s₀ - lam s₀ ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_abs_self _) hlam0))
    simp only [fifDerivNodeLeft_def, iteratedDerivWithin_one, pow_one,
      derivWithin_cfifVerticalPerturb_zero hx y d lam]
    change (fifScaleCoeff x s₀ * d 0 - lam s₀ * d 0) / (fifScaleCoeff x s₀ - lam s₀) = d 0
    field_simp [hsub]
  have hnodeR : fifDerivNodeRight x lam (cfifVerticalPerturb x y d lam) 1 = d (Fin.last M) := by
    let sL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
    have hsL : sL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
    have ha_pos : 0 < fifScaleCoeff x sL := fifScaleCoeff_pos hx sL
    have hlamL : |lam sL| < fifScaleCoeff x sL := by
      simpa using hlam sL
    have hsub : fifScaleCoeff x sL - lam sL ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_abs_self _) hlamL))
    simp only [fifDerivNodeRight_def, iteratedDerivWithin_one, pow_one,
      derivWithin_cfifVerticalPerturb_last hx y d lam]
    change (fifScaleCoeff x sL * d sL.succ - lam sL * d (Fin.last M)) /
        (fifScaleCoeff x sL - lam sL) = d (Fin.last M)
    rw [hsL]
    field_simp [hsub]
  have hbranch_last : ∀ s : Fin M,
      fifDerivScale x lam 1 s * fifDerivNodeRight x lam (cfifVerticalPerturb x y d lam) 1 +
        fifDerivVertical x (cfifVerticalPerturb x y d lam) 1 s (x (Fin.last M)) = d s.succ := by
    intro s
    have ha : fifScaleCoeff x s ≠ 0 := fifScaleCoeff_ne_zero hx s
    rw [fifDerivScale_apply, pow_one, hnodeR, fifDerivVertical_apply, pow_one,
      iteratedDerivWithin_one, derivWithin_cfifVerticalPerturb_last hx y d lam s]
    field_simp [ha]
    ring
  have hbranch_zero : ∀ s : Fin M,
      fifDerivScale x lam 1 s * fifDerivNodeLeft x lam (cfifVerticalPerturb x y d lam) 1 +
        fifDerivVertical x (cfifVerticalPerturb x y d lam) 1 s (x 0) = d s.castSucc := by
    intro s
    have ha : fifScaleCoeff x s ≠ 0 := fifScaleCoeff_ne_zero hx s
    rw [fifDerivScale_apply, pow_one, hnodeL, fifDerivVertical_apply, pow_one,
      iteratedDerivWithin_one, derivWithin_cfifVerticalPerturb_zero hx y d lam s]
    field_simp [ha]
    ring
  refine ⟨⟨isFIFEndpointJoined_cfif hx y d lam, fun m hm1 hm2 r ↦ ?_⟩, ?_⟩
  · obtain rfl : m = 1 := by omega
    let iL : Fin M := ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le M 1)⟩
    let iR : Fin M := ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩
    have hi_eq : iL.succ = iR.castSucc := Fin.ext rfl
    change fifDerivScale x lam 1 iL * fifDerivNodeRight x lam (cfifVerticalPerturb x y d lam) 1 +
        fifDerivVertical x (cfifVerticalPerturb x y d lam) 1 iL (x (Fin.last M)) =
      fifDerivScale x lam 1 iR * fifDerivNodeLeft x lam (cfifVerticalPerturb x y d lam) 1 +
        fifDerivVertical x (cfifVerticalPerturb x y d lam) 1 iR (x 0)
    rw [hbranch_last iL, hbranch_zero iR, hi_eq]
  · ext k
    refine k.cases ?_ fun s ↦ ?_
    · simpa [fifDerivNode_succ_zero] using hnodeL
    · simpa [fifDerivNode_succ_succ] using hbranch_last s

/-- The $C^1$-continuous Cubic Fractal Interpolation Function (CFIF) of Section 3.1 generated by
nodes `x`, values `y`, nodal derivatives `d`, and vertical scaling factors `lam` satisfying
$|\lambda_s| < a_s$. -/
@[expose] noncomputable def cubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 1 x lam) : ℝ → ℝ :=
  univariateFIF (q := y) hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 1))
    (fun s ↦ (contDiff_cfifVerticalPerturb x y d lam s).continuous.continuousOn)
    (by rw [fifDerivScale_zero]; exact isFIFEndpointJoined_cfif hx y d lam)

/-- **Section 3.1 Construction Theorem**: `cubicFIF` is $C^1([x_0, x_M])$, interpolates
$F(x_k) = y_k$ and $D_{[x_0, x_M]} F(x_k) = d_k$ at every node $k \in \mathrm{Fin}(M + 1)$, and
satisfies $F(L_s(t)) = \lambda_s F(t) + H_s(t)$ on $[x_0, x_M]$. -/
theorem cubicFIF_properties {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 1 x lam) :
    ContDiffOn ℝ 1 (cubicFIF hx y d hlam) (Icc (x 0) (x (Fin.last M))) ∧
      (∀ k : Fin (M + 1), cubicFIF hx y d hlam (x k) = y k) ∧
      (∀ k : Fin (M + 1),
        derivWithin (cubicFIF hx y d hlam) (Icc (x 0) (x (Fin.last M))) (x k) = d k) ∧
      (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
        cubicFIF hx y d hlam (fifSubMap x s t) =
          lam s * cubicFIF hx y d hlam t + cfifVerticalPerturb x y d lam s t) := by
  have hV : ∀ s : Fin M, ContDiffOn ℝ 1 (cfifVerticalPerturb x y d lam s)
      (Icc (x 0) (x (Fin.last M))) := fun s ↦
    (contDiff_cfifVerticalPerturb x y d lam s).contDiffOn.of_le le_top
  obtain ⟨hjoin, hd_eq⟩ := isFIFSmoothJoined_one_cfif hx y d hlam
  have huniv_eq :
      cubicFIF hx y d hlam =
        univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 1))
          (continuousOn_fifDerivVertical hx hV (Nat.zero_le 1))
          (isFIFEndpointJoined_fifDeriv hx hlam hjoin (Nat.zero_le 1)) := by
    dsimp only [cubicFIF]
    congr 1
    funext s
    rw [fifDerivVertical_zero]
  refine ⟨huniv_eq ▸ contDiffOn_one_univariateFIF hx hlam hV hjoin,
    fun k ↦ by dsimp only [cubicFIF]; exact univariateFIF_node hx _ _ _ k,
    fun k ↦ ?_,
    fun s _ ht ↦ by
      dsimp only [cubicFIF]
      simpa [fifDerivScale_zero, fifDerivVertical_apply] using
        univariateFIF_fifSubMap_eq (q := y) hx
          (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 1))
          (fun s ↦ (contDiff_cfifVerticalPerturb x y d lam s).continuous.continuousOn)
          (by rw [fifDerivScale_zero]; exact isFIFEndpointJoined_cfif hx y d lam) s ht⟩
  rw [huniv_eq]
  have h1 := derivWithin_univariateFIF_eq hx hlam hV hjoin
    ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
  rw [h1, univariateFIF_node, hd_eq]

/-- **Section 3.1 Remark (Reduction to Classical Cubic Spline at $\lambda = 0$)**: when
$\lambda_s = 0$ for all $s \in \mathrm{Fin}\,M$, `cubicFIF` agrees on $[x_0, x_M]$ with the
classical clamped cubic spline `NumericalAnalysis.clampedCubicSpline` when $d$ is chosen as the
spline slope vector. -/
theorem cubicFIF_zero_eqOn_clampedCubicSpline {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) :
    let d := extendSlopes df₀ dfN (splineSlopes x y df₀ dfN)
    have hlam0 : IsFIFSmoothScale 1 x (0 : Fin M → ℝ) := fun s ↦ by
      simpa using fifScaleCoeff_pos hx s
    EqOn (cubicFIF hx y d hlam0) (clampedCubicSpline x y df₀ dfN)
      (Icc (x 0) (x (Fin.last M))) := by
  intro d hlam0
  let S := clampedCubicSpline x y df₀ dfN
  have hS_cont : ContinuousOn S (Icc (x 0) (x (Fin.last M))) :=
    (contDiff_two_clampedCubicSpline
      (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).continuous.continuousOn
  dsimp only [cubicFIF]
  intro t ht
  refine (eqOn_univariateFIF_of_functional_eq hx _ _ _ hS_cont fun s u hu ↦ ?_).symm ht
  have hmem : fifSubMap x s u ∈ Icc (x s.castSucc) (x s.succ) :=
    image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ hu
  have hpanel_eq :
      hermiteCubicPanelPoly (x s.castSucc) (x s.succ) (y s.castSucc) (y s.succ)
        (d s.castSucc) (d s.succ) =
      hermitePoly (x s.castSucc) (x s.succ) (y s.castSucc) (y s.succ)
        (d s.castSucc) (d s.succ) := by
    have hne : x s.castSucc ≠ x s.succ := (hx s.castSucc_lt_succ).ne
    have hq := hermitePoly_of_natDegree_le_three hne
      (natDegree_hermiteCubicPanelPoly_le (x s.castSucc) (x s.succ) (y s.castSucc) (y s.succ)
        (d s.castSucc) (d s.succ))
    rw [eval_hermiteCubicPanelPoly_left, eval_hermiteCubicPanelPoly_right hne,
      eval_derivative_hermiteCubicPanelPoly_left hne,
      eval_derivative_hermiteCubicPanelPoly_right hne] at hq
    exact hq.symm
  dsimp only [S]
  rw [clampedCubicSpline_def,
    piecewiseCubicHermite_eq_panel (Nat.succ_le_of_lt (NeZero.pos M)) hx y d s hmem,
    hermiteCubicPanel_def, hpanel_eq, cfifVerticalPerturb_eq_sub_hermite hx]
  simp only [fifDerivScale_zero, Pi.zero_apply, zero_mul, zero_add, sub_zero]

/-- **Section 3.1 Remark (Explicit Bernstein Representation at $\lambda = 0$)**: for arbitrary
nodal derivatives $d$ and $\lambda = 0$, on each subinterval $[x_s, x_{s+1}]$ with local
parameter $z = (t - x_s)/(x_{s+1} - x_s)$ and $\ell = x_M - x_0$, `cubicFIF` takes the explicit
cubic Bernstein form with coefficients $\bar{U}_s = y_s$, $\bar{V}_s = 3y_s + \ell a_s d_s$,
$\bar{W}_s = 3y_{s+1} - \ell a_s d_{s+1}$, and $\bar{X}_s = y_{s+1}$. -/
theorem cubicFIF_zero_eq_bernstein {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y d : Fin (M + 1) → ℝ) (s : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x s.castSucc) (x s.succ)) :
    have hlam0 : IsFIFSmoothScale 1 x (0 : Fin M → ℝ) := fun i ↦ by
      simpa using fifScaleCoeff_pos hx i
    let ℓ := x (Fin.last M) - x 0
    let z := (t - x s.castSucc) / (x s.succ - x s.castSucc)
    cubicFIF hx y d hlam0 t =
      y s.castSucc * (1 - z) ^ 3 +
        (3 * y s.castSucc + ℓ * (fifScaleCoeff x s * d s.castSucc)) * z * (1 - z) ^ 2 +
        (3 * y s.succ - ℓ * (fifScaleCoeff x s * d s.succ)) * z ^ 2 * (1 - z) +
        y s.succ * z ^ 3 := by
  intro hlam0 ℓ z
  have hlen : x (Fin.last M) - x 0 ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  have hs_ne : x s.succ - x s.castSucc ≠ 0 :=
    (sub_pos.mpr (hx s.castSucc_lt_succ)).ne'
  have hθ : (fifSubInvMap x s t - x 0) / (x (Fin.last M) - x 0) = z := by
    rw [fifSubInvMap_apply, fifScaleCoeff_apply]
    dsimp only [z]
    field_simp [hlen, hs_ne]
    ring
  have heq := univariateFIF_eq_on_Icc (q := y) hx
    (isRBVerticallyContractive_fifDerivScale hx hlam0 (Nat.zero_le 1))
    (fun i ↦ (contDiff_cfifVerticalPerturb x y d 0 i).continuous.continuousOn)
    (by rw [fifDerivScale_zero]; exact isFIFEndpointJoined_cfif hx y d 0) s ht
  dsimp only [cubicFIF]
  rw [heq, fifDerivScale_apply]
  simp only [Pi.zero_apply, zero_div, zero_mul, zero_add, cfifVerticalPerturb_def, hθ,
    cfifCoeffU_def, cfifCoeffV_def, cfifCoeffW_def, cfifCoeffX_def, sub_zero]
  rfl

end CubicFIFSection

section CurvatureAndPenalty

variable {M : ℕ}

/-- Signed planar graph curvature
$\kappa_f(t) = D_I^2 f(t) / (1 + (D_I f(t))^2)^{3/2}$ on an interval $I \subseteq \mathbb{R}$
(Section 4.1, line 265). -/
@[expose] noncomputable def signedCurvature (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin 2 f I t / (1 + (derivWithin f I t) ^ 2) ^ ((3 : ℝ) / 2)

lemma signedCurvature_def (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    signedCurvature I f t =
      iteratedDerivWithin 2 f I t / (1 + (derivWithin f I t) ^ 2) ^ ((3 : ℝ) / 2) := rfl

/-- Unsigned planar graph curvature
$|\kappa_f(t)| = |D_I^2 f(t)| / (1 + (D_I f(t))^2)^{3/2}$ (Section 4, line 209). -/
@[expose] noncomputable def unsignedCurvature (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  |signedCurvature I f t|

lemma unsignedCurvature_def (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unsignedCurvature I f t = |signedCurvature I f t| := rfl

/-- $L^2$ curvature deviation penalty functional
$J(F, S) = \int_{x_0}^{x_M} (\kappa_F(t) - \kappa_S(t))^2\,dt$ of Section 3.3 (line 174). -/
@[expose] noncomputable def curvaturePenalty (x : Fin (M + 1) → ℝ) (F S : ℝ → ℝ) : ℝ :=
  let I := Icc (x 0) (x (Fin.last M))
  ∫ t in x 0..x (Fin.last M), (signedCurvature I F t - signedCurvature I S t) ^ 2

lemma curvaturePenalty_def (x : Fin (M + 1) → ℝ) (F S : ℝ → ℝ) :
    curvaturePenalty x F S =
      let I := Icc (x 0) (x (Fin.last M))
      ∫ t in x 0..x (Fin.last M), (signedCurvature I F t - signedCurvature I S t) ^ 2 := rfl

/-- Nonnegativity $J(F, S) \ge 0$ of the curvature penalty functional. -/
theorem curvaturePenalty_nonneg {x : Fin (M + 1) → ℝ} (hx : StrictMono x) (F S : ℝ → ℝ) :
    0 ≤ curvaturePenalty x F S :=
  intervalIntegral.integral_nonneg (hx.monotone (Fin.zero_le _)) fun _ _ ↦ sq_nonneg _

/-- Vanishing $J(S, S) = 0$ when $F = S$. -/
theorem curvaturePenalty_self_eq_zero (x : Fin (M + 1) → ℝ) (S : ℝ → ℝ) :
    curvaturePenalty x S S = 0 := by
  simp [curvaturePenalty_def]

/-- Continuity of `signedCurvature (Icc a b) f` on $[a, b]$ whenever $f \in C^2([a, b])$. -/
theorem continuousOn_signedCurvature_of_contDiffOn_two {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContinuousOn (signedCurvature (Icc a b) f) (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h1 : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) := by
    simpa only [iteratedDerivWithin_one] using
      hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu
  have h2 : ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  have hden_pos : ∀ t ∈ Icc a b, 0 < 1 + (derivWithin f (Icc a b) t) ^ 2 := fun t _ ↦ by
    positivity
  have hden : ContinuousOn (fun t ↦ (1 + (derivWithin f (Icc a b) t) ^ 2) ^ ((3 : ℝ) / 2))
      (Icc a b) :=
    (continuousOn_const.add (h1.pow 2)).rpow_const fun t ht ↦ Or.inl (hden_pos t ht).ne'
  exact h2.div hden fun t ht ↦ (Real.rpow_pos_of_pos (hden_pos t ht) _).ne'

/-- Pullback $L_s^\sharp(t) = y_s + \frac{y_{s+1} - y_s}{x_M - x_0}(t - x_0)$ of the linear
chord through $(x_s, y_s)$ and $(x_{s+1}, y_{s+1})$ to $[x_0, x_M]$ (Section 3.2, line 154). -/
@[expose] noncomputable def paperChordInterp (x y : Fin (M + 1) → ℝ) (s : Fin M) (t : ℝ) : ℝ :=
  y s.castSucc + (y s.succ - y s.castSucc) / (x (Fin.last M) - x 0) * (t - x 0)

theorem paperChordInterp_def (x y : Fin (M + 1) → ℝ) (s : Fin M) (t : ℝ) :
    paperChordInterp x y s t =
      y s.castSucc + (y s.succ - y s.castSucc) / (x (Fin.last M) - x 0) * (t - x 0) := rfl

/-- Correction function $\delta_s(t) = (1 - \lambda_s)(S(t) - L_s^\sharp(t))$ defined in
Section 3.2 (line 154). -/
@[expose] noncomputable def paperCorrectionDelta (x y : Fin (M + 1) → ℝ) (S : ℝ → ℝ)
    (lam : Fin M → ℝ) (s : Fin M) (t : ℝ) : ℝ :=
  (1 - lam s) * (S t - paperChordInterp x y s t)

theorem paperCorrectionDelta_def (x y : Fin (M + 1) → ℝ) (S : ℝ → ℝ)
    (lam : Fin M → ℝ) (s : Fin M) (t : ℝ) :
    paperCorrectionDelta x y S lam s t =
      (1 - lam s) * (S t - paperChordInterp x y s t) := rfl

/-- **Section 3.2 Counterexample**: for $M = 2$ with uniform nodes $x = (0, 1, 2)$, linear
data $y = (0, 1, 2)$, reference spline $S(t) = t$, and $\lambda = 0$, the literal perturbation
$V_s(t) = S(t) + \delta_s(t)$ fails the endpoint join-up condition at $t = x_2 = 2$
($\lambda_0 y_2 + V_0(2) = 3 \ne 1 = y_1$), so any functional solution cannot satisfy
$F(x_k) = y_k$ for all $k$. -/
theorem not_isFIFEndpointJoined_paperDelta_counterexample :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let lam : Fin 2 → ℝ := fun _ ↦ 0
    let V : Fin 2 → ℝ → ℝ := fun s t ↦ t + paperCorrectionDelta x y id lam s t
    ¬ IsFIFEndpointJoined x y lam V := by
  intro x y lam V hjoin
  have h0 := hjoin.right_eq 0
  norm_num [x, y, lam, V, paperCorrectionDelta_def, paperChordInterp_def, Fin.last] at h0

/-- **Section 3.2 Disproof (Pullback Chord $L_s^\sharp$)**: under the pullback
interpretation of $L_s^\sharp$, the literal ansatz Eq. (10)
$F(L_s(t)) = \lambda_s F(t) + S(t) + \delta_s(t)$ admits no solution $F : \mathbb{R} \to \mathbb{R}$
on $[0, 2]$ for $x = (0, 1, 2)$, $y = (0, 1, 2)$, $\lambda = 0$, $S = \mathrm{id}$
(branches $s = 0$ at $t = 2$ and $s = 1$ at $t = 0$ force $F(1) = 3$ and $F(1) = -1$). -/
theorem not_exists_solution_paperNewF_pullback :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let lam : Fin 2 → ℝ := fun _ ↦ 0
    ¬ ∃ F : ℝ → ℝ, ∀ s : Fin 2, ∀ t ∈ Icc (x 0) (x (Fin.last 2)),
      F (fifSubMap x s t) = lam s * F t + id t + paperCorrectionDelta x y id lam s t := by
  intro x y lam ⟨F, hF⟩
  have h0 := hF 0 2 (by norm_num [x, Fin.last])
  have h1 := hF 1 0 (by norm_num [x, Fin.last])
  norm_num [x, y, lam, fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply,
    paperCorrectionDelta_def, paperChordInterp_def, Fin.last] at h0 h1
  linarith

/-- **Section 3.2 Disproof (Literal Subinterval Chord $L_s^\sharp$)**: under the literal
subinterval chord $L_s^\sharp(t) = y_s + \frac{y_{s+1} - y_s}{x_{s+1} - x_s}(t - x_s)$, Eq. (10)
still admits no solution $F : \mathbb{R} \to \mathbb{R}$ on $[0, 2]$ for $x = (0, 1, 2)$,
$y = (0, 1, 2)$, $\lambda = 0$, $S = \mathrm{id}$ (branches $s = 0$ at $t = 2$ and $s = 1$ at
$t = 0$ force $F(1) = 2$ and $F(1) = 0$). -/
theorem not_exists_solution_paperNewF_chord :
    let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let y : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let lam : Fin 2 → ℝ := fun _ ↦ 0
    let Lchord : Fin 2 → ℝ → ℝ := fun s t ↦
      y s.castSucc + (y s.succ - y s.castSucc) / (x s.succ - x s.castSucc) * (t - x s.castSucc)
    let δ_chord : Fin 2 → ℝ → ℝ := fun s t ↦ (1 - lam s) * (id t - Lchord s t)
    ¬ ∃ F : ℝ → ℝ, ∀ s : Fin 2, ∀ t ∈ Icc (x 0) (x (Fin.last 2)),
      F (fifSubMap x s t) = lam s * F t + id t + δ_chord s t := by
  intro x y lam Lchord δ_chord ⟨F, hF⟩
  have h0 := hF 0 2 (by norm_num [x, Fin.last])
  have h1 := hF 1 0 (by norm_num [x, Fin.last])
  norm_num [x, y, lam, Lchord, δ_chord, fifSubMap_apply, fifShiftCoeff_apply,
    fifScaleCoeff_apply, Fin.last] at h0 h1
  linarith

/-- Quintic Hermite interpolating polynomial on $[a, b]$ matching endpoint values `fa`, `fb`,
first derivatives `da`, `db`, and second derivatives `dda`, `ddb`. -/
@[expose] noncomputable def quinticHermitePoly (a b fa fb da db dda ddb : ℝ) : ℝ[X] :=
  let h := b - a
  let τ : ℝ[X] := Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C a)
  let h00 := 1 - 10 * τ ^ 3 + 15 * τ ^ 4 - 6 * τ ^ 5
  let h10 := τ - 6 * τ ^ 3 + 8 * τ ^ 4 - 3 * τ ^ 5
  let h20 := Polynomial.C (1 / 2 : ℝ) * τ ^ 2 * (1 - τ) ^ 3
  let h01 := 10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5
  let h11 := -4 * τ ^ 3 + 7 * τ ^ 4 - 3 * τ ^ 5
  let h21 := Polynomial.C (1 / 2 : ℝ) * τ ^ 3 * (1 - τ) ^ 2
  Polynomial.C fa * h00 + Polynomial.C (h * da) * h10 + Polynomial.C (h ^ 2 * dda) * h20 +
    Polynomial.C fb * h01 + Polynomial.C (h * db) * h11 + Polynomial.C (h ^ 2 * ddb) * h21

/-- Definitional equation for `quinticHermitePoly`. -/
theorem quinticHermitePoly_def (a b fa fb da db dda ddb : ℝ) :
    quinticHermitePoly a b fa fb da db dda ddb =
      let h := b - a
      let τ : ℝ[X] := Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C a)
      let h00 := 1 - 10 * τ ^ 3 + 15 * τ ^ 4 - 6 * τ ^ 5
      let h10 := τ - 6 * τ ^ 3 + 8 * τ ^ 4 - 3 * τ ^ 5
      let h20 := Polynomial.C (1 / 2 : ℝ) * τ ^ 2 * (1 - τ) ^ 3
      let h01 := 10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5
      let h11 := -4 * τ ^ 3 + 7 * τ ^ 4 - 3 * τ ^ 5
      let h21 := Polynomial.C (1 / 2 : ℝ) * τ ^ 3 * (1 - τ) ^ 2
      Polynomial.C fa * h00 + Polynomial.C (h * da) * h10 + Polynomial.C (h ^ 2 * dda) * h20 +
        Polynomial.C fb * h01 + Polynomial.C (h * db) * h11 + Polynomial.C (h ^ 2 * ddb) * h21 :=
  rfl

private noncomputable def unitQuinticHermite (fa fb sa sb ca cb : ℝ) : ℝ[X] :=
  Polynomial.C fa * (1 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 5) +
    Polynomial.C sa * (Polynomial.X - 6 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 4 -
      3 * Polynomial.X ^ 5) +
    Polynomial.C ca * (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 3) +
    Polynomial.C fb * (10 * Polynomial.X ^ 3 - 15 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 5) +
    Polynomial.C sb * (-4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 4 - 3 * Polynomial.X ^ 5) +
    Polynomial.C cb * (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 3 * (1 - Polynomial.X) ^ 2)

private lemma quinticHermitePoly_eq_comp (a b fa fb da db dda ddb : ℝ) :
    quinticHermitePoly a b fa fb da db dda ddb =
      (unitQuinticHermite fa fb ((b - a) * da) ((b - a) * db) ((b - a) ^ 2 * dda)
        ((b - a) ^ 2 * ddb)).comp (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)) := by
  simp [quinticHermitePoly, unitQuinticHermite]

private lemma derivative_quinticHermitePoly_eval (a b fa fb da db dda ddb t : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).derivative.eval t =
      (unitQuinticHermite fa fb ((b - a) * da) ((b - a) * db) ((b - a) ^ 2 * dda)
        ((b - a) ^ 2 * ddb)).derivative.eval ((b - a)⁻¹ * (t - a)) * (b - a)⁻¹ := by
  rw [quinticHermitePoly_eq_comp, Polynomial.derivative_comp]
  simp [Polynomial.eval_mul, Polynomial.eval_comp, mul_comm]

private lemma secondDerivative_quinticHermitePoly_eval (a b fa fb da db dda ddb t : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).derivative.derivative.eval t =
      (unitQuinticHermite fa fb ((b - a) * da) ((b - a) * db) ((b - a) ^ 2 * dda)
        ((b - a) ^ 2 * ddb)).derivative.derivative.eval ((b - a)⁻¹ * (t - a)) *
        (b - a)⁻¹ ^ 2 := by
  rw [quinticHermitePoly_eq_comp, Polynomial.derivative_comp]
  have hlin : (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)).derivative =
      Polynomial.C (b - a)⁻¹ := by simp
  rw [hlin, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_comp, hlin]
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- Left-endpoint value of `quinticHermitePoly`. -/
theorem eval_quinticHermitePoly_left (a b fa fb da db dda ddb : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).eval a = fa := by
  rw [quinticHermitePoly_eq_comp, Polynomial.eval_comp]
  simp [unitQuinticHermite]

/-- Right-endpoint value of `quinticHermitePoly`. -/
theorem eval_quinticHermitePoly_right {a b : ℝ} (hab : a ≠ b) (fa fb da db dda ddb : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).eval b = fb := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [quinticHermitePoly_eq_comp, Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    inv_mul_cancel₀ hne, unitQuinticHermite, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_neg]
  ring

/-- Left-endpoint first derivative of `quinticHermitePoly`. -/
theorem eval_derivative_quinticHermitePoly_left {a b : ℝ} (hab : a ≠ b)
    (fa fb da db dda ddb : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).derivative.eval a = da := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [derivative_quinticHermitePoly_eval]
  simp [unitQuinticHermite]
  field_simp [hne]

/-- Right-endpoint first derivative of `quinticHermitePoly`. -/
theorem eval_derivative_quinticHermitePoly_right {a b : ℝ} (hab : a ≠ b)
    (fa fb da db dda ddb : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).derivative.eval b = db := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [derivative_quinticHermitePoly_eval, inv_mul_cancel₀ hne]
  simp only [unitQuinticHermite, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_pow, Polynomial.derivative_one, Polynomial.derivative_ofNat,
    Polynomial.derivative_neg, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_neg, Polynomial.eval_zero]
  field_simp [hne]
  ring

/-- Left-endpoint second derivative of `quinticHermitePoly`. -/
theorem eval_secondDerivative_quinticHermitePoly_left {a b : ℝ} (hab : a ≠ b)
    (fa fb da db dda ddb : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).derivative.derivative.eval a = dda := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [secondDerivative_quinticHermitePoly_eval]
  simp only [sub_self, mul_zero, unitQuinticHermite, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.derivative_one,
    Polynomial.derivative_ofNat, Polynomial.derivative_neg, Polynomial.derivative_zero,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_neg, Polynomial.eval_zero]
  field_simp [hne]
  ring

/-- Right-endpoint second derivative of `quinticHermitePoly`. -/
theorem eval_secondDerivative_quinticHermitePoly_right {a b : ℝ} (hab : a ≠ b)
    (fa fb da db dda ddb : ℝ) :
    (quinticHermitePoly a b fa fb da db dda ddb).derivative.derivative.eval b = ddb := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [secondDerivative_quinticHermitePoly_eval, inv_mul_cancel₀ hne]
  simp only [unitQuinticHermite, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_pow, Polynomial.derivative_one, Polynomial.derivative_ofNat,
    Polynomial.derivative_neg, Polynomial.derivative_zero, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_neg,
    Polynomial.eval_zero]
  field_simp [hne]
  ring

/-- `derivWithin` of `quinticHermitePoly` at the left endpoint $a$ of $[a, b]$. -/
theorem derivWithin_eval_quinticHermitePoly_left {a b : ℝ} (hab : a < b)
    (fa fb da db dda ddb : ℝ) :
    derivWithin (fun t ↦ (quinticHermitePoly a b fa fb da db dda ddb).eval t) (Icc a b) a = da := by
  rw [((quinticHermitePoly a b fa fb da db dda ddb).hasDerivAt a).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le))]
  exact eval_derivative_quinticHermitePoly_left hab.ne fa fb da db dda ddb

/-- `derivWithin` of `quinticHermitePoly` at the right endpoint $b$ of $[a, b]$. -/
theorem derivWithin_eval_quinticHermitePoly_right {a b : ℝ} (hab : a < b)
    (fa fb da db dda ddb : ℝ) :
    derivWithin (fun t ↦ (quinticHermitePoly a b fa fb da db dda ddb).eval t) (Icc a b) b = db := by
  rw [((quinticHermitePoly a b fa fb da db dda ddb).hasDerivAt b).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le))]
  exact eval_derivative_quinticHermitePoly_right hab.ne fa fb da db dda ddb

private lemma contDiff_polyEval (p : ℝ[X]) : ContDiff ℝ 2 (fun t ↦ p.eval t) := by
  simpa using p.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := 2)

/-- `iteratedDerivWithin 2` of `quinticHermitePoly` at the left endpoint $a$ of $[a, b]$. -/
theorem iteratedDerivWithin_two_eval_quinticHermitePoly_left {a b : ℝ} (hab : a < b)
    (fa fb da db dda ddb : ℝ) :
    iteratedDerivWithin 2 (fun t ↦ (quinticHermitePoly a b fa fb da db dda ddb).eval t)
      (Icc a b) a = dda := by
  let p := quinticHermitePoly a b fa fb da db dda ddb
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (contDiff_polyEval p).contDiffAt
    (left_mem_Icc.mpr hab.le), iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun t ↦ p.eval t) = fun t ↦ p.derivative.eval t :=
    funext fun t ↦ (p.hasDerivAt t).deriv
  rw [hd, (p.derivative.hasDerivAt a).deriv]
  exact eval_secondDerivative_quinticHermitePoly_left hab.ne fa fb da db dda ddb

/-- `iteratedDerivWithin 2` of `quinticHermitePoly` at the right endpoint $b$ of $[a, b]$. -/
theorem iteratedDerivWithin_two_eval_quinticHermitePoly_right {a b : ℝ} (hab : a < b)
    (fa fb da db dda ddb : ℝ) :
    iteratedDerivWithin 2 (fun t ↦ (quinticHermitePoly a b fa fb da db dda ddb).eval t)
      (Icc a b) b = ddb := by
  let p := quinticHermitePoly a b fa fb da db dda ddb
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (contDiff_polyEval p).contDiffAt
    (right_mem_Icc.mpr hab.le), iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun t ↦ p.eval t) = fun t ↦ p.derivative.eval t :=
    funext fun t ↦ (p.hasDerivAt t).deriv
  rw [hd, (p.derivative.hasDerivAt b).deriv]
  exact eval_secondDerivative_quinticHermitePoly_right hab.ne fa fb da db dda ddb

/-- Exact reproduction of affine functions $t \mapsto c_0 + c_1 t$ by `quinticHermitePoly`. -/
theorem eval_quinticHermitePoly_affine {a b : ℝ} (hab : a ≠ b) (c₀ c₁ t : ℝ) :
    (quinticHermitePoly a b (c₀ + c₁ * a) (c₀ + c₁ * b) c₁ c₁ 0 0).eval t = c₀ + c₁ * t := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [quinticHermitePoly_eq_comp, Polynomial.eval_comp]
  simp only [unitQuinticHermite, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_neg, mul_zero, zero_mul, add_zero]
  field_simp [hne]
  ring

/-- Global $C^2$-endpoint-matching quintic Hermite base polynomial for `cpCubicFIF`, matching
value, first derivative, and second derivative of `clampedCubicSpline x y df₀ dfN` at $x_0$ and
$x_M$. -/
@[expose] noncomputable def cpBasePoly (x y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) : ℝ[X] :=
  let S := clampedCubicSpline x y df₀ dfN
  let I := Icc (x 0) (x (Fin.last M))
  quinticHermitePoly (x 0) (x (Fin.last M)) (y 0) (y (Fin.last M))
    (derivWithin S I (x 0)) (derivWithin S I (x (Fin.last M)))
    (iteratedDerivWithin 2 S I (x 0)) (iteratedDerivWithin 2 S I (x (Fin.last M)))

theorem cpBasePoly_def (x y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) :
    cpBasePoly x y df₀ dfN =
      let S := clampedCubicSpline x y df₀ dfN
      let I := Icc (x 0) (x (Fin.last M))
      quinticHermitePoly (x 0) (x (Fin.last M)) (y 0) (y (Fin.last M))
        (derivWithin S I (x 0)) (derivWithin S I (x (Fin.last M)))
        (iteratedDerivWithin 2 S I (x 0)) (iteratedDerivWithin 2 S I (x (Fin.last M))) := rfl

/-- Vertical perturbation $V_s(t) = S(L_s(t)) - \lambda_s B(t)$ of the $C^2$ curvature-preserving
$\alpha$-fractal cubic spline `cpCubicFIF`, where $S = \mathrm{clampedCubicSpline}$ and
$B(t) = (\mathrm{cpBasePoly}\,x\,y\,df_0\,df_N).\mathrm{eval}\,t$. -/
@[expose] noncomputable def cpVerticalPerturb (x y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ)
    (lam : Fin M → ℝ) (s : Fin M) (t : ℝ) : ℝ :=
  clampedCubicSpline x y df₀ dfN (fifSubMap x s t) - lam s * (cpBasePoly x y df₀ dfN).eval t

theorem cpVerticalPerturb_def (x y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ)
    (lam : Fin M → ℝ) (s : Fin M) (t : ℝ) :
    cpVerticalPerturb x y df₀ dfN lam s t =
      clampedCubicSpline x y df₀ dfN (fifSubMap x s t) -
        lam s * (cpBasePoly x y df₀ dfN).eval t := rfl

variable [NeZero M]

/-- Vertical contractivity (`IsRBVerticallyContractive lam`) implied by any $C^n$ scaling
condition `IsFIFSmoothScale n x lam`. -/
theorem isRBVerticallyContractive_of_isFIFSmoothScale {n : ℕ} {x : Fin (M + 1) → ℝ}
    (hx : StrictMono x) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale n x lam) :
    IsRBVerticallyContractive lam := by
  rw [← fifDerivScale_zero x lam]
  exact isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le n)

/-- Interpolation-consistent $C^2$-compatible $\alpha$-fractal cubic spline perturbation
$F(L_s(t)) = \lambda_s F(t) + S(L_s(t)) - \lambda_s B(t)$, where $S = \mathrm{clampedCubicSpline}$
and $B$ is the $C^2$-endpoint-matching quintic Hermite base polynomial `cpBasePoly`. -/
@[expose] noncomputable def cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsRBVerticallyContractive lam) : ℝ → ℝ :=
  have hS_cont : Continuous (clampedCubicSpline x y df₀ dfN) :=
    (contDiff_two_clampedCubicSpline (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).continuous
  have hV_cont : ∀ s : Fin M,
      ContinuousOn (cpVerticalPerturb x y df₀ dfN lam s) (Icc (x 0) (x (Fin.last M))) := fun s ↦
    ((hS_cont.comp (continuous_fifSubMap x s)).sub
      (continuous_const.mul (cpBasePoly x y df₀ dfN).continuous)).continuousOn
  have hjoin : IsFIFEndpointJoined x y lam (cpVerticalPerturb x y df₀ dfN lam) := by
    have hN : 1 ≤ M := Nat.succ_le_of_lt (NeZero.pos M)
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [cpVerticalPerturb_def, cpBasePoly_def, fifSubMap_zero,
        clampedCubicSpline_node hN hx y df₀ dfN s.castSucc, eval_quinticHermitePoly_left]
      ring
    · rw [cpVerticalPerturb_def, cpBasePoly_def, fifSubMap_last hx s,
        clampedCubicSpline_node hN hx y df₀ dfN s.succ,
        eval_quinticHermitePoly_right (hx (Fin.lt_def.mpr (NeZero.pos M))).ne]
      ring
  univariateFIF hx hlam hV_cont hjoin

/-- Continuity of `cpCubicFIF` on $[x_0, x_M]$. -/
theorem continuousOn_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsRBVerticallyContractive lam) :
    ContinuousOn (cpCubicFIF hx y df₀ dfN hlam) (Icc (x 0) (x (Fin.last M))) := by
  dsimp only [cpCubicFIF]
  exact continuousOn_univariateFIF hx hlam _ _

/-- **Remark 2 (Nodal Interpolation of CP-CFIF)**: `cpCubicFIF` interpolates all data points
$F(x_k) = y_k$ for all $k \in \mathrm{Fin}(M + 1)$. -/
theorem cpCubicFIF_node {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsRBVerticallyContractive lam) (k : Fin (M + 1)) :
    cpCubicFIF hx y df₀ dfN hlam (x k) = y k := by
  dsimp only [cpCubicFIF]
  exact univariateFIF_node hx hlam _ _ k

/-- Functional equation $F(L_s(t)) = \lambda_s F(t) + S(L_s(t)) - \lambda_s B(t)$ for
`cpCubicFIF`. -/
theorem cpCubicFIF_fifSubMap_eq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ}
    (hlam : IsRBVerticallyContractive lam) (s : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    cpCubicFIF hx y df₀ dfN hlam (fifSubMap x s t) =
      lam s * cpCubicFIF hx y df₀ dfN hlam t +
        (clampedCubicSpline x y df₀ dfN (fifSubMap x s t) -
          lam s * (cpBasePoly x y df₀ dfN).eval t) := by
  dsimp only [cpCubicFIF]
  exact univariateFIF_fifSubMap_eq hx hlam _ _ s ht

/-- At $\lambda = 0$, `cpCubicFIF` coincides identically on $[x_0, x_M]$ with the reference
clamped cubic spline $S$. -/
theorem cpCubicFIF_zero_eqOn_spline {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) :
    let hlam0 : IsRBVerticallyContractive (0 : Fin M → ℝ) := fun _ ↦ by norm_num
    EqOn (cpCubicFIF hx y df₀ dfN hlam0) (clampedCubicSpline x y df₀ dfN)
      (Icc (x 0) (x (Fin.last M))) := by
  intro hlam0
  have hS_cont : ContinuousOn (clampedCubicSpline x y df₀ dfN) (Icc (x 0) (x (Fin.last M))) :=
    (contDiff_two_clampedCubicSpline
      (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN).continuous.continuousOn
  dsimp only [cpCubicFIF]
  intro t ht
  refine (eqOn_univariateFIF_of_functional_eq hx hlam0 _ _ hS_cont fun s _ _ ↦ ?_).symm ht
  simp [cpVerticalPerturb_def]

private lemma contDiff_two_cpVerticalPerturb {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    ContDiff ℝ 2 (cpVerticalPerturb x y df₀ dfN lam s) := by
  have hS : ContDiff ℝ 2 (clampedCubicSpline x y df₀ dfN) :=
    contDiff_two_clampedCubicSpline (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN
  have hL : ContDiff ℝ 2 (fifSubMap x s) := by
    rw [fifSubMap_def]
    exact (contDiff_const.mul contDiff_id).add contDiff_const
  have hB : ContDiff ℝ 2 (fun t ↦ (cpBasePoly x y df₀ dfN).eval t) :=
    contDiff_polyEval (cpBasePoly x y df₀ dfN)
  exact (hS.comp hL).sub (contDiff_const.mul hB)

/-- Every vertical perturbation `cpVerticalPerturb x y df₀ dfN lam s` is $C^2$ on $[x_0, x_M]$. -/
theorem contDiffOn_two_cpVerticalPerturb {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) (lam : Fin M → ℝ) (s : Fin M) :
    ContDiffOn ℝ 2 (cpVerticalPerturb x y df₀ dfN lam s) (Icc (x 0) (x (Fin.last M))) :=
  (contDiff_two_cpVerticalPerturb hx y df₀ dfN lam s).contDiffOn

private lemma derivWithin_cpVerticalPerturb {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) (lam : Fin M → ℝ) (s : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    let I := Icc (x 0) (x (Fin.last M))
    derivWithin (cpVerticalPerturb x y df₀ dfN lam s) I t =
      fifScaleCoeff x s * derivWithin (clampedCubicSpline x y df₀ dfN) I (fifSubMap x s t) -
        lam s * derivWithin (fun u ↦ (cpBasePoly x y df₀ dfN).eval u) I t := by
  intro I
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  have hS : ContDiff ℝ 2 (clampedCubicSpline x y df₀ dfN) :=
    contDiff_two_clampedCubicSpline (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN
  have hB : ContDiff ℝ 2 (fun u ↦ (cpBasePoly x y df₀ dfN).eval u) :=
    contDiff_polyEval (cpBasePoly x y df₀ dfN)
  have hLs_mem : fifSubMap x s t ∈ I := by
    have hmem : fifSubMap x s t ∈ Icc (x s.castSucc) (x s.succ) :=
      image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ ht
    exact ⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩
  have hd_sub : HasDerivAt (fifSubMap x s) (fifScaleCoeff x s) t := by
    rw [fifSubMap_def]
    simpa using ((hasDerivAt_id t).const_mul (fifScaleCoeff x s)).add_const (fifShiftCoeff x s)
  have hd_S : HasDerivAt (clampedCubicSpline x y df₀ dfN)
      (deriv (clampedCubicSpline x y df₀ dfN) (fifSubMap x s t)) (fifSubMap x s t) :=
    (hS.differentiable (by norm_num) _).hasDerivAt
  have hd_B : HasDerivAt (fun u ↦ (cpBasePoly x y df₀ dfN).eval u)
      (deriv (fun u ↦ (cpBasePoly x y df₀ dfN).eval u) t) t :=
    (hB.differentiable (by norm_num) _).hasDerivAt
  have hd_V : HasDerivAt (cpVerticalPerturb x y df₀ dfN lam s)
      (deriv (clampedCubicSpline x y df₀ dfN) (fifSubMap x s t) * fifScaleCoeff x s -
        lam s * deriv (fun u ↦ (cpBasePoly x y df₀ dfN).eval u) t) t :=
    (hd_S.comp t hd_sub).sub (hd_B.const_mul (lam s))
  rw [hd_V.hasDerivWithinAt.derivWithin (hu t ht),
    hd_S.hasDerivWithinAt.derivWithin (hu _ hLs_mem),
    hd_B.hasDerivWithinAt.derivWithin (hu t ht)]
  ring

private lemma iteratedDerivWithin_two_cpVerticalPerturb {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) (lam : Fin M → ℝ) (s : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    let I := Icc (x 0) (x (Fin.last M))
    iteratedDerivWithin 2 (cpVerticalPerturb x y df₀ dfN lam s) I t =
      fifScaleCoeff x s ^ 2 *
          iteratedDerivWithin 2 (clampedCubicSpline x y df₀ dfN) I (fifSubMap x s t) -
        lam s * iteratedDerivWithin 2 (fun u ↦ (cpBasePoly x y df₀ dfN).eval u) I t := by
  intro I
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
  let S := clampedCubicSpline x y df₀ dfN
  let B := fun u ↦ (cpBasePoly x y df₀ dfN).eval u
  have hS : ContDiff ℝ 2 S :=
    contDiff_two_clampedCubicSpline (Nat.succ_le_of_lt (NeZero.pos M)) hx y df₀ dfN
  have hB : ContDiff ℝ 2 B := contDiff_polyEval (cpBasePoly x y df₀ dfN)
  have hV : ContDiff ℝ 2 (cpVerticalPerturb x y df₀ dfN lam s) :=
    contDiff_two_cpVerticalPerturb hx y df₀ dfN lam s
  have hLs_mem : fifSubMap x s t ∈ I := by
    have hmem : fifSubMap x s t ∈ Icc (x s.castSucc) (x s.succ) :=
      image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ ht
    exact ⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩
  have hderivV : deriv (cpVerticalPerturb x y df₀ dfN lam s) =
      fun u ↦ fifScaleCoeff x s * deriv S (fifSubMap x s u) - lam s * deriv B u := by
    funext u
    have hd_sub : HasDerivAt (fifSubMap x s) (fifScaleCoeff x s) u := by
      rw [fifSubMap_def]
      simpa using ((hasDerivAt_id u).const_mul (fifScaleCoeff x s)).add_const (fifShiftCoeff x s)
    have hd_S := (hS.differentiable (by norm_num) (fifSubMap x s u)).hasDerivAt
    have hd_B := (hB.differentiable (by norm_num) u).hasDerivAt
    have hd_V : HasDerivAt (cpVerticalPerturb x y df₀ dfN lam s)
        (deriv S (fifSubMap x s u) * fifScaleCoeff x s - lam s * deriv B u) u :=
      (hd_S.comp u hd_sub).sub (hd_B.const_mul (lam s))
    rw [hd_V.deriv]
    ring
  have hd_sub : HasDerivAt (fifSubMap x s) (fifScaleCoeff x s) t := by
    rw [fifSubMap_def]
    simpa using ((hasDerivAt_id t).const_mul (fifScaleCoeff x s)).add_const (fifShiftCoeff x s)
  have hd2_S : HasDerivAt (deriv S) (deriv (deriv S) (fifSubMap x s t)) (fifSubMap x s t) := by
    have hdiff : Differentiable ℝ (deriv S) := by
      simpa only [iteratedDeriv_one] using hS.differentiable_iteratedDeriv 1 (by norm_num)
    exact (hdiff (fifSubMap x s t)).hasDerivAt
  have hd2_B : HasDerivAt (deriv B) (deriv (deriv B) t) t := by
    have hdiff : Differentiable ℝ (deriv B) := by
      simpa only [iteratedDeriv_one] using hB.differentiable_iteratedDeriv 1 (by norm_num)
    exact (hdiff t).hasDerivAt
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hV.contDiffAt ht,
    iteratedDerivWithin_eq_iteratedDeriv hu hS.contDiffAt hLs_mem,
    iteratedDerivWithin_eq_iteratedDeriv hu hB.contDiffAt ht,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, hderivV]
  have hd2_V : HasDerivAt
      (fun u ↦ fifScaleCoeff x s * deriv S (fifSubMap x s u) - lam s * deriv B u)
      (fifScaleCoeff x s * (deriv (deriv S) (fifSubMap x s t) * fifScaleCoeff x s) -
        lam s * deriv (deriv B) t) t :=
    ((hd2_S.comp t hd_sub).const_mul (fifScaleCoeff x s)).sub (hd2_B.const_mul (lam s))
  rw [hd2_V.deriv]
  ring

/-- Barnsley--Harrington $C^2$ join-up holds for `cpVerticalPerturb` whenever
$|\lambda_s| < a_s^2$ for all $s \in \mathrm{Fin}\,M$. -/
theorem isFIFSmoothJoined_two_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    IsFIFSmoothJoined 2 x y lam (cpVerticalPerturb x y df₀ dfN lam) := by
  let I := Icc (x 0) (x (Fin.last M))
  let S := clampedCubicSpline x y df₀ dfN
  let B := fun u ↦ (cpBasePoly x y df₀ dfN).eval u
  let V := cpVerticalPerturb x y df₀ dfN lam
  have hlt : x 0 < x (Fin.last M) := hx (Fin.lt_def.mpr (NeZero.pos M))
  have hN : 1 ≤ M := Nat.succ_le_of_lt (NeZero.pos M)
  have h0_mem : x 0 ∈ I := left_mem_Icc.mpr hlt.le
  have hM_mem : x (Fin.last M) ∈ I := right_mem_Icc.mpr hlt.le
  have hB1_0 : derivWithin B I (x 0) = derivWithin S I (x 0) :=
    derivWithin_eval_quinticHermitePoly_left hlt _ _ _ _ _ _
  have hB1_M : derivWithin B I (x (Fin.last M)) = derivWithin S I (x (Fin.last M)) :=
    derivWithin_eval_quinticHermitePoly_right hlt _ _ _ _ _ _
  have hB2_0 : iteratedDerivWithin 2 B I (x 0) = iteratedDerivWithin 2 S I (x 0) :=
    iteratedDerivWithin_two_eval_quinticHermitePoly_left hlt _ _ _ _ _ _
  have hB2_M : iteratedDerivWithin 2 B I (x (Fin.last M)) =
      iteratedDerivWithin 2 S I (x (Fin.last M)) :=
    iteratedDerivWithin_two_eval_quinticHermitePoly_right hlt _ _ _ _ _ _
  have hjoin0 : IsFIFEndpointJoined x y lam V := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · dsimp only [V]
      rw [cpVerticalPerturb_def, cpBasePoly_def, fifSubMap_zero,
        clampedCubicSpline_node hN hx y df₀ dfN s.castSucc, eval_quinticHermitePoly_left]
      ring
    · dsimp only [V]
      rw [cpVerticalPerturb_def, cpBasePoly_def, fifSubMap_last hx s,
        clampedCubicSpline_node hN hx y df₀ dfN s.succ, eval_quinticHermitePoly_right hlt.ne]
      ring
  have hsub_ne : ∀ (m : ℕ) (_ : m ≤ 2) (s : Fin M), fifScaleCoeff x s ^ m - lam s ≠ 0 := by
    intro m hm s
    have hle : fifScaleCoeff x s ^ 2 ≤ fifScaleCoeff x s ^ m := by
      have ha_pos : 0 < fifScaleCoeff x s := fifScaleCoeff_pos hx s
      have ha_le : fifScaleCoeff x s ≤ 1 := by
        rw [fifScaleCoeff_apply, div_le_one (sub_pos.mpr hlt)]
        linarith [hx.monotone (Fin.zero_le s.castSucc), hx.monotone (Fin.le_last s.succ)]
      exact pow_le_pow_of_le_one ha_pos.le ha_le hm
    have hlt_s : |lam s| < fifScaleCoeff x s ^ m := (hlam s).trans_le hle
    exact sub_ne_zero.mpr (ne_of_gt ((le_abs_self _).trans_lt hlt_s))
  refine ⟨hjoin0, fun m hm1 hm2 r ↦ ?_⟩
  let iL : Fin M := ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le M 1)⟩
  let iR : Fin M := ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩
  have hi_eq : iL.succ = iR.castSucc := Fin.ext rfl
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · have hL1 : fifDerivNodeLeft x lam V 1 = derivWithin S I (x 0) := by
      let s₀ : Fin M := ⟨0, NeZero.pos M⟩
      have hne := hsub_ne 1 (by omega) s₀
      rw [pow_one] at hne
      simp only [fifDerivNodeLeft_def, iteratedDerivWithin_one, pow_one]
      rw [derivWithin_cpVerticalPerturb hx y df₀ dfN lam s₀ h0_mem, fifSubMap_zero, hB1_0]
      change (fifScaleCoeff x s₀ * derivWithin S I (x 0) - lam s₀ * derivWithin S I (x 0)) /
          (fifScaleCoeff x s₀ - lam s₀) = derivWithin S I (x 0)
      field_simp [hne]
    have hR1 : fifDerivNodeRight x lam V 1 = derivWithin S I (x (Fin.last M)) := by
      let sL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
      have hsL : sL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
      have hne := hsub_ne 1 (by omega) sL
      rw [pow_one] at hne
      simp only [fifDerivNodeRight_def, iteratedDerivWithin_one, pow_one]
      rw [derivWithin_cpVerticalPerturb hx y df₀ dfN lam sL hM_mem, fifSubMap_last hx sL, hB1_M]
      change (fifScaleCoeff x sL * derivWithin S I (x sL.succ) -
          lam sL * derivWithin S I (x (Fin.last M))) / (fifScaleCoeff x sL - lam sL) =
        derivWithin S I (x (Fin.last M))
      rw [hsL]
      field_simp [hne]
    have haL : fifScaleCoeff x iL ≠ 0 := fifScaleCoeff_ne_zero hx iL
    have haR : fifScaleCoeff x iR ≠ 0 := fifScaleCoeff_ne_zero hx iR
    change fifDerivScale x lam 1 iL * fifDerivNodeRight x lam V 1 +
        fifDerivVertical x V 1 iL (x (Fin.last M)) =
      fifDerivScale x lam 1 iR * fifDerivNodeLeft x lam V 1 +
        fifDerivVertical x V 1 iR (x 0)
    rw [hR1, hL1, fifDerivScale_apply, fifDerivScale_apply, fifDerivVertical_apply,
      fifDerivVertical_apply, pow_one, pow_one, iteratedDerivWithin_one, iteratedDerivWithin_one,
      derivWithin_cpVerticalPerturb hx y df₀ dfN lam iL hM_mem,
      derivWithin_cpVerticalPerturb hx y df₀ dfN lam iR h0_mem,
      fifSubMap_last hx iL, fifSubMap_zero, hB1_M, hB1_0, hi_eq]
    field_simp [haL, haR]
    ring
  · have hL2 : fifDerivNodeLeft x lam V 2 = iteratedDerivWithin 2 S I (x 0) := by
      let s₀ : Fin M := ⟨0, NeZero.pos M⟩
      have hne := hsub_ne 2 le_rfl s₀
      simp only [fifDerivNodeLeft_def]
      rw [iteratedDerivWithin_two_cpVerticalPerturb hx y df₀ dfN lam s₀ h0_mem,
        fifSubMap_zero, hB2_0]
      change (fifScaleCoeff x s₀ ^ 2 * iteratedDerivWithin 2 S I (x 0) -
          lam s₀ * iteratedDerivWithin 2 S I (x 0)) / (fifScaleCoeff x s₀ ^ 2 - lam s₀) =
        iteratedDerivWithin 2 S I (x 0)
      field_simp [hne]
    have hR2 : fifDerivNodeRight x lam V 2 = iteratedDerivWithin 2 S I (x (Fin.last M)) := by
      let sL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
      have hsL : sL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
      have hne := hsub_ne 2 le_rfl sL
      simp only [fifDerivNodeRight_def]
      rw [iteratedDerivWithin_two_cpVerticalPerturb hx y df₀ dfN lam sL hM_mem,
        fifSubMap_last hx sL, hB2_M]
      change (fifScaleCoeff x sL ^ 2 * iteratedDerivWithin 2 S I (x sL.succ) -
          lam sL * iteratedDerivWithin 2 S I (x (Fin.last M))) /
          (fifScaleCoeff x sL ^ 2 - lam sL) =
        iteratedDerivWithin 2 S I (x (Fin.last M))
      rw [hsL]
      field_simp [hne]
    have haL : fifScaleCoeff x iL ≠ 0 := fifScaleCoeff_ne_zero hx iL
    have haR : fifScaleCoeff x iR ≠ 0 := fifScaleCoeff_ne_zero hx iR
    change fifDerivScale x lam 2 iL * fifDerivNodeRight x lam V 2 +
        fifDerivVertical x V 2 iL (x (Fin.last M)) =
      fifDerivScale x lam 2 iR * fifDerivNodeLeft x lam V 2 +
        fifDerivVertical x V 2 iR (x 0)
    rw [hR2, hL2, fifDerivScale_apply, fifDerivScale_apply, fifDerivVertical_apply,
      fifDerivVertical_apply,
      iteratedDerivWithin_two_cpVerticalPerturb hx y df₀ dfN lam iL hM_mem,
      iteratedDerivWithin_two_cpVerticalPerturb hx y df₀ dfN lam iR h0_mem,
      fifSubMap_last hx iL, fifSubMap_zero, hB2_M, hB2_0, hi_eq]
    field_simp [haL, haR]
    ring

private lemma cpCubicFIF_eq_smooth_univariateFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam) =
      univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 2))
        (continuousOn_fifDerivVertical hx (contDiffOn_two_cpVerticalPerturb hx y df₀ dfN lam)
          (Nat.zero_le 2))
        (isFIFEndpointJoined_fifDeriv hx hlam
          (isFIFSmoothJoined_two_cpCubicFIF hx y df₀ dfN hlam) (Nat.zero_le 2)) := by
  dsimp only [cpCubicFIF]
  congr 1
  · exact (fifDerivScale_zero x lam).symm
  · funext s
    exact (fifDerivVertical_zero x (cpVerticalPerturb x y df₀ dfN lam) s).symm

/-- **$C^2$ Regularity of `cpCubicFIF`**: whenever $|\lambda_s| < a_s^2$ for all $s$,
`cpCubicFIF` belongs to $C^2([x_0, x_M])$. -/
theorem contDiffOn_two_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    ContDiffOn ℝ 2
      (cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam))
      (Icc (x 0) (x (Fin.last M))) := by
  rw [cpCubicFIF_eq_smooth_univariateFIF hx y df₀ dfN hlam]
  exact contDiffOn_two_univariateFIF hx hlam
    (contDiffOn_two_cpVerticalPerturb hx y df₀ dfN lam)
    (isFIFSmoothJoined_two_cpCubicFIF hx y df₀ dfN hlam)

/-- Continuity of the first derivative $D_I F$ of `cpCubicFIF` on $[x_0, x_M]$ under
`IsFIFSmoothScale 2 x lam`. -/
theorem continuousOn_derivWithin_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    ContinuousOn
      (derivWithin
        (cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam))
        (Icc (x 0) (x (Fin.last M))))
      (Icc (x 0) (x (Fin.last M))) := by
  simpa only [iteratedDerivWithin_one] using
    (contDiffOn_two_cpCubicFIF hx y df₀ dfN hlam).continuousOn_iteratedDerivWithin (m := 1)
      (by norm_num) (uniqueDiffOn_Icc (hx (Fin.lt_def.mpr (NeZero.pos M))))

/-- Continuity of the second derivative $D_I^2 F$ of `cpCubicFIF` on $[x_0, x_M]$ under
`IsFIFSmoothScale 2 x lam`. -/
theorem continuousOn_iteratedDerivWithin_two_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    ContinuousOn
      (iteratedDerivWithin 2
        (cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam))
        (Icc (x 0) (x (Fin.last M))))
      (Icc (x 0) (x (Fin.last M))) :=
  (contDiffOn_two_cpCubicFIF hx y df₀ dfN hlam).continuousOn_iteratedDerivWithin (m := 2) le_rfl
    (uniqueDiffOn_Icc (hx (Fin.lt_def.mpr (NeZero.pos M))))

/-- First-derivative functional equation for `cpCubicFIF` on $[x_0, x_M]$ under
`IsFIFSmoothScale 2 x lam`. -/
theorem derivWithin_cpCubicFIF_fifSubMap_eq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam)
    (s : Fin M) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    let I := Icc (x 0) (x (Fin.last M))
    let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
    let S := clampedCubicSpline x y df₀ dfN
    let B := fun u ↦ (cpBasePoly x y df₀ dfN).eval u
    derivWithin F I (fifSubMap x s t) =
      (lam s / fifScaleCoeff x s) * derivWithin F I t +
        (derivWithin S I (fifSubMap x s t) - (lam s / fifScaleCoeff x s) * derivWithin B I t) := by
  intro I F S B
  have hV := contDiffOn_two_cpVerticalPerturb hx y df₀ dfN lam
  have hjoin := isFIFSmoothJoined_two_cpCubicFIF hx y df₀ dfN hlam
  have h1 := iteratedDerivWithin_univariateFIF_eq hx hlam hV hjoin (m := 1) (by omega)
  have hLs_mem : fifSubMap x s t ∈ I := by
    have hmem : fifSubMap x s t ∈ Icc (x s.castSucc) (x s.succ) :=
      image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ ht
    exact ⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩
  have hF_eq : F =
    univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 2))
      (continuousOn_fifDerivVertical hx hV (Nat.zero_le 2))
      (isFIFEndpointJoined_fifDeriv hx hlam hjoin (Nat.zero_le 2)) :=
    cpCubicFIF_eq_smooth_univariateFIF hx y df₀ dfN hlam
  have h1t := h1 ht
  have h1L := h1 hLs_mem
  rw [← hF_eq, iteratedDerivWithin_one] at h1t h1L
  have ha : fifScaleCoeff x s ≠ 0 := fifScaleCoeff_ne_zero hx s
  rw [h1L, h1t, univariateFIF_fifSubMap_eq hx _ _ _ s ht, fifDerivScale_apply,
    fifDerivVertical_apply, pow_one, iteratedDerivWithin_one,
    derivWithin_cpVerticalPerturb hx y df₀ dfN lam s ht]
  dsimp only [I, S, B]
  field_simp [ha]

/-- Second-derivative functional equation for `cpCubicFIF` on $[x_0, x_M]$ under
`IsFIFSmoothScale 2 x lam`. -/
theorem iteratedDerivWithin_two_cpCubicFIF_fifSubMap_eq {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam)
    (s : Fin M) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    let I := Icc (x 0) (x (Fin.last M))
    let F := cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)
    let S := clampedCubicSpline x y df₀ dfN
    let B := fun u ↦ (cpBasePoly x y df₀ dfN).eval u
    iteratedDerivWithin 2 F I (fifSubMap x s t) =
      (lam s / fifScaleCoeff x s ^ 2) * iteratedDerivWithin 2 F I t +
        (iteratedDerivWithin 2 S I (fifSubMap x s t) -
          (lam s / fifScaleCoeff x s ^ 2) * iteratedDerivWithin 2 B I t) := by
  intro I F S B
  have hV := contDiffOn_two_cpVerticalPerturb hx y df₀ dfN lam
  have hjoin := isFIFSmoothJoined_two_cpCubicFIF hx y df₀ dfN hlam
  have h2 := iteratedDerivWithin_two_univariateFIF_eq hx hlam hV hjoin
  have hLs_mem : fifSubMap x s t ∈ I := by
    have hmem : fifSubMap x s t ∈ Icc (x s.castSucc) (x s.succ) :=
      image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ ht
    exact ⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩
  have hF_eq : F =
    univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le 2))
      (continuousOn_fifDerivVertical hx hV (Nat.zero_le 2))
      (isFIFEndpointJoined_fifDeriv hx hlam hjoin (Nat.zero_le 2)) :=
    cpCubicFIF_eq_smooth_univariateFIF hx y df₀ dfN hlam
  have h2t := h2 ht
  have h2L := h2 hLs_mem
  rw [← hF_eq] at h2t h2L
  have ha : fifScaleCoeff x s ≠ 0 := fifScaleCoeff_ne_zero hx s
  rw [h2L, h2t, univariateFIF_fifSubMap_eq hx _ _ _ s ht, fifDerivScale_apply,
    fifDerivVertical_apply, iteratedDerivWithin_two_cpVerticalPerturb hx y df₀ dfN lam s ht]
  dsimp only [I, S, B]
  field_simp [ha]

/-- Continuity of the signed curvature $\kappa_F$ of `cpCubicFIF` on $[x_0, x_M]$ under
`IsFIFSmoothScale 2 x lam`. -/
theorem continuousOn_signedCurvature_cpCubicFIF {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) {lam : Fin M → ℝ} (hlam : IsFIFSmoothScale 2 x lam) :
    ContinuousOn
      (signedCurvature (Icc (x 0) (x (Fin.last M)))
        (cpCubicFIF hx y df₀ dfN (isRBVerticallyContractive_of_isFIFSmoothScale hx hlam)))
      (Icc (x 0) (x (Fin.last M))) :=
  continuousOn_signedCurvature_of_contDiffOn_two (hx (Fin.lt_def.mpr (NeZero.pos M)))
    (contDiffOn_two_cpCubicFIF hx y df₀ dfN hlam)

/-- At $\lambda = 0$, the $L^2$ curvature deviation penalty vanishes: $J(F_0, S) = 0$. -/
theorem curvaturePenalty_cpCubicFIF_zero_eq_zero {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) :
    let hlam0 : IsRBVerticallyContractive (0 : Fin M → ℝ) := fun _ ↦ by norm_num
    curvaturePenalty x (cpCubicFIF hx y df₀ dfN hlam0) (clampedCubicSpline x y df₀ dfN) = 0 := by
  intro hlam0
  let I := Icc (x 0) (x (Fin.last M))
  let F₀ := cpCubicFIF hx y df₀ dfN hlam0
  let S := clampedCubicSpline x y df₀ dfN
  have hEq : EqOn F₀ S I := cpCubicFIF_zero_eqOn_spline hx y df₀ dfN
  rw [curvaturePenalty_def]
  have hint : ∀ t : ℝ, (signedCurvature I F₀ t - signedCurvature I S t) ^ 2 = 0 := by
    intro t
    by_cases ht : t ∈ I
    · have hd1 : derivWithin F₀ I t = derivWithin S I t := derivWithin_congr hEq (hEq ht)
      have hd2 : iteratedDerivWithin 2 F₀ I t = iteratedDerivWithin 2 S I t :=
        iteratedDerivWithin_congr hEq ht
      simp [signedCurvature_def, hd1, hd2]
    · have hd1 : derivWithin F₀ I t = 0 :=
        derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])
      have hd1S : derivWithin S I t = 0 :=
        derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])
      have hd2 : iteratedDerivWithin 2 F₀ I t = 0 := by
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
        exact derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])
      have hd2S : iteratedDerivWithin 2 S I t = 0 := by
        rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
        exact derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])
      simp [signedCurvature_def, hd1, hd1S, hd2, hd2S]
  change ∫ t in x 0..x (Fin.last M), (signedCurvature I F₀ t - signedCurvature I S t) ^ 2 = 0
  simp [hint]

/-- **Section 3.3 Penalty Minimization**: over all admissible scaling vectors
$\lambda \in (-1, 1)^M$, $\lambda = 0$ attains the global minimum $J(F_0, S) = 0$ of the $L^2$
curvature deviation penalty functional. -/
theorem isMinOn_curvaturePenalty_cpCubicFIF_zero {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (M + 1) → ℝ) (df₀ dfN : ℝ) :
    let hlam0 : IsRBVerticallyContractive (0 : Fin M → ℝ) := fun _ ↦ by norm_num
    ∀ (lam : Fin M → ℝ) (hlam : IsRBVerticallyContractive lam),
      curvaturePenalty x (cpCubicFIF hx y df₀ dfN hlam0) (clampedCubicSpline x y df₀ dfN) ≤
        curvaturePenalty x (cpCubicFIF hx y df₀ dfN hlam) (clampedCubicSpline x y df₀ dfN) := by
  intro hlam0 lam hlam
  rw [curvaturePenalty_cpCubicFIF_zero_eq_zero hx y df₀ dfN]
  exact curvaturePenalty_nonneg hx _ _

end CurvatureAndPenalty

end Papers.arxiv_2602_01707
