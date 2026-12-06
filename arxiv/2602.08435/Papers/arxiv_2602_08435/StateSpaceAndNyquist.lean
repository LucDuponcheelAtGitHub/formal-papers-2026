module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "An
   Approach for the Qualitative Graphical Representation of the Describing Function in Nonlinear
   Systems Stability Analysis", arXiv:2602.08435 (v1), https://arxiv.org/abs/2602.08435v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DescribingFunction
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Limit-Cycle Estimation, State-Space Trajectories, and Case-Study Nyquist Analysis

This module formalizes Section V of Davide Tebaldi and Roberto Zanasi, *"An Approach for the
Qualitative Graphical Representation of the Describing Function in Nonlinear Systems Stability
Analysis"* (`arXiv:2602.08435v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_08435.IsSelfSustaining`: the complex self-sustaining balance equation
  $F(X)\,G(j\omega) = -1$ for first-harmonic limit-cycle estimation, bridged to
  `Optimization.Control.IsHarmonicBalanceSol`.
* `Papers.arxiv_2602_08435.criticalLocus` and `Papers.arxiv_2602_08435.realCriticalLocus`:
  the critical locus $-1/F(X)$ in $\mathbb{C}$ and $\mathbb{R}$, together with the derivative
  identity $\frac{d}{dX}\!\left(-\frac{1}{F(X)}\right) = \frac{F'(X)}{F(X)^2}$ and the
  quasi-static limit-cycle stability characterizations
  `IsStableLimitCycleIntersection` and `IsUnstableLimitCycleIntersection`.
* `Papers.arxiv_2602_08435.StateSpaceRealization`,
  `Papers.arxiv_2602_08435.StateSpaceRealization.transferFunction`,
  `Papers.arxiv_2602_08435.stateTransferVector`, and
  `Papers.arxiv_2602_08435.stateLaplaceVector`: linear time-invariant state-space realizations
  $\mathcal{S} = (A, B, C, D)$, the SISO transfer function $G(s) = C(sI - A)^{-1}B + D$ bridged
  to `Matrix.sisoTransferFun`, and the resolvent transfer vector $H(s) = (sI - A)^{-1}B$ with
  $X(s) = Y(s)\,H(s)$.
* `Papers.arxiv_2602_08435.steadyStateTrajectory`,
  `Papers.arxiv_2602_08435.hasDerivAt_steadyStateTrajectory_realization`, and
  `Papers.arxiv_2602_08435.steadyStateSubspace`: the steady-state first-harmonic state
  trajectory $\tilde{\mathbf{x}}(t) = A(\omega)\sin(\omega t + \boldsymbol{\varphi}(\omega))$,
  verification of the LTI state ODE $\dot{\tilde{\mathbf{x}}}(t) = A\tilde{\mathbf{x}}(t) +
  B\,y_1(t)$, and the two-dimensional subspace
  $\mathcal{X}_\omega = \mathrm{span}\{\tilde{\mathbf{x}}(0),
  \tilde{\mathbf{x}}(\frac{\pi}{2\omega})\}$.
* `Papers.arxiv_2602_08435.steadyStateTrajectory_eq_linear_combination`,
  `Papers.arxiv_2602_08435.not_steadyStateTrajectory_eq_transposed_combination`,
  `Papers.arxiv_2602_08435.steadyStateTrajectory_mem_steadyStateSubspace`, and
  `Papers.arxiv_2602_08435.finrank_steadyStateSubspace_le_two`: Property 3, proving that
  $\tilde{\mathbf{x}}(t) = \cos(\omega t)\,\tilde{\mathbf{x}}(0) +
  \sin(\omega t)\,\tilde{\mathbf{x}}(\frac{\pi}{2\omega}) \in \mathcal{X}_\omega$ (together
  with a counterexample to the transposed $\sin$/$\cos$ coefficients in the source proof), with
  $\mathrm{finrank}_{\mathbb{R}}(\mathcal{X}_\omega) \le 2$ (and equality when the two spanning
  vectors are linearly independent).
* `Papers.arxiv_2602_08435.caseStudy1Transfer`, `Papers.arxiv_2602_08435.caseStudy1Freq`,
  `Papers.arxiv_2602_08435.caseStudy1GainMargin`,
  `Papers.arxiv_2602_08435.caseStudy1Realization_transferFunction`, and
  `Papers.arxiv_2602_08435.finrank_steadyStateSubspace_caseStudy1Realization_eq_two`: the first
  case-study transfer function $G_1(k,s) = \frac{k(2-s)}{s(s+1)}$, its negative-real crossing
  frequency $\bar\omega = \sqrt{2}$, Nyquist crossing orientations, gain margin $\bar{K} = 1/k$,
  state-space realization identity, and exact $\mathrm{finrank}_{\mathbb{R}} = 2$.
* `Papers.arxiv_2602_08435.caseStudy2Transfer`, `Papers.arxiv_2602_08435.caseStudy2Freq`,
  `Papers.arxiv_2602_08435.caseStudy2GainMargin`,
  `Papers.arxiv_2602_08435.caseStudy2Realization_transferFunction`, and
  `Papers.arxiv_2602_08435.finrank_steadyStateSubspace_caseStudy2Realization_eq_two`: the
  second case-study transfer function $G_2(k,s) = \frac{k}{s(s+1)(s+3)}$, its negative-real
  crossing frequency $\bar\omega = \sqrt{3}$, Nyquist crossing orientations, gain margin
  $\bar{K} = 12/k$, state-space realization identity, and exact $\mathrm{finrank}_{\mathbb{R}} = 2$.

## Source correspondence

* Section V, lines 880–896:
  `IsSelfSustaining`, `criticalLocus`, `realCriticalLocus`,
  `isSelfSustaining_iff_eq_criticalLocus`, `isSelfSustaining_iff_re_im`,
  `isSelfSustaining_iff_eq_gainMargin`, `hasDerivAt_realCriticalLocus`,
  `IsStableLimitCycleIntersection`, `IsUnstableLimitCycleIntersection`.
* Section V, Eq. (11), Eq. (12), and Property 3, lines 955–995:
  `StateSpaceRealization`, `StateSpaceRealization.transferFunction`, `stateTransferVector`,
  `mulVec_stateTransferVector`, `stateLaplaceVector`, `steadyStateAmpVec`, `steadyStatePhaseVec`,
  `steadyStateTrajectory`, `hasDerivAt_steadyStateTrajectory_realization`, `steadyStateSubspace`,
  `steadyStateTrajectory_eq_linear_combination`,
  `not_steadyStateTrajectory_eq_transposed_combination`,
  `steadyStateTrajectory_mem_steadyStateSubspace`, `finrank_steadyStateSubspace_le_two`,
  `finrank_steadyStateSubspace_eq_two`.
* Section V-A, lines 1030–1052:
  `caseStudy1Transfer`, `caseStudy1Transfer_jw_eq`, `caseStudy1Transfer_jw_re`,
  `caseStudy1Transfer_jw_im`, `caseStudy1Freq`, `caseStudy1GainMargin`,
  `caseStudy1Transfer_jw_im_eq_zero_iff`, `caseStudy1Transfer_jw_im_neg_of_lt`,
  `caseStudy1Transfer_jw_im_pos_of_gt`, `caseStudy1Transfer_at_caseStudy1Freq`,
  `isSelfSustaining_caseStudy1Transfer_iff`, `caseStudy1Realization_transferFunction`,
  `finrank_steadyStateSubspace_caseStudy1Realization_eq_two`.
* Section V-B, lines 1058–1080:
  `caseStudy2Transfer`, `caseStudy2Transfer_jw_eq`, `caseStudy2Transfer_jw_re`,
  `caseStudy2Transfer_jw_im`, `caseStudy2Freq`, `caseStudy2GainMargin`,
  `caseStudy2Transfer_jw_im_eq_zero_iff`, `caseStudy2Transfer_jw_im_neg_of_lt`,
  `caseStudy2Transfer_jw_im_pos_of_gt`, `caseStudy2Transfer_at_caseStudy2Freq`,
  `isSelfSustaining_caseStudy2Transfer_iff`, `caseStudy2Realization_transferFunction`,
  `finrank_steadyStateSubspace_caseStudy2Realization_eq_two`.

## Formalization Notes

* In the displayed equation in the proof of Property 3 (Section V, lines 983–990), the
  coefficients $\sin(\omega t)$ and $\cos(\omega t)$ multiplying
  $\tilde{\mathbf{x}}(0) = A(\omega)\sin\boldsymbol{\varphi}(\omega)$ and
  $\tilde{\mathbf{x}}(\frac{\pi}{2\omega}) = A(\omega)\cos\boldsymbol{\varphi}(\omega)$ are
  transposed relative to the angle-addition formula
  $\sin(\omega t + \varphi_i) = \cos(\omega t)\sin\varphi_i + \sin(\omega t)\cos\varphi_i$.
  The counterexample is recorded in `not_steadyStateTrajectory_eq_transposed_combination`, the
  exact linear combination is
  $\tilde{\mathbf{x}}(t) = \cos(\omega t)\,\tilde{\mathbf{x}}(0) +
  \sin(\omega t)\,\tilde{\mathbf{x}}(\frac{\pi}{2\omega})$
  (`steadyStateTrajectory_eq_linear_combination`), and the statement of Property 3 itself
  ($\tilde{\mathbf{x}}(t) \in \mathrm{span}\{\tilde{\mathbf{x}}(0),
  \tilde{\mathbf{x}}(\frac{\pi}{2\omega})\}$) is unaffected.
-/

public section

namespace Papers.arxiv_2602_08435

/-! ### 1. Self-Sustaining Equation, Critical Locus, Gain Margin, and Limit-Cycle Stability -/

/-- The complex self-sustaining harmonic-balance equation $F(X)\,G(j\omega) = -1$ governing
first-harmonic limit-cycle candidates of amplitude $X$ and angular frequency $\omega$ in a
negative feedback loop with real describing function $F$ and linear transfer function $G$. -/
def IsSelfSustaining (F : ℝ → ℝ) (G : ℂ → ℂ) (ω X : ℝ) : Prop :=
  Optimization.Control.IsHarmonicBalanceSol (fun x ↦ (F x : ℂ))
    (fun w ↦ G (Complex.I * (w : ℂ))) X ω

theorem isSelfSustaining_def (F : ℝ → ℝ) (G : ℂ → ℂ) (ω X : ℝ) :
    IsSelfSustaining F G ω X =
      Optimization.Control.IsHarmonicBalanceSol (fun x ↦ (F x : ℂ))
        (fun w ↦ G (Complex.I * (w : ℂ))) X ω := by rfl

@[grind =]
theorem isSelfSustaining_iff (F : ℝ → ℝ) (G : ℂ → ℂ) (ω X : ℝ) :
    IsSelfSustaining F G ω X ↔ (F X : ℂ) * G (Complex.I * (ω : ℂ)) = -1 := by
  rw [isSelfSustaining_def, Optimization.Control.isHarmonicBalanceSol_iff, add_eq_zero_iff_eq_neg]

/-- The complex critical locus $X \mapsto -1 / F(X)$ plotted on the Nyquist plane against the
frequency response $G(j\omega)$. -/
noncomputable def criticalLocus (F : ℝ → ℝ) (X : ℝ) : ℂ :=
  -1 / (F X : ℂ)

theorem criticalLocus_def (F : ℝ → ℝ) (X : ℝ) :
    criticalLocus F X = -1 / (F X : ℂ) := by rfl

@[simp, grind =]
theorem criticalLocus_apply (F : ℝ → ℝ) (X : ℝ) :
    criticalLocus F X = -1 / (F X : ℂ) := by rfl

/-- The real critical locus $X \mapsto -1 / F(X)$ on the negative real semiaxis for a single-valued
memoryless nonlinearity whose describing function $F(X)$ is purely real. -/
noncomputable def realCriticalLocus (F : ℝ → ℝ) (X : ℝ) : ℝ :=
  -1 / F X

theorem realCriticalLocus_def (F : ℝ → ℝ) (X : ℝ) :
    realCriticalLocus F X = -1 / F X := by rfl

@[simp, grind =]
theorem realCriticalLocus_apply (F : ℝ → ℝ) (X : ℝ) :
    realCriticalLocus F X = -1 / F X := by rfl

/-- The complex critical locus of a real-valued describing function is the coercion to $\mathbb{C}$
of its real critical locus. -/
theorem criticalLocus_eq_ofReal_realCriticalLocus (F : ℝ → ℝ) (X : ℝ) :
    criticalLocus F X = (realCriticalLocus F X : ℂ) := by
  simp [criticalLocus, realCriticalLocus]

theorem criticalLocus_re (F : ℝ → ℝ) (X : ℝ) :
    (criticalLocus F X).re = -1 / F X := by
  rw [criticalLocus_eq_ofReal_realCriticalLocus, Complex.ofReal_re, realCriticalLocus_apply]

theorem criticalLocus_im (F : ℝ → ℝ) (X : ℝ) :
    (criticalLocus F X).im = 0 := by
  rw [criticalLocus_eq_ofReal_realCriticalLocus, Complex.ofReal_im]

/-- When $F(X) \ne 0$, the self-sustaining equation $F(X)\,G(j\omega) = -1$ holds if and only if
the frequency response $G(j\omega)$ intersects the critical locus $-1/F(X)$. -/
theorem isSelfSustaining_iff_eq_criticalLocus {F : ℝ → ℝ} {G : ℂ → ℂ} {ω X : ℝ}
    (hF : F X ≠ 0) :
    IsSelfSustaining F G ω X ↔ G (Complex.I * (ω : ℂ)) = criticalLocus F X := by
  have hFC : (F X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF
  rw [isSelfSustaining_iff, criticalLocus_apply]
  constructor
  · intro h
    rw [← h, mul_div_cancel_left₀ _ hFC]
  · intro h
    rw [h, mul_div_cancel₀ _ hFC]

/-- When the describing function is positive ($F(X) > 0$), the self-sustaining equation
$F(X)\,G(j\omega) = -1$ holds if and only if $G(j\omega)$ lies on the negative real semiaxis
($\mathrm{Im}\,G(j\omega) = 0$ and $\mathrm{Re}\,G(j\omega) < 0$) and $F(X)$ equals the gain
margin $\bar{K} = -1 / \mathrm{Re}\,G(j\omega)$. -/
theorem isSelfSustaining_iff_re_im {F : ℝ → ℝ} {G : ℂ → ℂ} {ω X : ℝ}
    (hF : 0 < F X) :
    IsSelfSustaining F G ω X ↔
      (G (Complex.I * (ω : ℂ))).im = 0 ∧
        (G (Complex.I * (ω : ℂ))).re < 0 ∧
        F X = -1 / (G (Complex.I * (ω : ℂ))).re := by
  rw [isSelfSustaining_iff_eq_criticalLocus hF.ne']
  constructor
  · intro h
    have hre : (G (Complex.I * (ω : ℂ))).re = -1 / F X := by
      rw [h, criticalLocus_re]
    have him : (G (Complex.I * (ω : ℂ))).im = 0 := by
      rw [h, criticalLocus_im]
    refine ⟨him, ?_, ?_⟩
    · rw [hre]
      exact div_neg_of_neg_of_pos (by norm_num) hF
    · rw [hre]
      have hF_ne : F X ≠ 0 := hF.ne'
      field_simp [hF_ne]
  · rintro ⟨him, hre_neg, hFX⟩
    apply Complex.ext
    · rw [criticalLocus_re, hFX]
      have hre_ne : (G (Complex.I * (ω : ℂ))).re ≠ 0 := hre_neg.ne
      field_simp [hre_ne]
    · rw [criticalLocus_im, him]

/-- If $G(j\omega) = -1 / \bar{K}$ at a negative-real crossing with gain margin $\bar{K} > 0$,
then the self-sustaining equation holds if and only if $F(X) = \bar{K}$. -/
theorem isSelfSustaining_iff_eq_gainMargin {F : ℝ → ℝ} {G : ℂ → ℂ} {ω X Kbar : ℝ}
    (hK : 0 < Kbar) (hG : G (Complex.I * (ω : ℂ)) = -(1 / (Kbar : ℂ))) :
    IsSelfSustaining F G ω X ↔ F X = Kbar := by
  have hKC : (Kbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  rw [isSelfSustaining_iff, hG]
  constructor
  · intro h
    have h1 : (F X : ℂ) = (Kbar : ℂ) := by
      calc
        (F X : ℂ) = (F X : ℂ) * -(1 / (Kbar : ℂ)) * -(Kbar : ℂ) := by
          field_simp [hKC]
        _ = (-1 : ℂ) * -(Kbar : ℂ) := by rw [h]
        _ = (Kbar : ℂ) := by ring
    exact Complex.ofReal_injective h1
  · intro h
    rw [h]
    field_simp [hKC]

/-- The derivative of the real critical locus $X \mapsto -1 / F(X)$ at any point where $F$ is
differentiable and nonvanishing is $F'(X) / F(X)^2$. -/
theorem hasDerivAt_realCriticalLocus {F : ℝ → ℝ} {X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hFX : F X ≠ 0) :
    HasDerivAt (realCriticalLocus F) (deriv F X / (F X) ^ 2) X := by
  have h1 : HasDerivAt (fun x ↦ (F x)⁻¹) (-deriv F X / (F X) ^ 2) X :=
    HasDerivAt.inv hF.hasDerivAt hFX
  have h2 : HasDerivAt (fun x ↦ -(F x)⁻¹) (-(-deriv F X / (F X) ^ 2)) X :=
    HasDerivAt.neg h1
  have h3 : (fun x ↦ -(F x)⁻¹) = realCriticalLocus F := by
    ext x
    simp [realCriticalLocus, neg_div]
  rw [h3, neg_div, neg_neg] at h2
  exact h2

/-- When $F$ is differentiable at $X$ and $F(X) \ne 0$, the derivative of the real critical locus
satisfies $\frac{d}{dX}\!\left(-\frac{1}{F(X)}\right) = \frac{F'(X)}{F(X)^2}$. -/
theorem deriv_realCriticalLocus {F : ℝ → ℝ} {X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hFX : F X ≠ 0) :
    deriv (realCriticalLocus F) X = deriv F X / (F X) ^ 2 :=
  (hasDerivAt_realCriticalLocus hF hFX).deriv

/-- As $X$ increases, the critical point $-1/F(X)$ moves left toward $-\infty$ (exiting the
Nyquist encirclement region, corresponding to a stable limit cycle) if and only if $F'(X) < 0$. -/
theorem deriv_realCriticalLocus_lt_zero_iff {F : ℝ → ℝ} {X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hFX : F X ≠ 0) :
    deriv (realCriticalLocus F) X < 0 ↔ deriv F X < 0 := by
  rw [deriv_realCriticalLocus hF hFX, div_lt_iff₀ (sq_pos_of_ne_zero hFX), zero_mul]

/-- As $X$ increases, the critical point $-1/F(X)$ moves right toward $0$ (entering the
Nyquist encirclement region, corresponding to an unstable limit cycle) if and only if
$F'(X) > 0$. -/
theorem deriv_realCriticalLocus_pos_iff {F : ℝ → ℝ} {X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hFX : F X ≠ 0) :
    0 < deriv (realCriticalLocus F) X ↔ 0 < deriv F X := by
  rw [deriv_realCriticalLocus hF hFX, lt_div_iff₀ (sq_pos_of_ne_zero hFX), zero_mul]

/-- Upward-Nyquist-crossing specialization of a stable limit-cycle intersection: an amplitude
$X > 0$ with $F(X) = \bar{K}$ and $F'(X) < 0$. When $G(j\omega)$ crosses the negative real axis
upward ($\frac{d}{d\omega}\mathrm{Im}\,G(j\bar\omega) > 0$, as for $G_1$ and $G_2$), this holds
iff $-1/F(X)$ exits the Nyquist diagram as $X$ increases (`IsStableNyquistExit`). -/
def IsStableLimitCycleIntersection (F : ℝ → ℝ) (Kbar X : ℝ) : Prop :=
  0 < X ∧ F X = Kbar ∧ deriv F X < 0

theorem isStableLimitCycleIntersection_def (F : ℝ → ℝ) (Kbar X : ℝ) :
    IsStableLimitCycleIntersection F Kbar X = (0 < X ∧ F X = Kbar ∧ deriv F X < 0) := by rfl

@[grind =]
theorem isStableLimitCycleIntersection_iff (F : ℝ → ℝ) (Kbar X : ℝ) :
    IsStableLimitCycleIntersection F Kbar X ↔ 0 < X ∧ F X = Kbar ∧ deriv F X < 0 := by rfl

/-- Upward-Nyquist-crossing specialization of an unstable limit-cycle intersection: an amplitude
$X > 0$ with $F(X) = \bar{K}$ and $F'(X) > 0$. When $G(j\omega)$ crosses the negative real axis
upward ($\frac{d}{d\omega}\mathrm{Im}\,G(j\bar\omega) > 0$, as for $G_1$ and $G_2$), this holds
iff $-1/F(X)$ enters the Nyquist diagram as $X$ increases (`IsUnstableNyquistEntry`). -/
def IsUnstableLimitCycleIntersection (F : ℝ → ℝ) (Kbar X : ℝ) : Prop :=
  0 < X ∧ F X = Kbar ∧ 0 < deriv F X

theorem isUnstableLimitCycleIntersection_def (F : ℝ → ℝ) (Kbar X : ℝ) :
    IsUnstableLimitCycleIntersection F Kbar X = (0 < X ∧ F X = Kbar ∧ 0 < deriv F X) := by rfl

@[grind =]
theorem isUnstableLimitCycleIntersection_iff (F : ℝ → ℝ) (Kbar X : ℝ) :
    IsUnstableLimitCycleIntersection F Kbar X ↔ 0 < X ∧ F X = Kbar ∧ 0 < deriv F X := by rfl

/-- Characterization of a stable limit-cycle intersection in terms of the negative derivative of
the critical locus $-1/F(X)$. -/
theorem isStableLimitCycleIntersection_iff_deriv_realCriticalLocus {F : ℝ → ℝ} {Kbar X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hK : Kbar ≠ 0) :
    IsStableLimitCycleIntersection F Kbar X ↔
      0 < X ∧ F X = Kbar ∧ deriv (realCriticalLocus F) X < 0 := by
  rw [isStableLimitCycleIntersection_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hFX ↦ ?_
  exact (deriv_realCriticalLocus_lt_zero_iff hF (hFX.symm ▸ hK)).symm

/-- Characterization of an unstable limit-cycle intersection in terms of the positive derivative of
the critical locus $-1/F(X)$. -/
theorem isUnstableLimitCycleIntersection_iff_deriv_realCriticalLocus {F : ℝ → ℝ} {Kbar X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hK : Kbar ≠ 0) :
    IsUnstableLimitCycleIntersection F Kbar X ↔
      0 < X ∧ F X = Kbar ∧ 0 < deriv (realCriticalLocus F) X := by
  rw [isUnstableLimitCycleIntersection_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hFX ↦ ?_
  exact (deriv_realCriticalLocus_pos_iff hF (hFX.symm ▸ hK)).symm

/-- Geometric Nyquist-exit predicate: as $X'$ increases across $X$, the critical point $-1/F(X')$
transitions from inside a Nyquist-encircled region $U \subseteq \mathbb{C}$ (for $X' < X$ near $X$)
to outside $U$ (for $X' > X$ near $X$). -/
def ExitsNyquistAt (U : Set ℂ) (F : ℝ → ℝ) (X : ℝ) : Prop :=
  (∀ᶠ X' in nhdsWithin X (Set.Iio X), criticalLocus F X' ∈ U) ∧
    (∀ᶠ X' in nhdsWithin X (Set.Ioi X), criticalLocus F X' ∉ U)

/-- Unfolding lemma for `ExitsNyquistAt`. -/
theorem exitsNyquistAt_def (U : Set ℂ) (F : ℝ → ℝ) (X : ℝ) :
    ExitsNyquistAt U F X =
      ((∀ᶠ X' in nhdsWithin X (Set.Iio X), criticalLocus F X' ∈ U) ∧
        (∀ᶠ X' in nhdsWithin X (Set.Ioi X), criticalLocus F X' ∉ U)) := by rfl

/-- Geometric Nyquist-entry predicate: as $X'$ increases across $X$, the critical point $-1/F(X')$
transitions from outside a Nyquist-encircled region $U \subseteq \mathbb{C}$ (for $X' < X$ near $X$)
to inside $U$ (for $X' > X$ near $X$). -/
def EntersNyquistAt (U : Set ℂ) (F : ℝ → ℝ) (X : ℝ) : Prop :=
  (∀ᶠ X' in nhdsWithin X (Set.Iio X), criticalLocus F X' ∉ U) ∧
    (∀ᶠ X' in nhdsWithin X (Set.Ioi X), criticalLocus F X' ∈ U)

/-- Unfolding lemma for `EntersNyquistAt`. -/
theorem entersNyquistAt_def (U : Set ℂ) (F : ℝ → ℝ) (X : ℝ) :
    EntersNyquistAt U F X =
      ((∀ᶠ X' in nhdsWithin X (Set.Iio X), criticalLocus F X' ∉ U) ∧
        (∀ᶠ X' in nhdsWithin X (Set.Ioi X), criticalLocus F X' ∈ U)) := by rfl

/-- General Nyquist-exit stability criterion (Section V): at a self-sustaining intersection
$F(X)\,G(j\omega) = -1$ with $X > 0$ and $F(X) > 0$, the point $-1/F(X)$ exits the Nyquist diagram
of $G(j\omega)$ for increasing $X$ when the critical-locus velocity
$\frac{d}{dX}(-1/F(X))$ and the imaginary crossing rate $\frac{d}{d\omega}\mathrm{Im}\,G(j\omega)$
have opposite signs (equivalently $F'(X)\,\frac{d}{d\omega}\mathrm{Im}\,G(j\omega) < 0$). -/
def IsStableNyquistExit (F : ℝ → ℝ) (G : ℂ → ℂ) (ω X : ℝ) : Prop :=
  0 < X ∧ 0 < F X ∧ IsSelfSustaining F G ω X ∧
    deriv (realCriticalLocus F) X *
      deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω < 0

/-- General Nyquist-entry instability criterion (Section V): at a self-sustaining intersection
$F(X)\,G(j\omega) = -1$ with $X > 0$ and $F(X) > 0$, the point $-1/F(X)$ enters the Nyquist diagram
of $G(j\omega)$ for increasing $X$ when $\frac{d}{dX}(-1/F(X))$ and
$\frac{d}{d\omega}\mathrm{Im}\,G(j\omega)$ have the same sign. -/
def IsUnstableNyquistEntry (F : ℝ → ℝ) (G : ℂ → ℂ) (ω X : ℝ) : Prop :=
  0 < X ∧ 0 < F X ∧ IsSelfSustaining F G ω X ∧
    0 < deriv (realCriticalLocus F) X *
      deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω

/-- Derivative-product characterization of `IsStableNyquistExit` when $F(X) > 0$. -/
theorem isStableNyquistExit_iff_deriv_mul {F : ℝ → ℝ} {G : ℂ → ℂ} {ω X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hFX : 0 < F X) :
    IsStableNyquistExit F G ω X ↔
      0 < X ∧ IsSelfSustaining F G ω X ∧
        deriv F X * deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω < 0 := by
  rw [IsStableNyquistExit, deriv_realCriticalLocus hF hFX.ne']
  simp only [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_ne_zero hFX.ne'), zero_mul, hFX, true_and]

/-- Derivative-product characterization of `IsUnstableNyquistEntry` when $F(X) > 0$. -/
theorem isUnstableNyquistEntry_iff_deriv_mul {F : ℝ → ℝ} {G : ℂ → ℂ} {ω X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hFX : 0 < F X) :
    IsUnstableNyquistEntry F G ω X ↔
      0 < X ∧ IsSelfSustaining F G ω X ∧
        0 < deriv F X * deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω := by
  rw [IsUnstableNyquistEntry, deriv_realCriticalLocus hF hFX.ne']
  simp only [div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_ne_zero hFX.ne'), zero_mul, hFX, true_and]

/-- For any plant $G$ crossing the negative real axis upward at $G(j\omega) = -1/\bar{K}$
($\bar{K} > 0$ and $\frac{d}{d\omega}\mathrm{Im}\,G(j\omega) > 0$), `IsStableNyquistExit` is
equivalent to `IsStableLimitCycleIntersection`. -/
theorem isStableNyquistExit_iff_isStableLimitCycleIntersection {F : ℝ → ℝ} {G : ℂ → ℂ}
    {ω X Kbar : ℝ} (hF : DifferentiableAt ℝ F X) (hK : 0 < Kbar)
    (hG : G (Complex.I * (ω : ℂ)) = -(1 / (Kbar : ℂ)))
    (hIm : 0 < deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω) :
    IsStableNyquistExit F G ω X ↔ IsStableLimitCycleIntersection F Kbar X := by
  refine ⟨fun ⟨hX, hFX, hSS, hp⟩ ↦ ?_, fun ⟨hX, hFX, hd⟩ ↦ ?_⟩
  · rw [isSelfSustaining_iff_eq_gainMargin hK hG] at hSS
    rw [deriv_realCriticalLocus hF hFX.ne', div_mul_eq_mul_div,
      div_lt_iff₀ (sq_pos_of_ne_zero hFX.ne'), zero_mul] at hp
    exact ⟨hX, hSS, neg_of_mul_neg_left hp hIm.le⟩
  · rw [isStableNyquistExit_iff_deriv_mul hF (hFX.symm ▸ hK),
      isSelfSustaining_iff_eq_gainMargin hK hG]
    exact ⟨hX, hFX, mul_neg_of_neg_of_pos hd hIm⟩

/-- For any plant $G$ crossing the negative real axis upward at $G(j\omega) = -1/\bar{K}$
($\bar{K} > 0$ and $\frac{d}{d\omega}\mathrm{Im}\,G(j\omega) > 0$), `IsUnstableNyquistEntry` is
equivalent to `IsUnstableLimitCycleIntersection`. -/
theorem isUnstableNyquistEntry_iff_isUnstableLimitCycleIntersection {F : ℝ → ℝ} {G : ℂ → ℂ}
    {ω X Kbar : ℝ} (hF : DifferentiableAt ℝ F X) (hK : 0 < Kbar)
    (hG : G (Complex.I * (ω : ℂ)) = -(1 / (Kbar : ℂ)))
    (hIm : 0 < deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω) :
    IsUnstableNyquistEntry F G ω X ↔ IsUnstableLimitCycleIntersection F Kbar X := by
  refine ⟨fun ⟨hX, hFX, hSS, hp⟩ ↦ ?_, fun ⟨hX, hFX, hd⟩ ↦ ?_⟩
  · rw [isSelfSustaining_iff_eq_gainMargin hK hG] at hSS
    rw [deriv_realCriticalLocus hF hFX.ne', div_mul_eq_mul_div,
      lt_div_iff₀ (sq_pos_of_ne_zero hFX.ne'), zero_mul] at hp
    exact ⟨hX, hSS, pos_of_mul_pos_left hp hIm.le⟩
  · rw [isUnstableNyquistEntry_iff_deriv_mul hF (hFX.symm ▸ hK),
      isSelfSustaining_iff_eq_gainMargin hK hG]
    exact ⟨hX, hFX, mul_pos hd hIm⟩

/-- Dual characterization for downward negative-real Nyquist crossings
($\frac{d}{d\omega}\mathrm{Im}\,G(j\omega) < 0$): stability corresponds to $F'(X) > 0$. -/
theorem isStableNyquistExit_iff_of_downward {F : ℝ → ℝ} {G : ℂ → ℂ} {ω X Kbar : ℝ}
    (hF : DifferentiableAt ℝ F X) (hK : 0 < Kbar)
    (hG : G (Complex.I * (ω : ℂ)) = -(1 / (Kbar : ℂ)))
    (hIm : deriv (fun w : ℝ ↦ (G (Complex.I * (w : ℂ))).im) ω < 0) :
    IsStableNyquistExit F G ω X ↔ 0 < X ∧ F X = Kbar ∧ 0 < deriv F X := by
  refine ⟨fun ⟨hX, hFX, hSS, hp⟩ ↦ ?_, fun ⟨hX, hFX, hd⟩ ↦ ?_⟩
  · rw [isSelfSustaining_iff_eq_gainMargin hK hG] at hSS
    rw [deriv_realCriticalLocus hF hFX.ne', div_mul_eq_mul_div,
      div_lt_iff₀ (sq_pos_of_ne_zero hFX.ne'), zero_mul] at hp
    exact ⟨hX, hSS, pos_of_mul_neg_left hp hIm.le⟩
  · rw [isStableNyquistExit_iff_deriv_mul hF (hFX.symm ▸ hK),
      isSelfSustaining_iff_eq_gainMargin hK hG]
    exact ⟨hX, hFX, mul_neg_of_pos_of_neg hd hIm⟩

private theorem eventually_lt_and_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {d X : ℝ}
    (hg : HasDerivAt g d X) (hd : d < 0) :
    (∀ᶠ X' in nhdsWithin X (Set.Iio X), g X < g X') ∧
      (∀ᶠ X' in nhdsWithin X (Set.Ioi X), g X' < g X) := by
  have hslope := eventually_nhdsWithin_iff.mp ((hg.tendsto_slope_zero).eventually (Iio_mem_nhds hd))
  obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp hslope
  have hq : ∀ (X' : ℝ), dist X' X < δ → X' ≠ X → (g X' - g X) / (X' - X) < 0 := fun X' hd' hne ↦ by
    have hsne : X' - X ≠ 0 := sub_ne_zero.mpr hne
    simpa [add_sub_cancel, div_eq_inv_mul] using hmem (by simpa [Real.dist_eq] using hd') hsne
  refine ⟨eventually_nhdsWithin_iff.mpr ?_, eventually_nhdsWithin_iff.mpr ?_⟩
  · filter_upwards [Metric.ball_mem_nhds X hδ] with X' hd' hlt
    have h := hq X' (by simpa [Metric.mem_ball] using hd') hlt.ne
    nlinarith [div_mul_cancel₀ (g X' - g X) (sub_neg.mpr hlt).ne, sub_neg.mpr hlt]
  · filter_upwards [Metric.ball_mem_nhds X hδ] with X' hd' hgt
    have h := hq X' (by simpa [Metric.mem_ball] using hd') hgt.ne'
    nlinarith [div_mul_cancel₀ (g X' - g X) (sub_pos.mpr hgt).ne', sub_pos.mpr hgt]

/-- Geometric Nyquist-exit justification: when `IsStableLimitCycleIntersection F Kbar X` holds
with `DifferentiableAt ℝ F X` and `0 < Kbar`, $-1/F(X')$ transitions from
$\{z : \mathrm{Re}(z) > -1/\bar{K}\}$ into $\{z : \mathrm{Re}(z) \le -1/\bar{K}\}$ as $X'$
increases across $X$. -/
theorem exitsNyquistAt_of_isStableLimitCycleIntersection {F : ℝ → ℝ} {Kbar X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hK : 0 < Kbar)
    (hs : IsStableLimitCycleIntersection F Kbar X) :
    ExitsNyquistAt {z : ℂ | -1 / Kbar < z.re} F X := by
  have hFX_ne : F X ≠ 0 := hs.2.1.symm ▸ hK.ne'
  obtain ⟨hleft, hright⟩ := eventually_lt_and_gt_of_hasDerivAt_neg
    (hasDerivAt_realCriticalLocus hF hFX_ne)
    (div_neg_of_neg_of_pos hs.2.2 (sq_pos_of_ne_zero hFX_ne))
  have hval : realCriticalLocus F X = -1 / Kbar := by rw [realCriticalLocus_apply, hs.2.1]
  refine ⟨?_, ?_⟩
  · filter_upwards [hleft] with X' hX'
    rw [← hval]; simpa [Set.mem_ofPred_eq, criticalLocus_re] using hX'
  · filter_upwards [hright] with X' hX'
    rw [← hval]; simpa [Set.mem_ofPred_eq, criticalLocus_re, not_lt] using hX'.le

/-- Geometric Nyquist-entry justification: when `IsUnstableLimitCycleIntersection F Kbar X` holds
with `DifferentiableAt ℝ F X` and `0 < Kbar`, $-1/F(X')$ transitions from
$\{z : \mathrm{Re}(z) \le -1/\bar{K}\}$ into $\{z : \mathrm{Re}(z) > -1/\bar{K}\}$ as $X'$
increases across $X$. -/
theorem entersNyquistAt_of_isUnstableLimitCycleIntersection {F : ℝ → ℝ} {Kbar X : ℝ}
    (hF : DifferentiableAt ℝ F X) (hK : 0 < Kbar)
    (hu : IsUnstableLimitCycleIntersection F Kbar X) :
    EntersNyquistAt {z : ℂ | -1 / Kbar < z.re} F X := by
  have hFX_ne : F X ≠ 0 := hu.2.1.symm ▸ hK.ne'
  obtain ⟨hleft, hright⟩ := eventually_lt_and_gt_of_hasDerivAt_neg
    (hasDerivAt_realCriticalLocus hF hFX_ne).neg
    (neg_lt_zero.mpr (div_pos hu.2.2 (sq_pos_of_ne_zero hFX_ne)))
  have hval : realCriticalLocus F X = -1 / Kbar := by rw [realCriticalLocus_apply, hu.2.1]
  refine ⟨?_, ?_⟩
  · filter_upwards [hleft] with X' hX'
    have hlt : realCriticalLocus F X' < -1 / Kbar := by rw [← hval]; exact neg_lt_neg_iff.mp hX'
    simpa [Set.mem_ofPred_eq, criticalLocus_re, not_lt] using hlt.le
  · filter_upwards [hright] with X' hX'
    have hgt : -1 / Kbar < realCriticalLocus F X' := by rw [← hval]; exact neg_lt_neg_iff.mp hX'
    simpa [Set.mem_ofPred_eq, criticalLocus_re] using hgt

/-! ### 2. State-Space Transfer Vector and Property 3 -/

/-- A single-input single-output linear time-invariant state-space realization
$\mathcal{S} = (A, B, C, D)$ of state dimension $n$. -/
structure StateSpaceRealization (n : ℕ) where
  /-- System state matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input column vector $B \in \mathbb{R}^n$. -/
  B : Fin n → ℝ
  /-- Output row vector $C \in \mathbb{R}^n$. -/
  C : Fin n → ℝ
  /-- Direct feedthrough scalar $D \in \mathbb{R}$. -/
  D : ℝ

/-- The complex state transfer vector $H(s) = (sI - A)^{-1}B$ mapping the Laplace transform of the
scalar input $y(t)$ to the Laplace transform of the state vector $\mathbf{x}(t)$. -/
noncomputable def stateTransferVector {n : ℕ} (S : StateSpaceRealization n) (s : ℂ) :
    Fin n → ℂ :=
  (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal)⁻¹.mulVec (fun i ↦ (S.B i : ℂ))

theorem stateTransferVector_def {n : ℕ} (S : StateSpaceRealization n) (s : ℂ) :
    stateTransferVector S s =
      (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal)⁻¹.mulVec
        (fun i ↦ (S.B i : ℂ)) := by rfl

/-- When $sI - A$ is invertible, the state transfer vector $H(s) = (sI - A)^{-1}B$ satisfies the
resolvent equation $(sI - A)\,H(s) = B$. -/
theorem mulVec_stateTransferVector {n : ℕ} (S : StateSpaceRealization n) (s : ℂ)
    (h : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal)) :
    (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal).mulVec
      (stateTransferVector S s) = fun i ↦ (S.B i : ℂ) := by
  have hdet : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [stateTransferVector_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- The single-input single-output complex transfer function $G(s) = C(sI - A)^{-1}B + D$
associated with a state-space realization $\mathcal{S} = (A, B, C, D)$, defined via
`Matrix.sisoTransferFun`. -/
noncomputable def StateSpaceRealization.transferFunction {n : ℕ}
    (S : StateSpaceRealization n) (s : ℂ) : ℂ :=
  Matrix.sisoTransferFun (S.A.map Complex.ofReal) (fun i ↦ (S.B i : ℂ))
    (fun i ↦ (S.C i : ℂ)) s + (S.D : ℂ)

theorem StateSpaceRealization.transferFunction_def {n : ℕ}
    (S : StateSpaceRealization n) (s : ℂ) :
    S.transferFunction s =
      Matrix.sisoTransferFun (S.A.map Complex.ofReal) (fun i ↦ (S.B i : ℂ))
        (fun i ↦ (S.C i : ℂ)) s + (S.D : ℂ) := by rfl

/-- Expression of the transfer function $G(s) = C\,H(s) + D$ in terms of the state transfer
vector $H(s) = (sI - A)^{-1}B$. -/
theorem StateSpaceRealization.transferFunction_eq_dotProduct_stateTransferVector {n : ℕ}
    (S : StateSpaceRealization n) (s : ℂ) :
    S.transferFunction s =
      dotProduct (fun i ↦ (S.C i : ℂ)) (stateTransferVector S s) + (S.D : ℂ) := by
  rw [StateSpaceRealization.transferFunction_def S s, Matrix.sisoTransferFun_def,
    stateTransferVector_def S s]

/-- The Laplace transform $X(s) = Y(s)\,H(s)$ of the state vector $\mathbf{x}(t)$ for a scalar
input with Laplace transform $Y(s)$. -/
noncomputable def stateLaplaceVector {n : ℕ} (S : StateSpaceRealization n)
    (Y : ℂ → ℂ) (s : ℂ) : Fin n → ℂ :=
  Y s • stateTransferVector S s

theorem stateLaplaceVector_def {n : ℕ} (S : StateSpaceRealization n)
    (Y : ℂ → ℂ) (s : ℂ) :
    stateLaplaceVector S Y s = Y s • stateTransferVector S s := by rfl

@[simp, grind =]
theorem stateLaplaceVector_apply {n : ℕ} (S : StateSpaceRealization n)
    (Y : ℂ → ℂ) (s : ℂ) (i : Fin n) :
    stateLaplaceVector S Y s i = Y s * stateTransferVector S s i := by rfl

/-- When $sI - A$ is invertible, the state Laplace transform $X(s) = Y(s)\,H(s)$ satisfies the
Laplace-domain state equation $(sI - A)\,X(s) = Y(s)\,B$. -/
theorem mulVec_stateLaplaceVector {n : ℕ} (S : StateSpaceRealization n)
    (Y : ℂ → ℂ) (s : ℂ)
    (h : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal)) :
    (s • (1 : Matrix (Fin n) (Fin n) ℂ) - S.A.map Complex.ofReal).mulVec
      (stateLaplaceVector S Y s) = Y s • (fun i ↦ (S.B i : ℂ)) := by
  rw [stateLaplaceVector_def, Matrix.mulVec_smul, mulVec_stateTransferVector S s h]

/-- Componentwise steady-state amplitude vector $A_i(\omega) = Y_1\,|H_i(j\omega)|$ for a
first-harmonic input $y_1(t) = Y_1\sin(\omega t + \varphi_1)$. -/
noncomputable def steadyStateAmpVec {n : ℕ} (S : StateSpaceRealization n) (Y₁ ω : ℝ) :
    Fin n → ℝ :=
  fun i ↦ Y₁ * ‖stateTransferVector S (Complex.I * (ω : ℂ)) i‖

theorem steadyStateAmpVec_def {n : ℕ} (S : StateSpaceRealization n) (Y₁ ω : ℝ) :
    steadyStateAmpVec S Y₁ ω =
      fun i ↦ Y₁ * ‖stateTransferVector S (Complex.I * (ω : ℂ)) i‖ := by rfl

@[simp, grind =]
theorem steadyStateAmpVec_apply {n : ℕ} (S : StateSpaceRealization n) (Y₁ ω : ℝ) (i : Fin n) :
    steadyStateAmpVec S Y₁ ω i = Y₁ * ‖stateTransferVector S (Complex.I * (ω : ℂ)) i‖ := by rfl

/-- Componentwise steady-state phase vector $\varphi_i(\omega) = \arg(H_i(j\omega)) + \varphi_1$
for a first-harmonic input $y_1(t) = Y_1\sin(\omega t + \varphi_1)$. -/
noncomputable def steadyStatePhaseVec {n : ℕ} (S : StateSpaceRealization n) (φ₁ ω : ℝ) :
    Fin n → ℝ :=
  fun i ↦ Complex.arg (stateTransferVector S (Complex.I * (ω : ℂ)) i) + φ₁

theorem steadyStatePhaseVec_def {n : ℕ} (S : StateSpaceRealization n) (φ₁ ω : ℝ) :
    steadyStatePhaseVec S φ₁ ω =
      fun i ↦ Complex.arg (stateTransferVector S (Complex.I * (ω : ℂ)) i) + φ₁ := by rfl

@[simp, grind =]
theorem steadyStatePhaseVec_apply {n : ℕ} (S : StateSpaceRealization n) (φ₁ ω : ℝ) (i : Fin n) :
    steadyStatePhaseVec S φ₁ ω i =
      Complex.arg (stateTransferVector S (Complex.I * (ω : ℂ)) i) + φ₁ := by rfl

/-- The steady-state first-harmonic state vector
$\tilde{\mathbf{x}}(t) = A(\omega)\sin(\omega t + \boldsymbol{\varphi}(\omega))$, defined
componentwise by $\tilde{x}_i(t) = A_{\omega,i}\sin(\omega t + \varphi_{\omega,i})$. -/
noncomputable def steadyStateTrajectory {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω t : ℝ) :
    Fin n → ℝ :=
  fun i ↦ A_ω i * Real.sin (ω * t + φ_ω i)

theorem steadyStateTrajectory_def {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω t : ℝ) :
    steadyStateTrajectory A_ω φ_ω ω t = fun i ↦ A_ω i * Real.sin (ω * t + φ_ω i) := by rfl

@[simp, grind =]
theorem steadyStateTrajectory_apply {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω t : ℝ) (i : Fin n) :
    steadyStateTrajectory A_ω φ_ω ω t i = A_ω i * Real.sin (ω * t + φ_ω i) := by rfl

/-- Evaluation of the steady-state trajectory at $t = 0$:
$\tilde{x}_i(0) = A_{\omega,i}\sin(\varphi_{\omega,i})$. -/
@[simp, grind =]
theorem steadyStateTrajectory_zero {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω : ℝ) :
    steadyStateTrajectory A_ω φ_ω ω 0 = fun i ↦ A_ω i * Real.sin (φ_ω i) := by
  ext i
  simp [steadyStateTrajectory]

/-- Evaluation of the steady-state trajectory at a quarter period $t = \frac{\pi}{2\omega}$:
$\tilde{x}_i(\frac{\pi}{2\omega}) = A_{\omega,i}\cos(\varphi_{\omega,i})$. -/
theorem steadyStateTrajectory_quarterPeriod {n : ℕ} (A_ω φ_ω : Fin n → ℝ) {ω : ℝ}
    (hω : ω ≠ 0) :
    steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω)) =
      fun i ↦ A_ω i * Real.cos (φ_ω i) := by
  ext i
  simp only [steadyStateTrajectory_apply]
  have h1 : ω * (Real.pi / (2 * ω)) + φ_ω i = φ_ω i + Real.pi / 2 := by
    field_simp [hω]
    ring
  rw [h1, Real.sin_add_pi_div_two]

/-- Steady-state linear time-invariant state-equation verification: when $j\omega I - A$ is
invertible, the first-harmonic steady-state trajectory $\tilde{\mathbf{x}}(t)$ driven by
$y_1(t) = Y_1\sin(\omega t + \varphi_1)$ satisfies
$\dot{\tilde{\mathbf{x}}}(t) = A\tilde{\mathbf{x}}(t) + B\,y_1(t)$ componentwise for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_steadyStateTrajectory_realization {n : ℕ}
    (S : StateSpaceRealization n) (Y₁ φ₁ ω : ℝ)
    (hreg : IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      S.A.map Complex.ofReal))
    (t : ℝ) (i : Fin n) :
    HasDerivAt
      (fun τ ↦ steadyStateTrajectory (steadyStateAmpVec S Y₁ ω)
        (steadyStatePhaseVec S φ₁ ω) ω τ i)
      ((S.A.mulVec (steadyStateTrajectory (steadyStateAmpVec S Y₁ ω)
        (steadyStatePhaseVec S φ₁ ω) ω t)) i +
        S.B i * (Y₁ * Real.sin (ω * t + φ₁))) t := by
  let H : Fin n → ℂ := stateTransferVector S (Complex.I * (ω : ℂ))
  let A_ω : Fin n → ℝ := steadyStateAmpVec S Y₁ ω
  let φ_ω : Fin n → ℝ := steadyStatePhaseVec S φ₁ ω
  let u : ℂ := (Y₁ : ℂ) * Complex.exp (((ω * t + φ₁ : ℝ) : ℂ) * Complex.I)
  let w : Fin n → ℂ := fun k ↦ u * H k
  have hw_eq : ∀ k : Fin n,
      w k = ((A_ω k : ℝ) : ℂ) * Complex.exp (((ω * t + φ_ω k : ℝ) : ℂ) * Complex.I) := by
    intro k
    simp only [w, u, A_ω, φ_ω, steadyStateAmpVec_apply, steadyStatePhaseVec_apply]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (H k)]
    rw [show (((ω * t + (Complex.arg (H k) + φ₁) : ℝ) : ℂ) * Complex.I) =
        (((ω * t + φ₁ : ℝ) : ℂ) * Complex.I) + ((Complex.arg (H k) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add]
    push_cast
    ring
  have hw_im : ∀ k : Fin n, (w k).im = steadyStateTrajectory A_ω φ_ω ω t k := by
    intro k
    rw [hw_eq k, Complex.exp_ofReal_mul_I, steadyStateTrajectory_apply]
    simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw_re : ∀ k : Fin n, (w k).re = A_ω k * Real.cos (ω * t + φ_ω k) := by
    intro k
    rw [hw_eq k, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hres : (Complex.I * (ω : ℂ)) * H i =
      (S.A.map Complex.ofReal).mulVec H i + (S.B i : ℂ) := by
    have h0 := congr_fun (mulVec_stateTransferVector S (Complex.I * (ω : ℂ)) hreg) i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    exact sub_eq_iff_eq_add'.mp h0
  have hcmplx : (Complex.I * (ω : ℂ)) * w i =
      (∑ j : Fin n, (S.A i j : ℂ) * w j) + (S.B i : ℂ) * u := by
    have hmul := congrArg (fun z ↦ u * z) hres
    simp only [mul_add, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum] at hmul
    have hsum : ∑ j : Fin n, u * ((S.A i j : ℂ) * H j) = ∑ j : Fin n, (S.A i j : ℂ) * w j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]
      ring
    rw [hsum] at hmul
    calc (Complex.I * (ω : ℂ)) * w i = u * (Complex.I * (ω : ℂ) * H i) := by
          dsimp only [w]; ring
      _ = (∑ j : Fin n, (S.A i j : ℂ) * w j) + (S.B i : ℂ) * u := by
          rw [hmul]; ring
  have hderiv_val : A_ω i * (Real.cos (ω * t + φ_ω i) * ω) =
      (S.A.mulVec (steadyStateTrajectory A_ω φ_ω ω t)) i +
        S.B i * (Y₁ * Real.sin (ω * t + φ₁)) := by
    have him := congrArg Complex.im hcmplx
    simp only [Complex.mul_im, Complex.add_im, Complex.im_sum, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, add_zero, hw_re, hw_im] at him
    have hu_im : u.im = Y₁ * Real.sin (ω * t + φ₁) := by
      dsimp only [u]
      rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hu_im] at him
    simpa [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc] using him
  have hbase : HasDerivAt (fun τ ↦ A_ω i * Real.sin (ω * τ + φ_ω i))
      (A_ω i * (Real.cos (ω * t + φ_ω i) * ω)) t := by
    have hlin : HasDerivAt (fun τ ↦ ω * τ + φ_ω i) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const (φ_ω i)
    exact ((Real.hasDerivAt_sin (ω * t + φ_ω i)).comp t hlin).const_mul (A_ω i)
  rw [hderiv_val] at hbase
  exact hbase

/-- The two-dimensional subspace
$\mathcal{X}_\omega = \mathrm{span}_{\mathbb{R}}\{\tilde{\mathbf{x}}(0),
\tilde{\mathbf{x}}(\frac{\pi}{2\omega})\} \subseteq \mathbb{R}^n$ containing the steady-state
first-harmonic limit-cycle orbit. -/
noncomputable def steadyStateSubspace {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ
    {steadyStateTrajectory A_ω φ_ω ω 0,
     steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))}

theorem steadyStateSubspace_def {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω : ℝ) :
    steadyStateSubspace A_ω φ_ω ω =
      Submodule.span ℝ
        {steadyStateTrajectory A_ω φ_ω ω 0,
         steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))} := by rfl

/-- Exact trigonometric linear-combination expansion of the steady-state trajectory: for
$\omega \ne 0$ and all $t \in \mathbb{R}$,
$\tilde{\mathbf{x}}(t) = \cos(\omega t)\,\tilde{\mathbf{x}}(0) +
\sin(\omega t)\,\tilde{\mathbf{x}}(\frac{\pi}{2\omega})$. -/
theorem steadyStateTrajectory_eq_linear_combination {n : ℕ} (A_ω φ_ω : Fin n → ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    steadyStateTrajectory A_ω φ_ω ω t =
      Real.cos (ω * t) • steadyStateTrajectory A_ω φ_ω ω 0 +
        Real.sin (ω * t) • steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω)) := by
  rw [steadyStateTrajectory_zero, steadyStateTrajectory_quarterPeriod A_ω φ_ω hω]
  ext i
  simp only [steadyStateTrajectory_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Real.sin_add]
  ring

/-- Counterexample showing that transposing the $\cos(\omega t)$ and $\sin(\omega t)$
coefficients in the linear-combination expansion of $\tilde{\mathbf{x}}(t)$ fails in general. -/
theorem not_steadyStateTrajectory_eq_transposed_combination :
    ¬ ∀ (A_ω φ_ω : Fin 1 → ℝ) (ω t : ℝ), ω ≠ 0 →
      steadyStateTrajectory A_ω φ_ω ω t =
        Real.sin (ω * t) • steadyStateTrajectory A_ω φ_ω ω 0 +
          Real.cos (ω * t) • steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω)) := by
  intro h
  have h0 := congr_fun (h ![1] ![0] 1 0 one_ne_zero) 0
  simp [steadyStateTrajectory_apply] at h0

/-- The steady-state first-harmonic trajectory $\tilde{\mathbf{x}}(t)$ lies in the subspace
$\mathcal{X}_\omega = \mathrm{span}_{\mathbb{R}}\{\tilde{\mathbf{x}}(0),
\tilde{\mathbf{x}}(\frac{\pi}{2\omega})\}$ for all $t \in \mathbb{R}$. -/
theorem steadyStateTrajectory_mem_steadyStateSubspace {n : ℕ} (A_ω φ_ω : Fin n → ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    steadyStateTrajectory A_ω φ_ω ω t ∈ steadyStateSubspace A_ω φ_ω ω := by
  rw [steadyStateTrajectory_eq_linear_combination A_ω φ_ω hω t, steadyStateSubspace_def]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The subspace $\mathcal{X}_\omega = \mathrm{span}_{\mathbb{R}}\{\tilde{\mathbf{x}}(0),
\tilde{\mathbf{x}}(\frac{\pi}{2\omega})\}$ has dimension at most $2$. -/
theorem finrank_steadyStateSubspace_le_two {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω : ℝ) :
    Module.finrank ℝ (steadyStateSubspace A_ω φ_ω ω) ≤ 2 := by
  classical
  let u := steadyStateTrajectory A_ω φ_ω ω 0
  let v := steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))
  rw [steadyStateSubspace_def]
  refine (finrank_span_le_card (R := ℝ) ({u, v} : Set (Fin n → ℝ))).trans ?_
  simpa using (Finset.card_le_two (a := u) (b := v))

/-- When the two basis states $\tilde{\mathbf{x}}(0)$ and $\tilde{\mathbf{x}}(\frac{\pi}{2\omega})$
are linearly independent, the steady-state subspace $\mathcal{X}_\omega$ has dimension exactly $2$.
-/
theorem finrank_steadyStateSubspace_eq_two {n : ℕ} (A_ω φ_ω : Fin n → ℝ) (ω : ℝ)
    (hli : LinearIndependent ℝ
      ![steadyStateTrajectory A_ω φ_ω ω 0,
        steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))]) :
    Module.finrank ℝ (steadyStateSubspace A_ω φ_ω ω) = 2 := by
  have hrange :
      Set.range ![steadyStateTrajectory A_ω φ_ω ω 0,
        steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))] =
        {steadyStateTrajectory A_ω φ_ω ω 0,
         steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [steadyStateSubspace_def, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Cross-determinant identity for any two coordinates $i, j$ of the spanning vectors
$\tilde{\mathbf{x}}(0)$ and $\tilde{\mathbf{x}}(\frac{\pi}{2\omega})$:
$\tilde{x}_i(0)\,\tilde{x}_j(\frac{\pi}{2\omega}) -
\tilde{x}_j(0)\,\tilde{x}_i(\frac{\pi}{2\omega}) =
A_{\omega,i}\,A_{\omega,j}\sin(\varphi_{\omega,i} - \varphi_{\omega,j})$. -/
theorem steadyStateTrajectory_span_det {n : ℕ} (A_ω φ_ω : Fin n → ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (i j : Fin n) :
    steadyStateTrajectory A_ω φ_ω ω 0 i *
        steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω)) j -
      steadyStateTrajectory A_ω φ_ω ω 0 j *
        steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω)) i =
      A_ω i * A_ω j * Real.sin (φ_ω i - φ_ω j) := by
  rw [steadyStateTrajectory_zero, steadyStateTrajectory_quarterPeriod A_ω φ_ω hω, Real.sin_sub]
  ring

/-- If two state coordinates $i, j$ have nonzero amplitudes $A_{\omega,i} \ne 0$,
$A_{\omega,j} \ne 0$ and phase difference with
$\sin(\varphi_{\omega,i} - \varphi_{\omega,j}) \ne 0$, then $\tilde{\mathbf{x}}(0)$ and
$\tilde{\mathbf{x}}(\frac{\pi}{2\omega})$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_steadyStateTrajectory_pair {n : ℕ} (A_ω φ_ω : Fin n → ℝ)
    {ω : ℝ} (hω : ω ≠ 0) {i j : Fin n}
    (hAi : A_ω i ≠ 0) (hAj : A_ω j ≠ 0)
    (hsin : Real.sin (φ_ω i - φ_ω j) ≠ 0) :
    LinearIndependent ℝ
      ![steadyStateTrajectory A_ω φ_ω ω 0,
        steadyStateTrajectory A_ω φ_ω ω (Real.pi / (2 * ω))] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hci :
      c 0 * (A_ω i * Real.sin (φ_ω i)) + c 1 * (A_ω i * Real.cos (φ_ω i)) = 0 := by
    have h := congr_fun hc i
    rw [Fin.sum_univ_two] at h
    simpa [steadyStateTrajectory_zero, steadyStateTrajectory_quarterPeriod A_ω φ_ω hω] using h
  have hcj :
      c 0 * (A_ω j * Real.sin (φ_ω j)) + c 1 * (A_ω j * Real.cos (φ_ω j)) = 0 := by
    have h := congr_fun hc j
    rw [Fin.sum_univ_two] at h
    simpa [steadyStateTrajectory_zero, steadyStateTrajectory_quarterPeriod A_ω φ_ω hω] using h
  have hdet_ne : A_ω i * A_ω j * Real.sin (φ_ω i - φ_ω j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hAi hAj) hsin
  have hc0 : c 0 = 0 := by
    have hmul : c 0 * (A_ω i * A_ω j * Real.sin (φ_ω i - φ_ω j)) = 0 := by
      rw [Real.sin_sub]
      calc
        c 0 * (A_ω i * A_ω j *
            (Real.sin (φ_ω i) * Real.cos (φ_ω j) - Real.cos (φ_ω i) * Real.sin (φ_ω j)))
          = (c 0 * (A_ω i * Real.sin (φ_ω i)) + c 1 * (A_ω i * Real.cos (φ_ω i))) *
              (A_ω j * Real.cos (φ_ω j)) -
            (c 0 * (A_ω j * Real.sin (φ_ω j)) + c 1 * (A_ω j * Real.cos (φ_ω j))) *
              (A_ω i * Real.cos (φ_ω i)) := by ring
        _ = 0 := by rw [hci, hcj]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * (A_ω i * A_ω j * Real.sin (φ_ω i - φ_ω j)) = 0 := by
      rw [Real.sin_sub]
      calc
        c 1 * (A_ω i * A_ω j *
            (Real.sin (φ_ω i) * Real.cos (φ_ω j) - Real.cos (φ_ω i) * Real.sin (φ_ω j)))
          = (c 0 * (A_ω j * Real.sin (φ_ω j)) + c 1 * (A_ω j * Real.cos (φ_ω j))) *
              (A_ω i * Real.sin (φ_ω i)) -
            (c 0 * (A_ω i * Real.sin (φ_ω i)) + c 1 * (A_ω i * Real.cos (φ_ω i))) *
              (A_ω j * Real.sin (φ_ω j)) := by ring
        _ = 0 := by rw [hci, hcj]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  intro k
  fin_cases k
  · exact hc0
  · exact hc1

/-- If two state coordinates $i, j$ have nonzero amplitudes $A_{\omega,i} \ne 0$,
$A_{\omega,j} \ne 0$ and $\sin(\varphi_{\omega,i} - \varphi_{\omega,j}) \ne 0$, then the
steady-state subspace $\mathcal{X}_\omega$ has dimension $2$. -/
theorem finrank_steadyStateSubspace_eq_two_of_sin_sub_ne_zero {n : ℕ}
    (A_ω φ_ω : Fin n → ℝ) {ω : ℝ} (hω : ω ≠ 0) {i j : Fin n}
    (hAi : A_ω i ≠ 0) (hAj : A_ω j ≠ 0)
    (hsin : Real.sin (φ_ω i - φ_ω j) ≠ 0) :
    Module.finrank ℝ (steadyStateSubspace A_ω φ_ω ω) = 2 :=
  finrank_steadyStateSubspace_eq_two A_ω φ_ω ω
    (linearIndependent_steadyStateTrajectory_pair A_ω φ_ω hω hAi hAj hsin)

/-- The steady-state trajectory $\tilde{\mathbf{x}}(t)$ is periodic with period $T = 2\pi / \omega$
for any $\omega \ne 0$. -/
theorem steadyStateTrajectory_periodic {n : ℕ} (A_ω φ_ω : Fin n → ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    steadyStateTrajectory A_ω φ_ω ω (t + 2 * Real.pi / ω) =
      steadyStateTrajectory A_ω φ_ω ω t := by
  ext i
  simp only [steadyStateTrajectory_apply]
  have h1 : ω * (t + 2 * Real.pi / ω) + φ_ω i = (ω * t + φ_ω i) + 2 * Real.pi := by
    field_simp [hω]
    ring
  rw [h1, Real.sin_add_two_pi]

/-- Pairwise elliptical quadratic invariant of the steady-state trajectory: for any two state
coordinates $i, j$ and all $t \in \mathbb{R}$, the coordinates
$\tilde{x}_i(t)$ and $\tilde{x}_j(t)$ satisfy the time-independent quadratic equation
$(A_{\omega,j}\,\tilde{x}_i(t))^2 + (A_{\omega,i}\,\tilde{x}_j(t))^2
- 2\,A_{\omega,i}\,A_{\omega,j}\cos(\varphi_{\omega,i} - \varphi_{\omega,j})\,
\tilde{x}_i(t)\,\tilde{x}_j(t) = (A_{\omega,i}\,A_{\omega,j}\sin(\varphi_{\omega,i} -
\varphi_{\omega,j}))^2$. -/
theorem steadyStateTrajectory_ellipse_invariant {n : ℕ} (A_ω φ_ω : Fin n → ℝ)
    (ω t : ℝ) (i j : Fin n) :
    (A_ω j * steadyStateTrajectory A_ω φ_ω ω t i) ^ 2 +
      (A_ω i * steadyStateTrajectory A_ω φ_ω ω t j) ^ 2 -
      2 * A_ω i * A_ω j * Real.cos (φ_ω i - φ_ω j) *
        steadyStateTrajectory A_ω φ_ω ω t i *
        steadyStateTrajectory A_ω φ_ω ω t j =
      (A_ω i * A_ω j * Real.sin (φ_ω i - φ_ω j)) ^ 2 := by
  simp only [steadyStateTrajectory_apply]
  have hdiff : φ_ω i - φ_ω j = (ω * t + φ_ω i) - (ω * t + φ_ω j) := by ring
  rw [hdiff, Real.cos_sub, Real.sin_sub]
  have h₁ := Real.sin_sq_add_cos_sq (ω * t + φ_ω i)
  have h₂ := Real.sin_sq_add_cos_sq (ω * t + φ_ω j)
  linear_combination
    -(A_ω i * A_ω j * Real.sin (ω * t + φ_ω j)) ^ 2 * h₁ -
      (A_ω i * A_ω j * Real.sin (ω * t + φ_ω i)) ^ 2 * h₂

/-! ### 3. First Case Study Transfer Function $G_1(k, s) = \frac{k(2 - s)}{s(s + 1)}$ -/

/-- The transfer function $G_1(k, s) = \frac{k(2 - s)}{s(s + 1)}$ of the first case study. -/
noncomputable def caseStudy1Transfer (k : ℝ) (s : ℂ) : ℂ :=
  (k : ℂ) * (2 - s) / (s * (s + 1))

theorem caseStudy1Transfer_def (k : ℝ) (s : ℂ) :
    caseStudy1Transfer k s = (k : ℂ) * (2 - s) / (s * (s + 1)) := by rfl

@[simp, grind =]
theorem caseStudy1Transfer_apply (k : ℝ) (s : ℂ) :
    caseStudy1Transfer k s = (k : ℂ) * (2 - s) / (s * (s + 1)) := by rfl

private theorem complex_I_mul_add_ne_zero (ω : ℝ) {a : ℝ} (ha : a ≠ 0) :
    Complex.I * (ω : ℂ) + (a : ℂ) ≠ 0 := fun h ↦ by
  have hre : (Complex.I * (ω : ℂ) + (a : ℂ)).re = 0 := by rw [h, Complex.zero_re]
  simp [ha] at hre

/-- Explicit Cartesian decomposition of the frequency response $G_1(k, j\omega)$ for $\omega \ne 0$:
$G_1(k, j\omega) = \frac{-3k}{\omega^2 + 1} + j\,\frac{k(\omega^2 - 2)}{\omega(\omega^2 + 1)}$. -/
theorem caseStudy1Transfer_jw_eq (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    caseStudy1Transfer k (Complex.I * (ω : ℂ)) =
      ((-3 * k / (ω ^ 2 + 1) : ℝ) : ℂ) +
        Complex.I * ((k * (ω ^ 2 - 2) / (ω * (ω ^ 2 + 1)) : ℝ) : ℂ) := by
  have hsq_pos : (0 : ℝ) < ω ^ 2 + 1 := by positivity
  have hden : (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
      (by simpa using complex_I_mul_add_ne_zero ω one_ne_zero)
  rw [caseStudy1Transfer_apply, div_eq_iff hden]
  apply Complex.ext <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.re_ofNat, Complex.im_ofNat]
      field_simp [hω, hsq_pos.ne']
      ring

/-- Real part of the frequency response $G_1(k, j\omega)$ for $\omega \ne 0$. -/
theorem caseStudy1Transfer_jw_re (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (caseStudy1Transfer k (Complex.I * (ω : ℂ))).re = -3 * k / (ω ^ 2 + 1) := by
  rw [caseStudy1Transfer_jw_eq k hω]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]

/-- Imaginary part of the frequency response $G_1(k, j\omega)$ for $\omega \ne 0$. -/
theorem caseStudy1Transfer_jw_im (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (caseStudy1Transfer k (Complex.I * (ω : ℂ))).im =
      k * (ω ^ 2 - 2) / (ω * (ω ^ 2 + 1)) := by
  rw [caseStudy1Transfer_jw_eq k hω]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]

/-- The negative-real crossing frequency $\bar\omega = \sqrt{2}$ of the first case-study transfer
function $G_1(k, s)$. -/
noncomputable def caseStudy1Freq : ℝ :=
  Real.sqrt 2

theorem caseStudy1Freq_def : caseStudy1Freq = Real.sqrt 2 := by rfl

/-- The gain margin $\bar{K} = 1 / k$ of the first case-study transfer function $G_1(k, s)$. -/
noncomputable def caseStudy1GainMargin (k : ℝ) : ℝ :=
  1 / k

theorem caseStudy1GainMargin_def (k : ℝ) : caseStudy1GainMargin k = 1 / k := by rfl

@[simp, grind =]
theorem caseStudy1GainMargin_apply (k : ℝ) : caseStudy1GainMargin k = 1 / k := by rfl

theorem caseStudy1Freq_pos : 0 < caseStudy1Freq := by
  rw [caseStudy1Freq_def]
  positivity

theorem caseStudy1Freq_ne_zero : caseStudy1Freq ≠ 0 :=
  caseStudy1Freq_pos.ne'

@[simp, grind =]
theorem caseStudy1Freq_sq : caseStudy1Freq ^ 2 = 2 := by
  rw [caseStudy1Freq_def, Real.sq_sqrt (by norm_num)]

/-- For $k \ne 0$ and $\omega > 0$, the frequency response $G_1(k, j\omega)$ crosses the real axis
if and only if $\omega = \bar\omega = \sqrt{2}$. -/
theorem caseStudy1Transfer_jw_im_eq_zero_iff {k ω : ℝ} (hk : k ≠ 0) (hω : 0 < ω) :
    (caseStudy1Transfer k (Complex.I * (ω : ℂ))).im = 0 ↔ ω = caseStudy1Freq := by
  rw [caseStudy1Transfer_jw_im k hω.ne']
  have hden : ω * (ω ^ 2 + 1) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, or_iff_right hk, sub_eq_zero]
  constructor
  · intro hsq
    rw [caseStudy1Freq_def, ← hsq, Real.sqrt_sq hω.le]
  · intro h
    rw [h, caseStudy1Freq_sq]

/-- For $k > 0$ and $0 < \omega < \sqrt{2}$, the frequency response $G_1(k, j\omega)$ lies in
the open lower half-plane ($\mathrm{Im}\,G_1(k, j\omega) < 0$). -/
theorem caseStudy1Transfer_jw_im_neg_of_lt {k ω : ℝ} (hk : 0 < k) (hω0 : 0 < ω)
    (hω : ω < caseStudy1Freq) :
    (caseStudy1Transfer k (Complex.I * (ω : ℂ))).im < 0 := by
  rw [caseStudy1Transfer_jw_im k hω0.ne']
  have hsq : ω ^ 2 < 2 := by
    nlinarith [caseStudy1Freq_pos, caseStudy1Freq_sq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (by linarith)) (by positivity)

/-- For $k > 0$ and $\omega > \sqrt{2}$, the frequency response $G_1(k, j\omega)$ lies in the
open upper half-plane ($\mathrm{Im}\,G_1(k, j\omega) > 0$). -/
theorem caseStudy1Transfer_jw_im_pos_of_gt {k ω : ℝ} (hk : 0 < k)
    (hω : caseStudy1Freq < ω) :
    0 < (caseStudy1Transfer k (Complex.I * (ω : ℂ))).im := by
  have hω0 : 0 < ω := caseStudy1Freq_pos.trans hω
  rw [caseStudy1Transfer_jw_im k hω0.ne']
  have hsq : 2 < ω ^ 2 := by
    nlinarith [caseStudy1Freq_pos, caseStudy1Freq_sq]
  exact div_pos (mul_pos hk (by linarith)) (by positivity)

/-- At the crossing frequency $\bar\omega = \sqrt{2}$, the frequency response evaluates to
$G_1(k, j\bar\omega) = -k$. -/
theorem caseStudy1Transfer_at_caseStudy1Freq (k : ℝ) :
    caseStudy1Transfer k (Complex.I * (caseStudy1Freq : ℂ)) = -(k : ℂ) := by
  rw [caseStudy1Transfer_jw_eq k caseStudy1Freq_ne_zero, caseStudy1Freq_sq]
  push_cast
  ring

/-- At the crossing frequency $\bar\omega = \sqrt{2}$, the frequency response equals
$-1 / \bar{K}$ where $\bar{K} = 1/k$ is the gain margin. -/
theorem caseStudy1Transfer_at_caseStudy1Freq_eq_neg_inv_gainMargin (k : ℝ) :
    caseStudy1Transfer k (Complex.I * (caseStudy1Freq : ℂ)) =
      -1 / (caseStudy1GainMargin k : ℂ) := by
  rw [caseStudy1Transfer_at_caseStudy1Freq, caseStudy1GainMargin_apply]
  simp

/-- Gain margin $\bar{K}^a = 1$ for $k = 1$ in the first case study ($P_a = -1$). -/
theorem caseStudy1GainMargin_one : caseStudy1GainMargin 1 = 1 := by
  norm_num [caseStudy1GainMargin]

/-- Gain margin $\bar{K}^b = 2/5 = 0.4$ for $k = 5/2 = 2.5$ in the first case study
($P_b = -2.5$). -/
theorem caseStudy1GainMargin_two_point_five : caseStudy1GainMargin (5 / 2) = 2 / 5 := by
  norm_num [caseStudy1GainMargin]

/-- Gain margin $\bar{K}^c = 1/6$ for $k = 6$ in the first case study ($P_c = -6$). -/
theorem caseStudy1GainMargin_six : caseStudy1GainMargin 6 = 1 / 6 := by
  norm_num [caseStudy1GainMargin]

/-- Complete characterization of self-sustaining limit-cycle candidates in the first case study:
for any positive real describing function value $F(X) > 0$, gain $k > 0$, and frequency
$\omega > 0$, the balance equation $F(X)\,G_1(k, j\omega) = -1$ holds if and only if
$\omega = \sqrt{2}$ and $F(X) = 1/k$. -/
theorem isSelfSustaining_caseStudy1Transfer_iff {F : ℝ → ℝ} {k ω X : ℝ}
    (hF : 0 < F X) (hk : 0 < k) (hω : 0 < ω) :
    IsSelfSustaining F (caseStudy1Transfer k) ω X ↔
      ω = caseStudy1Freq ∧ F X = caseStudy1GainMargin k := by
  rw [isSelfSustaining_iff_re_im hF, caseStudy1Transfer_jw_im_eq_zero_iff hk.ne' hω,
    caseStudy1Transfer_jw_re k hω.ne']
  constructor
  · rintro ⟨rfl, _, hFX⟩
    refine ⟨rfl, ?_⟩
    rw [caseStudy1Freq_sq] at hFX
    rw [hFX, caseStudy1GainMargin_apply]
    ring
  · rintro ⟨rfl, hFX⟩
    refine ⟨rfl, ?_, ?_⟩
    · rw [caseStudy1Freq_sq]
      linarith
    · rw [hFX, caseStudy1Freq_sq, caseStudy1GainMargin_apply]
      ring

private theorem finrank_steadyStateSubspace_eq_two_of_transfer_eq_I_mul {n : ℕ}
    (S : StateSpaceRealization n) {Y₁ ω : ℝ} (φ₁ : ℝ) (hY₁ : Y₁ ≠ 0) (hω : ω ≠ 0)
    {i j : Fin n}
    (hHi : stateTransferVector S (Complex.I * (ω : ℂ)) i ≠ 0)
    (hHj : stateTransferVector S (Complex.I * (ω : ℂ)) j =
      (Complex.I * (ω : ℂ)) * stateTransferVector S (Complex.I * (ω : ℂ)) i) :
    Module.finrank ℝ
      (steadyStateSubspace (steadyStateAmpVec S Y₁ ω) (steadyStatePhaseVec S φ₁ ω) ω) = 2 := by
  set z₀ := stateTransferVector S (Complex.I * (ω : ℂ)) i
  set z₁ := stateTransferVector S (Complex.I * (ω : ℂ)) j
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hz₁_ne : z₁ ≠ 0 := hHj.symm ▸ mul_ne_zero hIω hHi
  have hnz₀ : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hHi
  have hnz₁ : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr hz₁_ne
  have hAi : steadyStateAmpVec S Y₁ ω i ≠ 0 := by
    rw [steadyStateAmpVec_apply]
    exact mul_ne_zero hY₁ hnz₀
  have hAj : steadyStateAmpVec S Y₁ ω j ≠ 0 := by
    rw [steadyStateAmpVec_apply]
    exact mul_ne_zero hY₁ hnz₁
  have hsin : Real.sin (steadyStatePhaseVec S φ₁ ω j - steadyStatePhaseVec S φ₁ ω i) ≠ 0 := by
    have hdiff :
        steadyStatePhaseVec S φ₁ ω j - steadyStatePhaseVec S φ₁ ω i = z₁.arg - z₀.arg := by
      simp only [steadyStatePhaseVec_apply]
      ring
    rw [hdiff, Real.sin_sub, Complex.sin_arg, Complex.cos_arg hHi, Complex.cos_arg hz₁_ne,
      Complex.sin_arg]
    have hre₁ : z₁.re = -(ω * z₀.im) := by
      rw [hHj]; simp
    have him₁ : z₁.im = ω * z₀.re := by
      rw [hHj]; simp
    have hsq_pos : 0 < z₀.re ^ 2 + z₀.im ^ 2 := by
      have hpos : 0 < Complex.normSq z₀ := Complex.normSq_pos.mpr hHi
      simpa [Complex.normSq_apply, sq] using hpos
    have hnum : z₁.im * z₀.re - z₁.re * z₀.im = ω * (z₀.re ^ 2 + z₀.im ^ 2) := by
      rw [hre₁, him₁]; ring
    have hfrac :
        z₁.im / ‖z₁‖ * (z₀.re / ‖z₀‖) - z₁.re / ‖z₁‖ * (z₀.im / ‖z₀‖) =
          (z₁.im * z₀.re - z₁.re * z₀.im) / (‖z₁‖ * ‖z₀‖) := by
      field_simp [hnz₀, hnz₁]
    rw [hfrac, hnum]
    exact div_ne_zero (mul_ne_zero hω hsq_pos.ne') (mul_ne_zero hnz₁ hnz₀)
  exact finrank_steadyStateSubspace_eq_two_of_sin_sub_ne_zero _ _ hω hAj hAi hsin

/-- Controllable canonical two-dimensional state-space realization $\mathcal{S}_1(k)$ of the first
case-study transfer function $G_1(k, s) = \frac{k(2 - s)}{s(s + 1)}$. -/
def caseStudy1Realization (k : ℝ) : StateSpaceRealization 2 where
  A := ![![0, 1], ![0, -1]]
  B := ![0, 1]
  C := ![2 * k, -k]
  D := 0

private theorem caseStudy1Realization_stateTransferVector (k : ℝ) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    stateTransferVector (caseStudy1Realization k) s = ![1 / (s * (s + 1)), 1 / (s + 1)] := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (caseStudy1Realization k).A.map Complex.ofReal
  let v : Fin 2 → ℂ := ![1 / (s * (s + 1)), 1 / (s + 1)]
  have hdet : IsUnit M.det := by
    have hdet_eq : M.det = s * (s + 1) := by
      simp [M, caseStudy1Realization, Matrix.det_fin_two, Matrix.map]
    rw [hdet_eq]
    exact (mul_ne_zero hs0 hs1).isUnit
  have hMv : M.mulVec v = fun i ↦ ((caseStudy1Realization k).B i : ℂ) := by
    have hM : M = ![![s, -1], ![0, s + 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, caseStudy1Realization, Matrix.map]
    have hB : (fun i ↦ ((caseStudy1Realization k).B i : ℂ)) = ![0, 1] := by
      ext i; fin_cases i <;> simp [caseStudy1Realization]
    rw [hM, hB, funext_iff, Fin.forall_fin_two]
    constructor
    · dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v]
      field_simp [hs0, hs1]; ring
    · dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v]
      field_simp [hs0, hs1]; ring
  rw [stateTransferVector_def, ← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
    Matrix.one_mulVec]

/-- The state-space realization $\mathcal{S}_1(k)$ has transfer function
$C(sI - A)^{-1}B + D = G_1(k, s)$ away from the poles $s \in \{0, -1\}$. -/
theorem caseStudy1Realization_transferFunction (k : ℝ) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    (caseStudy1Realization k).transferFunction s = caseStudy1Transfer k s := by
  rw [StateSpaceRealization.transferFunction_eq_dotProduct_stateTransferVector,
    caseStudy1Realization_stateTransferVector k hs0 hs1, caseStudy1Transfer_apply]
  simp only [caseStudy1Realization, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  field_simp [hs0, hs1]; ring

/-- For any first-harmonic input parameters $(Y_1, \varphi_1)$ and gain $k$, the steady-state
first-harmonic trajectory of the first case-study realization at the limit-cycle frequency
$\bar\omega = \sqrt{2}$ lies in the two-dimensional subspace $\mathcal{X}_{\bar\omega}$. -/
theorem caseStudy1Realization_trajectory_mem_subspace (k Y₁ φ₁ t : ℝ) :
    steadyStateTrajectory
      (steadyStateAmpVec (caseStudy1Realization k) Y₁ caseStudy1Freq)
      (steadyStatePhaseVec (caseStudy1Realization k) φ₁ caseStudy1Freq)
      caseStudy1Freq t ∈
    steadyStateSubspace
      (steadyStateAmpVec (caseStudy1Realization k) Y₁ caseStudy1Freq)
      (steadyStatePhaseVec (caseStudy1Realization k) φ₁ caseStudy1Freq)
      caseStudy1Freq :=
  steadyStateTrajectory_mem_steadyStateSubspace _ _ caseStudy1Freq_ne_zero t

/-- For any nonzero first-harmonic input amplitude $Y_1 \ne 0$, the steady-state subspace of the
first case-study realization at $\bar\omega = \sqrt{2}$ has dimension exactly $2$. -/
theorem finrank_steadyStateSubspace_caseStudy1Realization_eq_two (k : ℝ) {Y₁ : ℝ}
    (hY₁ : Y₁ ≠ 0) (φ₁ : ℝ) :
    Module.finrank ℝ
      (steadyStateSubspace
        (steadyStateAmpVec (caseStudy1Realization k) Y₁ caseStudy1Freq)
        (steadyStatePhaseVec (caseStudy1Realization k) φ₁ caseStudy1Freq)
        caseStudy1Freq) = 2 := by
  set s : ℂ := Complex.I * (caseStudy1Freq : ℂ)
  have hs0 : s ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr caseStudy1Freq_ne_zero)
  have hs1 : s + 1 ≠ 0 := by simpa [s] using complex_I_mul_add_ne_zero caseStudy1Freq one_ne_zero
  have hH := caseStudy1Realization_stateTransferVector k hs0 hs1
  refine finrank_steadyStateSubspace_eq_two_of_transfer_eq_I_mul
    (caseStudy1Realization k) φ₁ hY₁ caseStudy1Freq_ne_zero (i := 0) (j := 1) ?_ ?_
  · rw [hH]; exact one_div_ne_zero (mul_ne_zero hs0 hs1)
  · rw [hH]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hs0, hs1]; rfl

/-! ### 4. Second Case Study Transfer Function $G_2(k, s) = \frac{k}{s(s + 1)(s + 3)}$ -/

/-- The transfer function $G_2(k, s) = \frac{k}{s(s + 1)(s + 3)}$ of the second case study. -/
noncomputable def caseStudy2Transfer (k : ℝ) (s : ℂ) : ℂ :=
  (k : ℂ) / (s * (s + 1) * (s + 3))

theorem caseStudy2Transfer_def (k : ℝ) (s : ℂ) :
    caseStudy2Transfer k s = (k : ℂ) / (s * (s + 1) * (s + 3)) := by rfl

@[simp, grind =]
theorem caseStudy2Transfer_apply (k : ℝ) (s : ℂ) :
    caseStudy2Transfer k s = (k : ℂ) / (s * (s + 1) * (s + 3)) := by rfl

/-- Explicit Cartesian decomposition of the frequency response $G_2(k, j\omega)$ for $\omega \ne 0$:
$G_2(k, j\omega) = \frac{-4k}{(\omega^2 + 1)(\omega^2 + 9)} +
j\,\frac{k(\omega^2 - 3)}{\omega(\omega^2 + 1)(\omega^2 + 9)}$. -/
theorem caseStudy2Transfer_jw_eq (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    caseStudy2Transfer k (Complex.I * (ω : ℂ)) =
      ((-4 * k / ((ω ^ 2 + 1) * (ω ^ 2 + 9)) : ℝ) : ℂ) +
        Complex.I *
          ((k * (ω ^ 2 - 3) / (ω * (ω ^ 2 + 1) * (ω ^ 2 + 9)) : ℝ) : ℂ) := by
  have hsq1_pos : (0 : ℝ) < ω ^ 2 + 1 := by positivity
  have hsq9_pos : (0 : ℝ) < ω ^ 2 + 9 := by positivity
  have hden :
      (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1) * (Complex.I * (ω : ℂ) + 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
      (by simpa using complex_I_mul_add_ne_zero ω one_ne_zero))
      (by rw [← Complex.ofReal_ofNat]; exact complex_I_mul_add_ne_zero ω (by norm_num))
  rw [caseStudy2Transfer_apply, div_eq_iff hden]
  apply Complex.ext <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      field_simp [hω, hsq1_pos.ne', hsq9_pos.ne']
      ring

/-- Real part of the frequency response $G_2(k, j\omega)$ for $\omega \ne 0$. -/
theorem caseStudy2Transfer_jw_re (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (caseStudy2Transfer k (Complex.I * (ω : ℂ))).re =
      -4 * k / ((ω ^ 2 + 1) * (ω ^ 2 + 9)) := by
  rw [caseStudy2Transfer_jw_eq k hω]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]

/-- Imaginary part of the frequency response $G_2(k, j\omega)$ for $\omega \ne 0$. -/
theorem caseStudy2Transfer_jw_im (k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (caseStudy2Transfer k (Complex.I * (ω : ℂ))).im =
      k * (ω ^ 2 - 3) / (ω * (ω ^ 2 + 1) * (ω ^ 2 + 9)) := by
  rw [caseStudy2Transfer_jw_eq k hω]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]

/-- The negative-real crossing frequency $\bar\omega = \sqrt{3}$ of the second case-study transfer
function $G_2(k, s)$. -/
noncomputable def caseStudy2Freq : ℝ :=
  Real.sqrt 3

theorem caseStudy2Freq_def : caseStudy2Freq = Real.sqrt 3 := by rfl

/-- The gain margin $\bar{K} = 12 / k$ of the second case-study transfer function $G_2(k, s)$. -/
noncomputable def caseStudy2GainMargin (k : ℝ) : ℝ :=
  12 / k

theorem caseStudy2GainMargin_def (k : ℝ) : caseStudy2GainMargin k = 12 / k := by rfl

@[simp, grind =]
theorem caseStudy2GainMargin_apply (k : ℝ) : caseStudy2GainMargin k = 12 / k := by rfl

theorem caseStudy2Freq_pos : 0 < caseStudy2Freq := by
  rw [caseStudy2Freq_def]
  positivity

theorem caseStudy2Freq_ne_zero : caseStudy2Freq ≠ 0 :=
  caseStudy2Freq_pos.ne'

@[simp, grind =]
theorem caseStudy2Freq_sq : caseStudy2Freq ^ 2 = 3 := by
  rw [caseStudy2Freq_def, Real.sq_sqrt (by norm_num)]

/-- For $k \ne 0$ and $\omega > 0$, the frequency response $G_2(k, j\omega)$ crosses the real axis
if and only if $\omega = \bar\omega = \sqrt{3}$. -/
theorem caseStudy2Transfer_jw_im_eq_zero_iff {k ω : ℝ} (hk : k ≠ 0) (hω : 0 < ω) :
    (caseStudy2Transfer k (Complex.I * (ω : ℂ))).im = 0 ↔ ω = caseStudy2Freq := by
  rw [caseStudy2Transfer_jw_im k hω.ne']
  have hden : ω * (ω ^ 2 + 1) * (ω ^ 2 + 9) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, or_iff_right hk, sub_eq_zero]
  constructor
  · intro hsq
    rw [caseStudy2Freq_def, ← hsq, Real.sqrt_sq hω.le]
  · intro h
    rw [h, caseStudy2Freq_sq]

/-- For $k > 0$ and $0 < \omega < \sqrt{3}$, the frequency response $G_2(k, j\omega)$ lies in
the open lower half-plane ($\mathrm{Im}\,G_2(k, j\omega) < 0$). -/
theorem caseStudy2Transfer_jw_im_neg_of_lt {k ω : ℝ} (hk : 0 < k) (hω0 : 0 < ω)
    (hω : ω < caseStudy2Freq) :
    (caseStudy2Transfer k (Complex.I * (ω : ℂ))).im < 0 := by
  rw [caseStudy2Transfer_jw_im k hω0.ne']
  have hsq : ω ^ 2 < 3 := by nlinarith [caseStudy2Freq_pos, caseStudy2Freq_sq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (by linarith)) (by positivity)

/-- For $k > 0$ and $\omega > \sqrt{3}$, the frequency response $G_2(k, j\omega)$ lies in the
open upper half-plane ($\mathrm{Im}\,G_2(k, j\omega) > 0$). -/
theorem caseStudy2Transfer_jw_im_pos_of_gt {k ω : ℝ} (hk : 0 < k)
    (hω : caseStudy2Freq < ω) :
    0 < (caseStudy2Transfer k (Complex.I * (ω : ℂ))).im := by
  have hω0 : 0 < ω := caseStudy2Freq_pos.trans hω
  rw [caseStudy2Transfer_jw_im k hω0.ne']
  have hsq : 3 < ω ^ 2 := by nlinarith [caseStudy2Freq_pos, caseStudy2Freq_sq]
  exact div_pos (mul_pos hk (by linarith)) (by positivity)

/-- At the crossing frequency $\bar\omega = \sqrt{3}$, the frequency response evaluates to
$G_2(k, j\bar\omega) = -k / 12$. -/
theorem caseStudy2Transfer_at_caseStudy2Freq (k : ℝ) :
    caseStudy2Transfer k (Complex.I * (caseStudy2Freq : ℂ)) = -((k / 12 : ℝ) : ℂ) := by
  rw [caseStudy2Transfer_jw_eq k caseStudy2Freq_ne_zero, caseStudy2Freq_sq]
  push_cast
  ring

/-- At the crossing frequency $\bar\omega = \sqrt{3}$, the frequency response equals
$-1 / \bar{K}$ where $\bar{K} = 12 / k$ is the gain margin. -/
theorem caseStudy2Transfer_at_caseStudy2Freq_eq_neg_inv_gainMargin (k : ℝ) :
    caseStudy2Transfer k (Complex.I * (caseStudy2Freq : ℂ)) =
      -1 / (caseStudy2GainMargin k : ℂ) := by
  rw [caseStudy2Transfer_at_caseStudy2Freq, caseStudy2GainMargin_apply]
  simp [div_eq_mul_inv]

/-- Gain margin $\bar{K}^a = 12/5 = 2.4$ for $k = 5$ in the second case study ($P_a = -5/12$). -/
theorem caseStudy2GainMargin_five : caseStudy2GainMargin 5 = 12 / 5 := by
  norm_num [caseStudy2GainMargin]

/-- Gain margin $\bar{K}^b = 4/5 = 0.8$ for $k = 15$ in the second case study ($P_b = -5/4$). -/
theorem caseStudy2GainMargin_fifteen : caseStudy2GainMargin 15 = 4 / 5 := by
  norm_num [caseStudy2GainMargin]

/-- Gain margin $\bar{K}^c = 2/5 = 0.4$ for $k = 30$ in the second case study ($P_c = -5/2$). -/
theorem caseStudy2GainMargin_thirty : caseStudy2GainMargin 30 = 2 / 5 := by
  norm_num [caseStudy2GainMargin]

/-- Complete characterization of self-sustaining limit-cycle candidates in the second case study:
for any positive real describing function value $F(X) > 0$, gain $k > 0$, and frequency
$\omega > 0$, the balance equation $F(X)\,G_2(k, j\omega) = -1$ holds if and only if
$\omega = \sqrt{3}$ and $F(X) = 12 / k$. -/
theorem isSelfSustaining_caseStudy2Transfer_iff {F : ℝ → ℝ} {k ω X : ℝ}
    (hF : 0 < F X) (hk : 0 < k) (hω : 0 < ω) :
    IsSelfSustaining F (caseStudy2Transfer k) ω X ↔
      ω = caseStudy2Freq ∧ F X = caseStudy2GainMargin k := by
  rw [isSelfSustaining_iff_re_im hF, caseStudy2Transfer_jw_im_eq_zero_iff hk.ne' hω,
    caseStudy2Transfer_jw_re k hω.ne']
  constructor
  · rintro ⟨rfl, _, hFX⟩
    refine ⟨rfl, ?_⟩
    rw [caseStudy2Freq_sq] at hFX
    rw [hFX, caseStudy2GainMargin_apply]
    ring
  · rintro ⟨rfl, hFX⟩
    refine ⟨rfl, ?_, ?_⟩
    · rw [caseStudy2Freq_sq]
      linarith
    · rw [hFX, caseStudy2Freq_sq, caseStudy2GainMargin_apply]
      ring

/-- Controllable canonical three-dimensional state-space realization $\mathcal{S}_2(k)$ of the
second case-study transfer function $G_2(k, s) = \frac{k}{s(s + 1)(s + 3)}$. -/
def caseStudy2Realization (k : ℝ) : StateSpaceRealization 3 where
  A := ![![0, 1, 0], ![0, 0, 1], ![0, -3, -4]]
  B := ![0, 0, 1]
  C := ![k, 0, 0]
  D := 0

private theorem caseStudy2Realization_stateTransferVector (k : ℝ) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs3 : s + 3 ≠ 0) :
    stateTransferVector (caseStudy2Realization k) s =
      ![1 / (s * (s + 1) * (s + 3)), 1 / ((s + 1) * (s + 3)), s / ((s + 1) * (s + 3))] := by
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (caseStudy2Realization k).A.map Complex.ofReal
  let v : Fin 3 → ℂ :=
    ![1 / (s * (s + 1) * (s + 3)), 1 / ((s + 1) * (s + 3)), s / ((s + 1) * (s + 3))]
  have hdet : IsUnit M.det := by
    have hdet_eq : M.det = s * (s + 1) * (s + 3) := by
      simp [M, caseStudy2Realization, Matrix.det_fin_three, Matrix.map]; ring
    rw [hdet_eq]
    exact (mul_ne_zero (mul_ne_zero hs0 hs1) hs3).isUnit
  have hMv : M.mulVec v = fun i ↦ ((caseStudy2Realization k).B i : ℂ) := by
    have hM : M = ![![s, -1, 0], ![0, s, -1], ![0, 3, s + 4]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, caseStudy2Realization, Matrix.map]
    have hB : (fun i ↦ ((caseStudy2Realization k).B i : ℂ)) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [caseStudy2Realization]
    have h0 : M.mulVec v 0 = 0 := by
      rw [hM]; dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
      simp [v]; field_simp [hs0, hs1, hs3]; ring
    have h1 : M.mulVec v 1 = 0 := by
      rw [hM]; dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
      simp [v]; field_simp [hs0, hs1, hs3]; ring
    have h2 : M.mulVec v 2 = 1 := by
      rw [hM]; dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
      simp [v]; field_simp [hs0, hs1, hs3]; ring
    rw [hB]; ext i; fin_cases i <;> [exact h0; exact h1; exact h2]
  rw [stateTransferVector_def, ← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
    Matrix.one_mulVec]

/-- The state-space realization $\mathcal{S}_2(k)$ has transfer function
$C(sI - A)^{-1}B + D = G_2(k, s)$ away from the poles $s \in \{0, -1, -3\}$. -/
theorem caseStudy2Realization_transferFunction (k : ℝ) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs3 : s + 3 ≠ 0) :
    (caseStudy2Realization k).transferFunction s = caseStudy2Transfer k s := by
  rw [StateSpaceRealization.transferFunction_eq_dotProduct_stateTransferVector,
    caseStudy2Realization_stateTransferVector k hs0 hs1 hs3, caseStudy2Transfer_apply]
  have hdot : (fun i ↦ ((caseStudy2Realization k).C i : ℂ)) ⬝ᵥ
      ![1 / (s * (s + 1) * (s + 3)), 1 / ((s + 1) * (s + 3)), s / ((s + 1) * (s + 3))] =
      (k : ℂ) * (1 / (s * (s + 1) * (s + 3))) := by
    simp [caseStudy2Realization, dotProduct, Fin.sum_univ_three]
  have hD : ((caseStudy2Realization k).D : ℂ) = 0 := by simp [caseStudy2Realization]
  rw [hdot, hD]
  field_simp [hs0, hs1, hs3]; ring

/-- For any first-harmonic input parameters $(Y_1, \varphi_1)$ and gain $k$, the steady-state
first-harmonic trajectory of the three-dimensional second case-study realization at the
limit-cycle frequency $\bar\omega = \sqrt{3}$ lies in the two-dimensional subspace
$\mathcal{X}_{\bar\omega} \subseteq \mathbb{R}^3$ of dimension at most $2$. -/
theorem caseStudy2Realization_trajectory_mem_subspace (k Y₁ φ₁ t : ℝ) :
    steadyStateTrajectory
      (steadyStateAmpVec (caseStudy2Realization k) Y₁ caseStudy2Freq)
      (steadyStatePhaseVec (caseStudy2Realization k) φ₁ caseStudy2Freq)
      caseStudy2Freq t ∈
    steadyStateSubspace
      (steadyStateAmpVec (caseStudy2Realization k) Y₁ caseStudy2Freq)
      (steadyStatePhaseVec (caseStudy2Realization k) φ₁ caseStudy2Freq)
      caseStudy2Freq ∧
    Module.finrank ℝ
      (steadyStateSubspace
        (steadyStateAmpVec (caseStudy2Realization k) Y₁ caseStudy2Freq)
        (steadyStatePhaseVec (caseStudy2Realization k) φ₁ caseStudy2Freq)
        caseStudy2Freq) ≤ 2 :=
  ⟨steadyStateTrajectory_mem_steadyStateSubspace _ _ caseStudy2Freq_ne_zero t,
   finrank_steadyStateSubspace_le_two _ _ caseStudy2Freq⟩

/-- For any nonzero first-harmonic input amplitude $Y_1 \ne 0$, the steady-state subspace of the
second case-study realization at $\bar\omega = \sqrt{3}$ has dimension exactly $2$. -/
theorem finrank_steadyStateSubspace_caseStudy2Realization_eq_two (k : ℝ) {Y₁ : ℝ}
    (hY₁ : Y₁ ≠ 0) (φ₁ : ℝ) :
    Module.finrank ℝ
      (steadyStateSubspace
        (steadyStateAmpVec (caseStudy2Realization k) Y₁ caseStudy2Freq)
        (steadyStatePhaseVec (caseStudy2Realization k) φ₁ caseStudy2Freq)
        caseStudy2Freq) = 2 := by
  set s : ℂ := Complex.I * (caseStudy2Freq : ℂ)
  have hs0 : s ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr caseStudy2Freq_ne_zero)
  have hs1 : s + 1 ≠ 0 := by simpa [s] using complex_I_mul_add_ne_zero caseStudy2Freq one_ne_zero
  have hs3 : s + 3 ≠ 0 := by
    rw [← Complex.ofReal_ofNat]
    exact complex_I_mul_add_ne_zero caseStudy2Freq (by norm_num)
  have hH := caseStudy2Realization_stateTransferVector k hs0 hs1 hs3
  refine finrank_steadyStateSubspace_eq_two_of_transfer_eq_I_mul
    (caseStudy2Realization k) φ₁ hY₁ caseStudy2Freq_ne_zero (i := 0) (j := 1) ?_ ?_
  · rw [hH]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hs3)
  · rw [hH]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hs0, hs1, hs3]; rfl

end Papers.arxiv_2602_08435
